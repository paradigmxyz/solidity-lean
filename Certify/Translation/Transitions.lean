import Certify.Translation.ExitGuards
import Verify.LoopSource.Multi.StepA

/-!
# One source loop, without solving for its result

Use the same symbolic header as the invariant checker. This time a
certificate relates one traversal of the body to a back edge of the
compiled program. The values at the end need not be expressible in the
word language, and a checked operation can actually overflow.

`Trail E w σ n τ` is a finite source path starting at header valuation
`σ`, with at most `n` back edges, ending at `τ`. The end can be either a
normal exit or the first failed guard. It is intentionally a proposition,
not a function that evaluates an input-sized loop during checking.
-/

namespace Certify.Translation.Paired
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop Verify.LoopSource.Invariant Verify.LoopSource.Multi

def next (E : EraseEnv) (w : WhileData) (σ : Val) : Val :=
  extV σ (w.base E) w.len (w.stepV σ)

def fires (w : WhileData) (σ : Val) : Bool :=
  w.gs.any fun g => g.eval σ != 0

/-- A failed iteration keeps the original branch including its exact revert data.
Only the normal exit observes the header: a stopped trail cannot reach a normal
leaf of the body while the loop condition holds. -/
def atExit (E : EraseEnv) (w : WhileData) (b : Br) : Br :=
  .ite w.c (b.mapS fun _ => w.H E) (.leaf (.normal (w.H E)))

inductive Trail (E : EraseEnv) (w : WhileData) : Val → Nat → Val → Prop where
  | stop {σ : Val} {n} (h : w.c.eval σ = 0 ∨ fires w σ = true) : Trail E w σ n σ
  | more {σ τ : Val} {k n} (go : w.c.eval σ ≠ 0) (ok : fires w σ = false)
      (tail : Trail E w (next E w σ) k τ) (lt : k < n) : Trail E w σ n τ

variable {E : EraseEnv} {w : WhileData} {σ τ : Val} {n m : Nat}

theorem Trail.mono (h : Trail E w σ n τ) (le : n ≤ m) : Trail E w σ m τ := by
  cases h with
  | stop h => exact .stop h
  | more go ok tail lt => exact .more go ok tail (lt.trans_le le)

theorem Trail.extends (h : Trail E w σ n τ) (below : factsBelow (w.base E) E.facts = true)
    (fact : E.facts.Hold σ) : τ = { σ with args := τ.args } ∧ E.facts.Hold τ := by
  induction h with
  | stop => exact ⟨rfl, fact⟩
  | more go ok tail lt ih =>
    exact ih ((hold_extV _ _ _ _ below).mpr fact)

def visits (E : EraseEnv) (w : WhileData) (τ σ : Val) : Prop :=
  ∃ n, Trail E w σ n τ

open scoped Classical in
noncomputable def rank (E : EraseEnv) (w : WhileData) (τ σ : Val) : Nat :=
  if h : visits E w τ σ then Nat.find h else 0

theorem ranked (h : visits E w τ σ) : Trail E w σ (rank E w τ σ) τ := by
  classical
  rw [rank, dite_eq_left h]
  exact Nat.find_spec h

theorem Trail.le (h : Trail E w σ n τ) : rank E w τ σ ≤ n := by
  classical
  have v : visits E w τ σ := ⟨n, h⟩
  rw [rank, dite_eq_left v]
  exact Nat.find_min' v h

variable {b : Br}

def endAt (E : EraseEnv) (w : WhileData) (b : Br) (ctx : Context) (τ : Val) (r : Result) : Prop :=
  LeafRel τ E ctx r ((atExit E w b).eval τ)

theorem out {ctx : Context} {rt : Runtime} (h : visits E w τ σ)
    (rel : StmtRel σ E ctx rt (w.H E)) (z : w.c.eval σ = 0) :
    endAt E w b ctx τ (.normal rt) := by
  cases ranked h with
  | stop => simpa only [endAt, atExit, Br.eval, z, ↓reduceIte, LeafRel] using rel
  | more go => exact absurd z go

theorem step {ctx : Context} (below : factsBelow (w.base E) E.facts = true)
    (same : w.S2 = instS (w.base E) w.len w.step (w.H E))
    (shape : splitStep b = some (w.gs, w.S2)) (h : visits E w τ σ)
    (go : w.c.eval σ ≠ 0) :
    IterEnd E ctx (w.H E) (visits E w τ) (rank E w τ) (endAt E w b ctx τ) σ (b.eval σ) := by
  have view := splitStep_sound σ shape
  change (if fires w σ then Aborted (b.eval σ) else b.eval σ = .normal w.S2) at view
  cases ranked h with
  | stop done =>
    rw [ite_eq_left (show fires w σ = true from done.resolve_left go)] at view
    cases eq : b.eval σ <;> simp only [eq, Aborted] at view
    all_goals
      intro r hr
      simpa only [endAt, atExit, Br.eval, go, ↓reduceIte, Br.eval_mapS, eq, Leaf.mapS] using hr
  | more _ ok tail lt =>
    rw [ite_eq_right (show fires w σ ≠ true from Bool.eq_false_iff.mp ok)] at view
    rw [view, IterEnd]
    refine ⟨_, ⟨_, tail⟩, tail.le.trans_lt lt, fun rt hr => ?_⟩
    rw [same] at hr
    exact rel_of_inst below hr


/-- In a `for` loop, erase the update exactly where the body falls through.
A body guard that fails never reaches that update. -/
def iteration (E : EraseEnv) (k : Nat) (body : Stmt) (post : Option Stmt)
    (H : SymState) : Option Br := do
  let b ← eraseStepA E k body H
  match post with
  | none => some b
  | some p => b.bind (eraseStepA E k p)

def matchesLoop (E : EraseEnv) (w : WhileData) (cond : Expr) (body : Stmt)
    (post : Option Stmt) : Option Br :=
  (iteration E w.k body post (w.H E)).filter fun b =>
    belowS (w.base E) w.S1 && factsBelow (w.base E) E.facts &&
      decide (eraseExpr E.fields (w.H E) cond = some ([], w.c)) &&
      decide (splitStep b = some (w.gs, w.S2)) &&
      decide (w.S2 = instS (w.base E) w.len w.step (w.H E))

theorem inBody {ctx : Context} {post : Stmt} {bb : Br}
    (below : factsBelow (w.base E) E.facts = true)
    (same : w.S2 = instS (w.base E) w.len w.step (w.H E))
    (shape : splitStep b = some (w.gs, w.S2))
    (postStep : bb.bind (eraseStepA E w.k post) = some b)
    (h : visits E w τ σ) (go : w.c.eval σ ≠ 0) :
    ForBody w.k E ctx post (w.H E) (visits E w τ) (rank E w τ) (endAt E w b ctx τ) σ
      (bb.eval σ) := by
  have hit := Br.bind_eval σ postStep
  have last := step (ctx := ctx) below same shape h go
  revert hit
  cases bb.eval σ with
  | normal S =>
    rintro ⟨b, hb, eq⟩
    rw [eq] at last
    exact ⟨_, runs_eraseStepA E ctx _ _ _ _ hb, last⟩
  | returned _ _ _ => intro eq; rw [eq] at last; exact last
  | reverted _ => intro eq; rw [eq] at last; exact last
  | raised _ => intro eq; rw [eq] at last; exact last

def start (E : EraseEnv) (w : WhileData) (ρ : Val) : Val :=
  headVal ρ (w.base E) w.S1 w.slots

variable {ρ : Val} {cond : Expr} {init body post : Stmt} {rt : Runtime} {ctx : Context}

/-- A trail proves both the actual execution and its termination. The
rank for the interpreter is a proof device; no fuel is tested on a
sample input. -/
theorem whileExec (h : Trail E w (start E w ρ) Generic.wordSize τ)
    (ok : matchesLoop E w cond body none = some b)
    (allow : w.k + loopFuel ≤ n) (rel : StmtRel ρ E ctx rt w.S1) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.whileLoop cond body) = .done (.ok r) ∧
      endAt E w b ctx τ r := by
  simp only [matchesLoop, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hb, ⟨⟨⟨low, below⟩, hc⟩, shape⟩, same⟩ := ok
  have work : WhileObl w.k E ctx cond body (w.H E) (visits E w τ) (rank E w τ)
      (endAt E w b ctx τ) w.c b :=
    ⟨hc, runs_eraseStepA E ctx _ _ _ _ (by simpa [iteration] using hb),
      fun _ _ hv hr => out hv hr, fun _ hv => step below same shape hv⟩
  refine whileLoop_of_erased work ⟨_, h⟩ (rel_header w.slots low below rel) (n + 1) ?_
  have le := h.le
  unfold loopFuel at allow
  unfold Generic.wordSize at le
  omega


theorem forExec {S : SymState}
    (h : Trail E w (start E w ρ) Generic.wordSize τ)
    (ok : matchesLoop E w cond body (some post) = some b)
    (pre : eraseStepA E n init S.push = some (.leaf (.normal w.S1)))
    (allow : w.k + loopFuel ≤ n) (rel : StmtRel ρ E ctx rt S) :
    ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.forLoop init cond post body) = .done (.ok r) ∧
      LeafRel τ E ctx r (((atExit E w b).mapS SymState.pop).eval τ) := by
  simp only [matchesLoop, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hb, ⟨⟨⟨low, below⟩, hc⟩, shape⟩, same⟩ := ok
  simp only [iteration, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨bb, eb, bind⟩ := hb
  have work : ForObl w.k E ctx cond post body (w.H E) (visits E w τ) (rank E w τ)
      (endAt E w b ctx τ) w.c bb :=
    ⟨hc, runs_eraseStepA E ctx _ _ _ _ eb,
      fun _ _ hv hr => out hv hr, fun _ hv => inBody below same shape bind hv⟩
  obtain ⟨r, hr, hl⟩ := runs_eraseStepA E ctx _ _ _ _ pre ρ _ rel.pushScope
  cases r <;> simp only [Br.eval, LeafRel] at hl
  have slack : rank E w τ (start E w ρ) + w.k + 2 ≤ n + 1 := by
    have le := h.le
    unfold loopFuel at allow
    unfold Generic.wordSize at le
    omega
  obtain ⟨y, e, hy⟩ := forLoop_of_erased work hr ⟨_, h⟩
    (rel_header w.slots low below hl) (n + 1) slack (by omega)
  refine ⟨_, e, ?_⟩
  rw [Br.eval_mapS]
  exact LeafRel.popScope hy

/-- info: 'Certify.Translation.Paired.forExec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forExec
/-- info: 'Certify.Translation.Paired.whileExec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms whileExec
end Certify.Translation.Paired
