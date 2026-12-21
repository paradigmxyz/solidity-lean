import SolidCore.Refinement.Universal.EvmSymRun
import SolidCore.Refinement.Universal.Agree

/-!
# Checking a whole backend trace

A row is one lowered MIR or EVM IR program in emission order. On a symbolic call the checker
compares adjacent rows, not just the endpoints. It needs no optimizer-specific side conditions.
A missing tree, including on fuel exhaustion, is a refusal, never evidence of equivalence.
The simulation theorem quantifies over every intermediate row: a later pass undoing a bad
rewrite cannot make the intermediate row correct.
-/

namespace SolidCore.Refinement.Universal
open SolarTV SolarTV.Machine SolidCore.Refinement.Generic

inductive Row where
  | mir (m : MIR.Lowered.Module)
  | evm (p : EVM.Program.Program)

/-- The semantics of a row, not its symbolic approximation. -/
noncomputable def Row.run (o : Oracle) (call : Call) : Row → Option Observable
  | .mir m => (mirSem o).run m call
  | .evm p => (evmirSem o).run p call

/-- One dispatch problem. The two value cases cover the whole call-value word. -/
structure Query where
  selector : Nat
  arity : Nat
  paid : Bool
  env : EnvFlags
  fuel : Nat

def Query.facts (q : Query) (ρ : Val) (call : Call) : Prop :=
  if q.paid then CallFactsAt .paid q.selector q.arity ρ call
  else CallFacts q.selector q.arity ρ call

def Row.tree (q : Query) : Row → Option Tree
  | .mir m => if q.paid then symTreeValue m q.selector q.arity q.fuel q.env
    else symTree m q.selector q.arity q.fuel q.env
  | .evm p => if q.paid then evmSymTreeValue p q.selector q.arity q.fuel q.env
    else evmSymTree p q.selector q.arity q.fuel q.env

theorem Row.sound {q : Query} {ρ : Val} {call : Call} {o : Oracle} (hf : q.facts ρ call)
    (he : EnvAsk q.env o ρ) {row : Row} {t : Tree} (ht : Row.tree q row = some t) :
    Row.run o call row = some (t.eval ρ).obs := by
  cases row <;> cases h : q.paid <;> simp only [Row.tree, h, Bool.false_eq_true, ↓reduceIte,
    Query.facts, Row.run] at hf ht ⊢
  all_goals first
    | exact symTree_sound hf o _ he ht
    | exact symTreeValue_sound hf o _ he ht
    | exact evmSymTree_sound hf o _ he ht
    | exact evmSymTreeValue_sound hf o _ he ht

/-- Check all edges. Carry the preceding tree so each symbolic run is computed only once. -/
def walk (q : Query) (before : Tree) : List Row → Bool
  | [] => true
  | row :: rest =>
    match row.tree q with
    | none => false
    | some after => agreeComm before after && walk q after rest

/-- The proof retains the final symbolic run, including its fuel, for the gas argument. -/
theorem walk_sound {q : Query} {ρ : Val} {call : Call} {o : Oracle} (hf : q.facts ρ call)
    (he : EnvAsk q.env o ρ) {before : Tree} {rows : List Row}
    (h : walk q before rows = true) : ∀ row ∈ rows, ∃ t, row.tree q = some t ∧
      Row.run o call row = some (t.eval ρ).obs ∧ t.eval ρ = before.eval ρ := by
  induction rows generalizing before with
  | nil => simp
  | cons a as ih =>
    simp only [walk] at h
    split at h <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i after ha
    have same := (eval_of_agreeComm h.1 ρ).symm
    exact fun row hr => (List.mem_cons.mp hr).elim
      (fun e => e.symm ▸ ⟨after, ha, Row.sound hf he ha, same⟩)
      (fun hm => (ih h.2 row hm).elim fun t ht => ⟨t, ht.1, ht.2.1, ht.2.2.trans same⟩)

/-- A path starts at the first lowered MIR and includes the scheduled program and every
changed program in the manifest, through the final EVM IR. -/
structure Path where
  first : MIR.Lowered.Module
  middle : List Row
  last : EVM.Program.Program

def Path.tail (p : Path) : List Row := p.middle ++ [.evm p.last]

def Path.check (p : Path) (q : Query) : Bool :=
  match Row.tree q (.mir p.first) with
  | none => false
  | some t => walk q t p.tail

/-- Block fuel here is the checker's termination witness, not gas. -/
def Path.Runs (p : Path) (o : Oracle) (call : Call) (fuel : Nat) : Prop :=
  ∃ r, iterate (EVM.Program.block o call p.last) fuel (0, [], State.initial call) = some r ∧
    ∀ row ∈ Row.mir p.first :: p.tail, Row.run o call row = some (observe call r.2 r.1)

theorem Path.sound {p : Path} {q : Query} {ρ : Val} {call : Call} {o : Oracle}
    (hf : q.facts ρ call) (he : EnvAsk q.env o ρ) (h : p.check q = true) :
    p.Runs o call q.fuel := by
  unfold check at h
  split at h <;> try contradiction
  rename_i first hf0
  obtain ⟨last, hl, _, same⟩ := walk_sound hf he h (.evm p.last) (by simp [tail])
  have ends : ∃ r, iterate (EVM.Program.block o call p.last) q.fuel
      (0, [], State.initial call) = some r ∧ observe call r.2 r.1 = (last.eval ρ).obs := by
    cases hp : q.paid <;> simp only [Row.tree, Query.facts, hp, Bool.false_eq_true, ↓reduceIte] at hl hf
    all_goals first | exact evmSymTree_ends hf o _ he hl | exact evmSymTreeValue_ends hf o _ he hl
  obtain ⟨r, hit, obs⟩ := ends
  refine ⟨r, hit, fun row hr => ?_⟩
  rw [obs, same]
  exact (List.mem_cons.mp hr).elim (fun e => e.symm ▸ Row.sound hf he hf0)
    (fun hm => (walk_sound hf he h row hm).elim fun _ ht =>
      ht.2.1.trans (congrArg (fun x => some x.obs) ht.2.2))

/-- info: 'SolidCore.Refinement.Universal.Path.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.sound

end SolidCore.Refinement.Universal
