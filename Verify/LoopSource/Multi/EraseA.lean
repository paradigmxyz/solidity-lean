import Verify.LoopSource.Multi.WhileA

/-!
# Statements around a `while` loop that ends at its abstract exit

`runs_whileA` (`WhileA.lean`) runs one `while` statement from the state `wd.S1` to some header words
at which the invariant holds and the condition is zero. This module runs a statement list with
that loop in it, `pre ++ whileLoop cnd body :: post`:

* `pre` erases (by any `f` whose erasures run, such as `eraseStep`) to a branch `bpre` whose
  normal ends are all `wd.S1` (`endsAt`, decided on the branch); its other ends (reverts, returns)
  end the list there, as `runsSeq` does;
* the loop runs at the call valuation `ρ` (`runs_whileA`);
* `post` erases at the header `wd.H E` to `bpost`, which runs at the exit valuation
  `wd.at_ E ρ g`: `StmtRuns` holds at every valuation, so at that one.

`runs_list_whileA`: the list ends, either at an end of `bpre` other than a normal one at the call
valuation, or at `bpost` at some exit valuation with the invariant and a zero condition. The
words of `bpost` may name the header's fresh words; nothing about them is assumed beyond what
`ExitA` gives.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant

/-- Every normal end of the branch is `S`. -/
def endsAt (S : SymState) : Br → Bool
  | .leaf (.normal S') => decide (S' = S)
  | .leaf _ => true
  | .ite _ t e => endsAt S t && endsAt S e

theorem eval_endsAt {S : SymState} : ∀ {b : Br}, endsAt S b = true →
    ∀ ρ S', b.eval ρ = .normal S' → S' = S
  | .leaf (.normal S0), h, ρ, S', he => by
    simp only [endsAt, decide_eq_true_eq] at h
    simp only [Br.eval, Leaf.normal.injEq] at he
    exact he ▸ h
  | .leaf (.returned _ _ _), _, ρ, S', he => by simp [Br.eval] at he
  | .leaf (.reverted _), _, ρ, S', he => by simp [Br.eval] at he
  | .ite c t e, h, ρ, S', he => by
    simp only [endsAt, Bool.and_eq_true] at h
    simp only [Br.eval] at he
    split at he
    · exact eval_endsAt h.2 ρ S' he
    · exact eval_endsAt h.1 ρ S' he

/-- **A prefix, then a suffix from the state the prefix ends at**: the prefix's erasure runs at
`ρ`; where it ends normally (only at `S1`), the suffix's run gives `Q`. -/
theorem runs_prefix {E : EraseEnv} {n : Nat} {ctx : Context} {f : Stmt → SymState → Option Br}
    (hf : ∀ s S b, f s S = some b → StmtRuns E n ctx s S b) {S1 : SymState} {suf : List Stmt}
    {ρ : Val} {Q : Result → Prop}
    (hsuf : ∀ rt, StmtRel ρ E ctx rt S1 →
      ∃ r, Stmt.evalList n E.tbl ctx rt suf = .done (.ok r) ∧ Q r) :
    ∀ pre S0 bpre rt, eraseSeq f pre S0 = some bpre → (∀ S, bpre.eval ρ = .normal S → S = S1) →
      StmtRel ρ E ctx rt S0 →
      ∃ r, Stmt.evalList n E.tbl ctx rt (pre ++ suf) = .done (.ok r) ∧
        ((∀ S, bpre.eval ρ ≠ .normal S) ∧ LeafRel ρ E ctx r (bpre.eval ρ) ∨
          (∃ S, bpre.eval ρ = .normal S) ∧ Q r) := by
  intro pre
  induction pre with
  | nil =>
    intro S0 bpre rt h hend hrel
    simp only [eraseSeq, Option.some.injEq] at h
    subst h
    have hS := hend S0 rfl
    subst hS
    obtain ⟨r, hr, hq⟩ := hsuf rt hrel
    exact ⟨r, by simpa using hr, Or.inr ⟨⟨_, rfl⟩, hq⟩⟩
  | cons s rest ih =>
    intro S0 bpre rt h hend hrel
    simp only [eraseSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b1, h1, hb⟩ := h
    obtain ⟨r1, hr1, hl1⟩ := hf s S0 b1 h1 ρ rt hrel
    have hbe := Br.bind_eval ρ hb
    simp only [List.cons_append, Stmt.evalList, hr1, bind, EvmCompiler.Simulation.Interaction.bind]
    revert hl1 hbe
    cases b1.eval ρ with
    | normal S1' =>
      intro hl1 hbe
      obtain ⟨c, hc, hce⟩ := hbe
      cases r1 <;> simp only [LeafRel] at hl1
      rename_i rt1
      obtain ⟨r, hr, hq⟩ := ih S1' c rt1 hc (fun S hS => hend S (hce.trans hS)) hl1
      exact ⟨r, hr, by rw [hce]; exact hq⟩
    | raised _ =>
      intro hl1 hbe
      cases r1 <;> simp only [LeafRel] at hl1
      refine ⟨_, rfl, Or.inl ⟨fun S hS => ?_, by rw [hbe]; exact hl1⟩⟩
      rw [hbe] at hS
      exact Leaf.noConfusion hS
    | returned S1' vs =>
      intro hl1 hbe
      cases r1 <;> simp only [LeafRel] at hl1
      refine ⟨_, rfl, Or.inl ⟨fun S hS => ?_, by rw [hbe]; exact hl1⟩⟩
      rw [hbe] at hS
      exact Leaf.noConfusion hS
    | reverted p =>
      intro hl1 hbe
      cases p <;> cases r1 <;> simp only [LeafRel] at hl1
      all_goals exact ⟨_, rfl, Or.inl ⟨fun S hS => by rw [hbe] at hS; exact Leaf.noConfusion hS,
        by rw [hbe]; exact hl1⟩⟩

/-- **A statement list around one `while` loop**, the loop ending at its abstract exit: the list
ends at a non-normal end of the prefix's erasure at the call valuation, or at the suffix's erasure
at some exit valuation where the invariant holds and the condition is zero. -/
theorem runs_list_whileA {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop}
    {μ : Val → Val → Nat} (ho : OblA E wd I μ) {ctx : Context} {n : Nat} {cnd : Expr}
    {body : Stmt} (hk : wd.k + loopFuel ≤ n) (hchk : checkA E wd cnd body = true)
    {f : Stmt → SymState → Option Br} (hf : ∀ s S b, f s S = some b → StmtRuns E (n + 1) ctx s S b)
    {pre post : List Stmt} {S0 : SymState} {bpre bpost : Br}
    (hpre : eraseSeq f pre S0 = some bpre) (hends : endsAt wd.S1 bpre = true)
    (hpost : eraseSeq f post (wd.H E) = some bpost) {ρ : Val} {rt : Runtime}
    (hrel : StmtRel ρ E ctx rt S0) :
    ∃ r, Stmt.evalList (n + 1) E.tbl ctx rt (pre ++ .whileLoop cnd body :: post) = .done (.ok r) ∧
      ((∀ S, bpre.eval ρ ≠ .normal S) ∧ LeafRel ρ E ctx r (bpre.eval ρ) ∨
        (∃ S, bpre.eval ρ = .normal S) ∧
        ∃ g : Nat → Nat, (∀ j, g j < Generic.wordSize) ∧ I ρ (wd.at_ E ρ g) ∧
          wd.c.eval (wd.at_ E ρ g) = 0 ∧
          LeafRel (wd.at_ E ρ g) E ctx r (bpost.eval (wd.at_ E ρ g))) := by
  refine runs_prefix hf (S1 := wd.S1) (suf := .whileLoop cnd body :: post) ?_ pre S0 bpre rt hpre
    (eval_endsAt hends ρ) hrel
  intro rt0 hrel0
  obtain ⟨r1, hr1, g, hg, hI, hc, hl⟩ := runs_whileA ho hk hchk ρ rt0 hrel0
  cases r1 <;> simp only [LeafRel] at hl
  rename_i rt1
  obtain ⟨r, hr, hl2⟩ := runs_seq hf post (wd.H E) bpost hpost (wd.at_ E ρ g) rt1 hl
  refine ⟨r, ?_, g, hg, hI, hc, hl2⟩
  simp only [Stmt.evalList, hr1, bind, EvmCompiler.Simulation.Interaction.bind]
  exact hr

/-- info: 'Verify.LoopSource.Multi.runs_list_whileA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms runs_list_whileA

end Verify.LoopSource.Multi
