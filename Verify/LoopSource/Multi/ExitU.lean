import Verify.LoopSource.Multi.WhileA

/-!
# The source loop's own exit

`runs_whileA` ends a `while` loop at **some** header words where the invariant holds and the condition
is zero. Equivalence with the bytecode needs the words the source loop actually ends with, so this
module names them and proves the run ends there.

* `iterV E wd ρ k`: the header valuation after `k` steps of the body from the state before the loop
  (`headVal`, the `0`-th), each step `wd.stepV`.
* `srcExit E wd ρ`: `iterV` at the first step count where the condition is zero (`Nat.find`, classical;
  the state before the loop when there is none, which never happens under `OblA`).
* `runs_whileU`: under `OblA` the run ends at the header with exactly `srcExit`'s words: the exit
  valuation `wd.at_ E ρ g` of `ExitA` is `srcExit E wd ρ`. The proof strengthens the invariant with "this
  is `iterV k`, and the condition was nonzero at every earlier step count", which every obligation
  of `OblA` preserves, so the exit is the first step count with a zero condition.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant

/-- The header valuation after `k` steps of the body from the state before the loop. -/
def iterV (E : EraseEnv) (wd : WhileData) (ρ : Val) : Nat → Val
  | 0 => headVal ρ (wd.base E) wd.S1 wd.slots
  | k + 1 => wd.at_ E ρ (wd.stepV (iterV E wd ρ k))

open Classical in
/-- **The source loop's exit valuation**: `iterV` at the first step count with a zero condition. -/
noncomputable def srcExit (E : EraseEnv) (wd : WhileData) (ρ : Val) : Val :=
  if h : ∃ k, wd.c.eval (iterV E wd ρ k) = 0 then iterV E wd ρ (Nat.find h)
  else headVal ρ (wd.base E) wd.S1 wd.slots

/-- The invariant with the step count: `σ` is `iterV k`, and the condition was nonzero before. -/
def IterP (E : EraseEnv) (wd : WhileData) (I : Val → Val → Prop) (ρ σ : Val) : Prop :=
  I ρ σ ∧ ∃ k, σ = iterV E wd ρ k ∧ ∀ k' < k, wd.c.eval (iterV E wd ρ k') ≠ 0

/-- **The obligations carry the step count.** -/
theorem OblA.iter {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop} {μ : Val → Val → Nat}
    (ho : OblA E wd I μ) : OblA E wd (IterP E wd I) μ where
  init ρ hok hf := ⟨ho.init ρ hok hf, 0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  bound := ho.bound
  guards ρ f hok hfacts hf hJ hc := ho.guards ρ f hok hfacts hf hJ.1 hc
  pres ρ f hok hfacts hf hJ hc := by
    obtain ⟨hI, k, hk, hprev⟩ := hJ
    refine ⟨ho.pres ρ f hok hfacts hf hI hc, k + 1, by rw [iterV, ← hk], fun k' hk' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h | rfl
    · exact hprev k' h
    · rw [← hk]; exact hc
  dec ρ f hok hfacts hf hJ hc := ho.dec ρ f hok hfacts hf hJ.1 hc

/-- **The loop ends at its own exit**: `runs_whileA`'s exit valuation is `srcExit`. -/
theorem runs_whileU {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop} {μ : Val → Val → Nat}
    (ho : OblA E wd I μ) {ctx : Context} {n : Nat} {cnd : Expr} {body : Stmt}
    (hk : wd.k + loopFuel ≤ n) (hchk : checkA E wd cnd body = true) :
    ∀ ρ rt, StmtRel ρ E ctx rt wd.S1 →
      ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.whileLoop cnd body) = .done (.ok r) ∧
        ∃ g : Nat → Nat, (∀ j, g j < Generic.wordSize) ∧ I ρ (wd.at_ E ρ g) ∧
          wd.c.eval (wd.at_ E ρ g) = 0 ∧ LeafRel (wd.at_ E ρ g) E ctx r (.normal (wd.H E)) ∧
          wd.at_ E ρ g = srcExit E wd ρ := by
  intro ρ rt hrel
  obtain ⟨r, hr, g, hg, ⟨hI, k, hkσ, hprev⟩, hc, hl⟩ := runs_whileA ho.iter hk hchk ρ rt hrel
  refine ⟨r, hr, g, hg, hI, hc, hl, ?_⟩
  have hex : ∃ k, wd.c.eval (iterV E wd ρ k) = 0 := ⟨k, hkσ ▸ hc⟩
  classical
  have hfind : Nat.find hex = k := by
    apply le_antisymm (Nat.find_min' hex (hkσ ▸ hc))
    by_contra hlt
    exact hprev _ (Nat.lt_of_not_le hlt) (Nat.find_spec hex)
  simp only [srcExit, dite_eq_left hex, hfind, hkσ]

/-- **The first step count with a zero condition is `srcExit`.** -/
theorem srcExit_eq {E : EraseEnv} {wd : WhileData} {ρ : Val} {k : Nat}
    (hc : wd.c.eval (iterV E wd ρ k) = 0)
    (hprev : ∀ k' < k, wd.c.eval (iterV E wd ρ k') ≠ 0) : srcExit E wd ρ = iterV E wd ρ k := by
  have hex : ∃ k, wd.c.eval (iterV E wd ρ k) = 0 := ⟨k, hc⟩
  classical
  have hfind : Nat.find hex = k := by
    apply le_antisymm (Nat.find_min' hex hc)
    by_contra hlt
    exact hprev _ (Nat.lt_of_not_le hlt) (Nat.find_spec hex)
  simp only [srcExit, dite_eq_left hex, hfind]

/-- info: 'Verify.LoopSource.Multi.runs_whileU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms runs_whileU

end Verify.LoopSource.Multi
