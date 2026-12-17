import Verify.LoopSource.Invariant.While
import Verify.LoopSource.Multi.StepA

/-!
# A `while` loop through its invariant alone: the abstract exit

`Invariant.runs_while` (`Invariant/While.lean`) ends a `while` loop in the header with its `exit`
words: closed forms over the words before the loop, which `Obl.exit` ties to the loop and which a
generator has to propose (`GenWhile.exitOf` fits them to concrete runs among the words before the
loop, `0`, `1` and the call's words). A loop whose results have no such closed form (a sum, a
search, a count of matches) gets none, and stays refused.

This module ends the loop without closed forms. The loop's own rule (`whileLoop_of_erased`) takes any
condition the exit proves; here it is `ExitA E wd I ρ ctx`: **some** header words `f`, below
`2 ^ 256`, at which the invariant holds and the condition is zero, and which the runtime after the
loop shows at the header `wd.H E`. The deterministic run ends in one such `f`, its own words, so
nothing is assumed: the statement after the loop is proved for every `f` the facts allow, which
includes the one the run reaches.

* `OblA E wd I μ`: `Invariant.Obl` without its `exit` field (initiation, the measure's bound,
  guards, preservation and descent). `OblA.of_obl` forgets the closed form.
* `whileObl_of_oblA`: `OblA` gives `WhileObl` with the abstract exit.
* `runs_whileA`: a loop whose data checks (`Invariant.check`, which never reads `exit`) and whose
  `OblA` holds runs to a result `ExitA` relates to the header.

Nothing here names a contract. The words above `base` are `extV`'s: below `base` the valuation is
the call's (`eval_extV_below`), so every fact of the call still holds at the exit valuation.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant

/-- **The obligations of a `while` loop's data without its exit words**: `Invariant.Obl` less
`exit`, for an invariant `I ρ σ` and a measure `μ ρ σ` of header valuations over the call `ρ`. -/
structure OblA (E : EraseEnv) (wd : WhileData) (I : Val → Val → Prop) (μ : Val → Val → Nat) :
    Prop where
  /-- Initiation: the invariant holds before the loop. -/
  init : ∀ ρ, ρ.Ok → E.facts.Hold ρ → I ρ (headVal ρ (wd.base E) wd.S1 wd.slots)
  /-- The measure before the loop is below the loop's fuel. -/
  bound : ∀ ρ, ρ.Ok → E.facts.Hold ρ → μ ρ (headVal ρ (wd.base E) wd.S1 wd.slots) < loopFuel
  /-- Where the condition is not zero, no overflow guard of the body fires. -/
  guards : ∀ ρ (f : Nat → Nat), ρ.Ok → E.facts.Hold ρ → (∀ j, f j < Generic.wordSize) →
    I ρ (wd.at_ E ρ f) → wd.c.eval (wd.at_ E ρ f) ≠ 0 → ∀ g ∈ wd.gs, g.eval (wd.at_ E ρ f) = 0
  /-- Preservation: the invariant holds after the step. -/
  pres : ∀ ρ (f : Nat → Nat), ρ.Ok → E.facts.Hold ρ → (∀ j, f j < Generic.wordSize) →
    I ρ (wd.at_ E ρ f) → wd.c.eval (wd.at_ E ρ f) ≠ 0 →
      I ρ (wd.at_ E ρ (wd.stepV (wd.at_ E ρ f)))
  /-- The measure falls. -/
  dec : ∀ ρ (f : Nat → Nat), ρ.Ok → E.facts.Hold ρ → (∀ j, f j < Generic.wordSize) →
    I ρ (wd.at_ E ρ f) → wd.c.eval (wd.at_ E ρ f) ≠ 0 →
      μ ρ (wd.at_ E ρ (wd.stepV (wd.at_ E ρ f))) < μ ρ (wd.at_ E ρ f)

/-- The closed-form obligations give the abstract ones. -/
theorem OblA.of_obl {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop} {μ : Val → Val → Nat}
    (ho : Obl E wd I μ) : OblA E wd I μ :=
  ⟨ho.init, ho.bound, ho.guards, ho.pres, ho.dec⟩

/-- **The loop's abstract exit**: some header words `f`, below `2 ^ 256`, at which the invariant holds
and the condition is zero, and at which the result is a normal end the header `wd.H E` shows. -/
def ExitA (E : EraseEnv) (wd : WhileData) (I : Val → Val → Prop) (ρ : Val) (ctx : Context)
    (r : Result) : Prop :=
  ∃ f : Nat → Nat, (∀ j, f j < Generic.wordSize) ∧ I ρ (wd.at_ E ρ f) ∧
    wd.c.eval (wd.at_ E ρ f) = 0 ∧ LeafRel (wd.at_ E ρ f) E ctx r (.normal (wd.H E))

/-- **The abstract obligations give `WhileObl`** at the header, for the call valuation `ρ`, with the
exit condition `ExitA`. -/
theorem whileObl_of_oblA {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop}
    {μ : Val → Val → Nat} (ho : OblA E wd I μ) {ctx : Context} {cnd : Expr} {body : Stmt}
    (hchk : checkA E wd cnd body = true) {ρ : Val} (hok : ρ.Ok) (hfacts : E.facts.Hold ρ) :
    WhileObl wd.k E ctx cnd body (wd.H E) (HeadP E wd I ρ) (μ ρ) (ExitA E wd I ρ ctx) wd.c
      (guards wd.gs (.leaf (.normal wd.S2))) := by
  simp only [checkA, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨_, hK⟩, hc⟩, hb⟩, hS2⟩ := hchk
  refine ⟨hc, runs_eraseStepA E ctx wd.k body _ _ hb, ?_, ?_⟩
  · rintro σ rt ⟨f, hf, rfl, hI⟩ hrel hz
    exact ⟨f, hf, hI, hz, hrel⟩
  · rintro σ ⟨f, hf, rfl, hI⟩ hnz
    have hg := ho.guards ρ f hok hfacts hf hI hnz
    have hany : (wd.gs.any fun g => g.eval (wd.at_ E ρ f) != 0) = false := by
      simp only [List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not]
      exact hg
    rw [guards_eval, hany]
    simp only [Bool.false_eq_true, ↓reduceIte, Br.eval, IterEnd]
    have hσ' : extV (wd.at_ E ρ f) (wd.base E) wd.len (wd.stepV (wd.at_ E ρ f)) =
        wd.at_ E ρ (wd.stepV (wd.at_ E ρ f)) := extV_extV ρ _ _ _ _
    refine ⟨wd.at_ E ρ (wd.stepV (wd.at_ E ρ f)),
      ⟨_, fun j => WExpr.eval_lt _ _, rfl, ho.pres ρ f hok hfacts hf hI hnz⟩,
      ho.dec ρ f hok hfacts hf hI hnz, fun rt h => ?_⟩
    rw [hS2] at h
    have := rel_of_inst hK h
    rw [← hσ']
    exact this

/-- **A `while` loop whose data checks and whose abstract obligations hold ends normally at the
header**, for some header words at which the invariant holds and the condition is zero, at every
statement fuel above `k + loopFuel`. -/
theorem runs_whileA {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop} {μ : Val → Val → Nat}
    (ho : OblA E wd I μ) {ctx : Context} {n : Nat} {cnd : Expr} {body : Stmt}
    (hk : wd.k + loopFuel ≤ n) (hchk : checkA E wd cnd body = true) :
    ∀ ρ rt, StmtRel ρ E ctx rt wd.S1 →
      ∃ r, Stmt.eval (n + 1) E.tbl ctx rt (.whileLoop cnd body) = .done (.ok r) ∧
        ExitA E wd I ρ ctx r := by
  intro ρ rt hrel
  have hchk' := hchk
  simp only [checkA, Bool.and_eq_true, decide_eq_true_eq] at hchk'
  obtain ⟨⟨⟨⟨hS, hK⟩, _⟩, _⟩, _⟩ := hchk'
  have hobl := whileObl_of_oblA (ctx := ctx) ho hchk hrel.ok hrel.facts
  have hrel0 := rel_header wd.slots hS hK hrel
  have hp0 : HeadP E wd I ρ (headVal ρ (wd.base E) wd.S1 wd.slots) :=
    ⟨_, fun j => WExpr.eval_lt _ _, rfl, ho.init ρ hrel.ok hrel.facts⟩
  have hb := ho.bound ρ hrel.ok hrel.facts
  exact whileLoop_of_erased hobl hp0 hrel0 (n + 1) (by omega)

/-- info: 'Verify.LoopSource.Multi.runs_whileA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms runs_whileA

end Verify.LoopSource.Multi
