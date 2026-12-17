import Verify.LoopSource.Multi.ExitU

/-!
# What holds at the source loop's own exit

`exitA_of_oblA`: under the abstract obligations, the source's exit valuation `srcExit` is the header
valuation `wd.at_ E ρ g` of some words `g` below `2 ^ 256` at which the invariant holds and the condition
is zero. A specification of the function is then checked on the tree at those words, with the
invariant and the zero condition as hypotheses, rather than on an expression of the call's words.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Refinement SolidCore.Refinement.Generic SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant

theorem exitA_of_oblA {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop} {μ : Val → Val → Nat}
    (ho : OblA E wd I μ) {ρ : Val} (hok : ρ.Ok) (hf : E.facts.Hold ρ) :
    ∃ g : Nat → Nat, (∀ j, g j < Generic.wordSize) ∧ I ρ (wd.at_ E ρ g) ∧
      wd.c.eval (wd.at_ E ρ g) = 0 ∧ srcExit E wd ρ = wd.at_ E ρ g := by
  have hJ := ho.iter
  suffices h : ∀ m (f : Nat → Nat), (∀ j, f j < Generic.wordSize) → μ ρ (wd.at_ E ρ f) = m →
      IterP E wd I ρ (wd.at_ E ρ f) →
      ∃ g : Nat → Nat, (∀ j, g j < Generic.wordSize) ∧ IterP E wd I ρ (wd.at_ E ρ g) ∧
        wd.c.eval (wd.at_ E ρ g) = 0 by
    obtain ⟨f0, hf0, h0⟩ : ∃ f0 : Nat → Nat, (∀ j, f0 j < Generic.wordSize) ∧
        headVal ρ (wd.base E) wd.S1 wd.slots = wd.at_ E ρ f0 :=
      ⟨_, fun j => WExpr.eval_lt _ _, rfl⟩
    have hi := hJ.init ρ hok hf
    rw [h0] at hi
    obtain ⟨g, hg, ⟨hI, k, hk, hprev⟩, hc⟩ := h _ f0 hf0 rfl hi
    refine ⟨g, hg, hI, hc, ?_⟩
    rw [hk] at hc ⊢
    exact srcExit_eq hc hprev
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f hfb hm hJf
    by_cases hc : wd.c.eval (wd.at_ E ρ f) = 0
    · exact ⟨f, hfb, hJf, hc⟩
    · have hp := hJ.pres ρ f hok hf hfb hJf hc
      have hd := hJ.dec ρ f hok hf hfb hJf hc
      exact ih _ (hm ▸ hd) _ (fun j => WExpr.eval_lt _ _) rfl hp

/-- info: 'Verify.LoopSource.Multi.exitA_of_oblA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exitA_of_oblA

end Verify.LoopSource.Multi
