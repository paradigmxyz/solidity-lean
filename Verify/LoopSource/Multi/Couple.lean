import Verify.LoopSource.Multi.ExitU
import Verify.LoopSource.Multi.RunF

/-!
# The MIR loop coupled to the source loop

`OblF` (`RunF.lean`) lets a cut-point certificate's exit leaves show any observable `F ρ` of the call
valuation. For a source `while` loop that ends at its own exit (`srcExit`, `ExitU.lean`), the observable
is the source's tree at that exit, `F ρ = (T.eval (srcExit E wd ρ)).obs`, which no tree over the call's
words names. This module proves `OblF` for it from obligations about single leaves, by coupling the MIR
loop to the source loop:

* `θ : Nat → WExpr` gives each source header word as a word over the MIR header valuation, and
  `toSrcθ` is the source header valuation it makes (the call's words, then `θ`'s).
* the record `recA` is the source loop's: its invariant is `IterP` (the source invariant, and "this is
  `iterV k` with a nonzero condition before"), its measure the source's.
* the leaf obligations (`oblF_coupled`'s premises): an entry back edge lands on the source's state
  before the loop (`iterV 0`); an iteration back edge has a nonzero source condition and lands on the
  source's step (`iterV (k + 1)`); an iteration exit has a zero source condition and shows the source
  tree at the coupled valuation; an entry exit shows the source tree at `srcExit`.

So every MIR back edge is exactly one source step, and the MIR exit is at the first step count with a
zero source condition, which is `srcExit` (`srcExit_eq`). The source's measure bounds the MIR loop.
-/

namespace Verify.LoopSource.Multi
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered SolidCore.Solidity.Source SolidCore.Refinement
open SolidCore.Refinement.Generic SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Interface Verify.LoopSource.Equiv Verify.LoopSource.Invariant

/-- Every `iterV` is a header valuation of words below `2 ^ 256`. -/
theorem iterV_at (E : EraseEnv) (wd : WhileData) (ρ : Val) :
    ∀ k, ∃ f : Nat → Nat, (∀ j, f j < Generic.wordSize) ∧ iterV E wd ρ k = wd.at_ E ρ f
  | 0 => ⟨fun j => ((entries wd.S1 wd.slots).getD j (.lit 0)).eval ρ, fun _ => WExpr.eval_lt _ _, rfl⟩
  | k + 1 => ⟨wd.stepV (iterV E wd ρ k), fun _ => WExpr.eval_lt _ _, rfl⟩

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

/-- The source header valuation the coupling `θ` makes of a MIR header valuation. -/
def toSrcθ (E : EraseEnv) (wd : WhileData) (n : Nat) (θ : Nat → WExpr) (σ : Val) : Val :=
  wd.at_ E (trunc n σ) (fun j => (θ j).eval σ)

/-- **The source loop's record over the call valuation**, with the step count in its invariant. -/
def recA (E : EraseEnv) (wd : WhileData) (I : Val → Val → Prop) (μ : Val → Val → Nat) (ρ : Val) :
    LoopRecord :=
  { H := wd.H E, P := IterP E wd I ρ, m := μ ρ, c := wd.c, bb := .leaf (.normal (wd.H E)) }

/-- **The coupled leaves meet `OblF`** for the source tree at the source's own exit. -/
theorem oblF_coupled {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop} {μ : Val → Val → Nat}
    (ho : OblA E wd I μ) {n : Nat} {θ : Nat → WExpr} {X : Val → Prop} {cases : List Facts}
    {T : Tree} {le li : List (Facts × Out)}
    (hentry_exit : ∀ ρ : Val, ρ.args.length = n → ρ.Ok → E.facts.Hold ρ → ∀ p ∈ le, p.1.Hold ρ →
      ∀ T', p.2 = .exit T' → (T'.eval ρ).obs = (T.eval (srcExit E wd ρ)).obs)
    (hentry_back : ∀ ρ : Val, ρ.args.length = n → ρ.Ok → E.facts.Hold ρ → ∀ p ∈ le, p.1.Hold ρ →
      ∀ hs, p.2 = .back hs →
        (∀ j, j < wd.len → (θ j).eval (nextVal n ρ hs) =
          ((entries wd.S1 wd.slots).getD j (.lit 0)).eval ρ) ∧ X (nextVal n ρ hs))
    (hiter_exit : ∀ σ : Val, n ≤ σ.args.length → σ.Ok → E.facts.Hold (trunc n σ) →
      IterP E wd I (trunc n σ) (toSrcθ E wd n θ σ) → X σ → ∀ p ∈ li, p.1.Hold σ →
      ∀ T', p.2 = .exit T' →
        wd.c.eval (toSrcθ E wd n θ σ) = 0 ∧ (T'.eval σ).obs = (T.eval (toSrcθ E wd n θ σ)).obs)
    (hiter_back : ∀ σ : Val, n ≤ σ.args.length → σ.Ok → E.facts.Hold (trunc n σ) →
      IterP E wd I (trunc n σ) (toSrcθ E wd n θ σ) → X σ → ∀ p ∈ li, p.1.Hold σ →
      ∀ hs, p.2 = .back hs →
        wd.c.eval (toSrcθ E wd n θ σ) ≠ 0 ∧
        (∀ j, j < wd.len → (θ j).eval (nextVal n σ hs) = (wd.step j).eval (toSrcθ E wd n θ σ)) ∧
        X (nextVal n σ hs))
    (hfacts : ∀ σ : Val, n ≤ σ.args.length → σ.Ok → E.facts.Hold (trunc n σ) →
      IterP E wd I (trunc n σ) (toSrcθ E wd n θ σ) → X σ → ∃ F ∈ cases, F.Hold σ) :
    OblF (recA E wd I μ) (toSrcθ E wd n θ) X (fun ρ => E.facts.Hold ρ ∧ ρ.Ok) n cases
      (fun ρ => (T.eval (srcExit E wd ρ)).obs) le li where
  entry ρ hlen hok hA p hp hh := by
    cases h2 : p.2 with
    | exit T' => exact hentry_exit ρ hlen hok hA.1 p hp hh T' h2
    | back hs =>
      obtain ⟨hθ, hX⟩ := hentry_back ρ hlen hok hA.1 p hp hh hs h2
      refine ⟨⟨?_, 0, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hX⟩
      · have he : toSrcθ E wd n θ (nextVal n ρ hs) = headVal ρ (wd.base E) wd.S1 wd.slots := by
          simp only [toSrcθ, WhileData.at_, trunc_nextVal hlen.ge hs, trunc_self hlen]
          exact extV_congr ρ _ _ hθ
        show I ρ (toSrcθ E wd n θ (nextVal n ρ hs))
        rw [he]
        exact ho.init ρ hok hA.1
      · simp only [toSrcθ, WhileData.at_, trunc_nextVal hlen.ge hs, trunc_self hlen, iterV,
          headVal]
        exact extV_congr ρ _ _ hθ
  iter σ hl hok hA hP hX p hp hh := by
    cases h2 : p.2 with
    | exit T' =>
      obtain ⟨hc, hobs⟩ := hiter_exit σ hl hok hA.1 hP hX p hp hh T' h2
      obtain ⟨_, k, hk, hprev⟩ := hP
      show (T'.eval σ).obs = (T.eval (srcExit E wd (trunc n σ))).obs
      rw [srcExit_eq (k := k) (hk ▸ hc) hprev, ← hk]
      exact hobs
    | back hs =>
      obtain ⟨hc, hθ, hX'⟩ := hiter_back σ hl hok hA.1 hP hX p hp hh hs h2
      obtain ⟨hI, k, hk, hprev⟩ := hP
      obtain ⟨f, hf, hkf⟩ := iterV_at E wd (trunc n σ) k
      have hσ : toSrcθ E wd n θ σ = wd.at_ E (trunc n σ) f := hk.trans hkf
      have hnext : toSrcθ E wd n θ (nextVal n σ hs) =
          wd.at_ E (trunc n σ) (wd.stepV (wd.at_ E (trunc n σ) f)) := by
        simp only [toSrcθ, WhileData.at_, trunc_nextVal hl hs]
        refine extV_congr _ _ _ fun j hj => ?_
        rw [hθ j hj, hσ]
        rfl
      rw [hσ] at hI hc
      refine ⟨⟨⟨?_, k, hk, hprev⟩, ?_, ⟨?_, k + 1, ?_, fun k' hk' => ?_⟩, ?_⟩, hX'⟩
      · rw [hσ]; exact hI
      · show wd.c.eval (toSrcθ E wd n θ σ) ≠ 0
        rw [hσ]; exact hc
      · show I (trunc n σ) (toSrcθ E wd n θ (nextVal n σ hs))
        rw [hnext]
        exact ho.pres (trunc n σ) f hok hA.1 hf hI hc
      · rw [hnext, iterV, hkf]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h | rfl
        · exact hprev k' h
        · rw [hkf]; exact hc
      · show μ (trunc n σ) (toSrcθ E wd n θ (nextVal n σ hs)) < μ (trunc n σ) (toSrcθ E wd n θ σ)
        rw [hnext, hσ]
        exact ho.dec (trunc n σ) f hok hA.1 hf hI hc
  facts σ hl hok hA hP hX := hfacts σ hl hok hA.1 hP hX

/-- info: 'Verify.LoopSource.Multi.oblF_coupled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oblF_coupled

end Verify.LoopSource.Multi
