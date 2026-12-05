import Verify.Spec.TreeLoop
import Verify.LoopSource.Multi.ExitFacts
import Verify.LoopSource.Multi.CertA

/-!
# The exported spec at the source loop's own exit

On the abstract-exit route the source shows the tree `T` at its exit valuation `srcExit`, whose header
words are no expression of the call's words. `TreeMeetsA` is `TreeMeetsFixed` with those words abstract:
for every call and every header words `g` below `2 ^ 256` at which `H` holds, the spec's postcondition
holds of the tree at the header valuation. `onF_post_abs` gives the driver's `OnF` premises from it, when the
loop's invariant and its zero condition imply `H` (`exitA_of_oblA`).

With no function spec of the selector `OnF` of the export holds of anything; the driver's check
(`exportedCheck`, `selOnly`) asks for one, as on the other loop routes.
-/

namespace Verify.LoopSource.Multi
open SolarTV SolidCore.Refinement SolidCore.Refinement.Generic SolidCore.Solidity.Source
open SolidCore.Refinement.Generic.Loop Verify.LoopSource.Generic Verify.LoopSource.Invariant
open SolidCore.Spec SolidCore.Spec.TreeLoop
open SolidCore.Refinement.Shapes (bundlePost bundleAllowed ctxOfCall idStep)

/-- **The spec at abstract header words**: `TreeMeetsFixed` of the tree at `extV` of the call's valuation
with header words `g` at which `H` holds. -/
def TreeMeetsA (b : Bundle) (fs : FnSpec) (ctx : Ctx) (n : Nat) (T : Tree) (base len : Nat)
    (H : Val → Prop) : Prop :=
  ∀ (args : List Nat) (s : Storage) (iargs : List Int) (pre : SolidCore.Spec.State) (g : Nat → Nat),
    args.length = n → (∀ a ∈ args, a < 2 ^ 256) → (∀ k, s k < 2 ^ 256) →
    (∀ j, g j < 2 ^ 256) →
    decodeWords fs.params args = some iargs → pre.storage = s → pre.time ≤ ctx.timestamp →
    b.satAll fs.requires (mkEnv ctx iargs [] pre pre) →
    b.satAll b.spec.invariants (mkEnv ctx iargs [] pre pre) →
    H (extV ⟨args, s, solHash, callerWord⟩ base len g) →
    Post b fs ctx pre pre.ghost (T.eval (extV ⟨args, s, solHash, callerWord⟩ base len g)).obs iargs

/-- **The exported postcondition at the loop's own exit**, from `TreeMeetsA` of every function spec of the
selector, when the invariant and the zero condition imply `H`. -/
theorem onF_post_abs {E : EraseEnv} {wd : WhileData} {I : Val → Val → Prop} {μ : Val → Val → Nat}
    (ho : OblA E wd I μ) {b : Bundle} {sel : Nat} {fn : FunctionDef} {ws : List Nat} {T : Tree}
    (hsel : sel < 2 ^ 32) {H : Val → Prop}
    (hA : ∀ σ args, ArgsOk fn ws args →
      E.facts.Hold ⟨args, slotValue σ, solHash, callerWord⟩ ∧ Val.Ok ⟨args, slotValue σ, solHash, callerWord⟩)
    (hH : ∀ ρ σ, I ρ σ → wd.c.eval σ = 0 → H σ)
    (hm : ∀ fs ∈ b.spec.specs, fs.selector = sel →
      TreeMeetsA b fs ctx0 fn.params.length T (wd.base E) wd.len H) :
    OnF sel fn ws (fun ρ => (T.eval (srcVal E wd (fun _ => True) ρ)).obs) (bundlePost b ctxOfCall idStep) := by
  rintro σ args ha fs hfs iargs pre hpre
  rw [ctxOfCall_selCall] at hpre ⊢
  obtain ⟨hs, hdec, hst, ht, hreq, hinv⟩ := pre_selCall hsel ha.2.1 hpre
  obtain ⟨hfa, hok⟩ := hA σ args ha
  obtain ⟨g, hg, hI, hc, hex⟩ := exitA_of_oblA ho hok hfa
  show Post b fs ctx0 pre (idStep (selCall sel σ args) pre.ghost) (T.eval (srcVal E wd (fun _ => True) ⟨args, slotValue σ, solHash, callerWord⟩)).obs iargs
  rw [srcVal_pos (G := fun _ => True) trivial, hex]
  exact hm fs hfs hs args (slotValue σ) iargs pre g ha.1 ha.2.1 (fun k => slotValue_lt σ k) hg hdec
    hst ht hreq hinv (hH _ _ hI hc)

/-- The allowed statuses follow. -/
theorem onF_allowed_abs {sel : Nat} {fn : FunctionDef} {ws : List Nat} {F : Val → Observable}
    {b : Bundle} (h : OnF sel fn ws F (bundlePost b ctxOfCall idStep)) :
    OnF sel fn ws F (bundleAllowed b ctxOfCall) :=
  fun σ args ha => allowed_of_post (h σ args ha)

/-- info: 'Verify.LoopSource.Multi.onF_post_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onF_post_abs

end Verify.LoopSource.Multi
