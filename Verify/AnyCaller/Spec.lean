import Verify.Spec.TreeFrom
import Verify.ShapeSpecExport

/-!
# The exported spec from every caller, for typed parameters and on the stage's valid calls

`Verify/Spec/TreeFrom.lean`'s `holdsFn_of_tree_from` proves a function's spec of SolidCore's run
from every caller, at every value, from its symbolic-caller tree. It asks the parameters' bounds of
`widthsOf`, which knows word parameters only. Here:

* `holdsFnUnder_of_tree_from_onT` and `holdsFn_of_tree_fromT` are the same theorems with the bounds
  of `widthsOfT` (typed parameters included, such as `bytes4`): the bounds are only used for the
  value-carrying calls' revert (`source_run_value_from`), which takes `widthsOfT`; a `widthsOf`
  bound is one of `widthsOfT` (`widthsOf_T`).
* `holdsFn_genericValid_of_valueScope` carries one function spec from the calls of its function
  (`valueScope`) to every valid call of the generic stage (`Shapes.genericValid`): a call of
  another function has another selector, so no precondition of the spec holds of it.
* `post_allowed_of_holds`: from `Holds` on the valid calls, every result of a valid call meets
  the export's postcondition and allowed statuses (`Shapes.bundlePost`, `Shapes.bundleAllowed`).

The certify driver's published statement on the caller route "any" composes them, caller by caller,
with the bytecode's equality to the source from that caller (tools/certify/shape_gen.py,
`NAME.AnyCaller.published_any_spec`).
-/

namespace SolidCore.Verify.AnyCaller

open SolarTV SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Refinement.Generic
open SolidCore.Solidity SolidCore.Spec

/-- **`holdsFnUnder_of_tree_from_on` with typed parameter bounds** (`widthsOfT`). -/
theorem holdsFnUnder_of_tree_from_onT {fuel : Nat} {c : TypeCheck.CheckedContract}
    {d : Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) {fn : Fn}
    {f : Source.FunctionDef} (hsel : fn.sel < 2 ^ 32)
    (hfind : c.core.findFunctionBySelector? fn.sel = some f)
    (hlen : f.params.length = fn.params.length) {T : Tree}
    (hT : eraseFnSym (envOf c.core) fuel f = some T) {ws : List Nat}
    (hw : widthsOfT f.params f.paramAbiCleanups = some ws) (hpay : f.payable = false)
    {b : Bundle} {fs : FnSpec} {step : GhostStep}
    (hstep : ∀ call, valueScope fn s call → ∀ g, step call g = g) {P : Nat → List Nat → Prop}
    (hm : ∀ a, a < 2 ^ 160 → a ≠ selfAddress →
      TreeMeetsFixedOnAt a (P a) b fs (ctxAt a 0) fn.params.length T)
    (hv : ValueRefuses b fs) :
    ∀ a, a < 2 ^ 160 → a ≠ selfAddress →
      HoldsFnUnder (fun call => P a (callArgs call)) (solidCoreFrom a fuel) c (valueScope fn s) b
        (ctxOfCallFrom a) step fs := by
  intro a ha hne call hcall hq iargs pre hpre
  have hg := hstep call hcall pre.ghost
  obtain ⟨σ, v, hcov, hfull⟩ := hcall
  by_cases hv0 : v = 0
  · subst hv0
    exact holdsFnUnder_of_tree_from_on_zero hd hsel hfind hlen hT
      (fun call h => hstep call (zeroScope_valueScope h)) hm a ha hne call ⟨σ, hcov, hfull⟩ hq iargs
      pre hpre
  obtain ⟨hvlt, fn', hfn', args, hl, hargs, rfl⟩ := hfull
  simp only [List.mem_singleton] at hfn'
  subst hfn'
  rw [hg]
  refine ⟨_, source_run_value_from a hd hsel hfind hw hpay args (hl.trans hlen.symm) hargs hv0 hvlt σ,
    fun hok => by simp [rejected] at hok, fun hne' hsat => absurd hsat (hv a v iargs pre hv0 hvlt hne')⟩

/-- **`holdsFn_of_tree_from` with typed parameter bounds** (`widthsOfT`): a nonpayable function's
spec of SolidCore's run from every caller, at every value. -/
theorem holdsFn_of_tree_fromT {fuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State}
    {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) {fn : Fn} {f : Source.FunctionDef}
    (hsel : fn.sel < 2 ^ 32) (hfind : c.core.findFunctionBySelector? fn.sel = some f)
    (hlen : f.params.length = fn.params.length) {T : Tree}
    (hT : eraseFnSym (envOf c.core) fuel f = some T) {ws : List Nat}
    (hw : widthsOfT f.params f.paramAbiCleanups = some ws) (hpay : f.payable = false)
    {b : Bundle} {fs : FnSpec} {step : GhostStep}
    (hstep : ∀ call, valueScope fn s call → ∀ g, step call g = g)
    (hm : TreeMeetsFrom b fs fn.params.length T) (hv : ValueRefuses b fs) :
    ∀ a, a < 2 ^ 160 → a ≠ selfAddress →
      HoldsFn (solidCoreFrom a fuel) c (valueScope fn s) b (ctxOfCallFrom a) step fs :=
  fun a ha hne => HoldsFnUnder.holdsFn (holdsFnUnder_of_tree_from_onT (P := fun _ _ => True) hd hsel
    hfind hlen hT hw hpay hstep (fun a ha hne => (hm a ha hne).onAt) hv a ha hne)

/-- **One function spec on every valid call of the generic stage**, from its `HoldsFn` on the calls
of the function of its selector at every value (`valueScope`). -/
theorem holdsFn_genericValid_of_valueScope {S : Sem} {p : S.Prog} {fns : List Fn}
    {s : List (Nat × Nat)} {b : Bundle} {ctxOf : Call → Ctx} {step : GhostStep} {fs : FnSpec}
    {fn : Fn} (hfn : fn.sel = fs.selector)
    (hok : Shapes.selOk fns fn.sel fn.params.length = true)
    (h : HoldsFn S p (valueScope fn s) b ctxOf step fs) :
    HoldsFn S p (Shapes.genericValid fns s) b ctxOf step fs := by
  rintro _ ⟨σ, v, hcov, hv, g, hg, args, hlen, hargs, rfl⟩ iargs pre hpre
  have hk := List.all_eq_true.mp hok g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hk
  obtain ⟨hlt, hk⟩ := hk
  by_cases he : g.sel = fn.sel
  · have hl := hk.resolve_left (not_not.mpr he)
    exact h _ ⟨σ, v, hcov, hv, fn, List.mem_singleton_self _, args, hlen.trans hl, hargs, by rw [he]⟩
      iargs pre hpre
  · exact absurd hpre (Shapes.not_pre_of_sel hlt (hfn ▸ he) args v σ)

/-- **Every result of a valid call meets the export's postcondition and allowed statuses**, from
`Holds` on the valid calls. -/
theorem post_allowed_of_holds {S : Sem} {p : S.Prog} {Valid : Call → Prop} {b : Bundle}
    {ctxOf : Call → Ctx} {step : GhostStep} (h : Holds S p Valid b ctxOf step) {call : Call}
    (hv : Valid call) {obs : Observable} (hrun : S.run p call = some obs) :
    Shapes.bundlePost b ctxOf step call obs ∧ Shapes.bundleAllowed b ctxOf call obs :=
  ⟨Shapes.meets_of_bundle (fun _ h => h) h call hv obs hrun,
    Shapes.allowed_of_holds (fun _ h => h) h call hv obs hrun⟩

/-- info: 'SolidCore.Verify.AnyCaller.holdsFn_of_tree_fromT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms holdsFn_of_tree_fromT

/-- info: 'SolidCore.Verify.AnyCaller.holdsFn_genericValid_of_valueScope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms holdsFn_genericValid_of_valueScope

/-- info: 'SolidCore.Verify.AnyCaller.post_allowed_of_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms post_allowed_of_holds

end SolidCore.Verify.AnyCaller
