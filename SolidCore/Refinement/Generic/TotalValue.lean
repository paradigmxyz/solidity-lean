import SolidCore.Refinement.Generic.Total
import SolidCore.Refinement.Generic.Value

/-!
# Totality of the generic source stage for calls with and without value

This is the value-aware counterpart of `Generic.definedAt`. Keep this proof independent of
the contracts that use it: the generic checker should not build their generated programs.
-/

namespace SolidCore.Refinement.Generic
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered SolidCore.Solidity SolidCore.Solidity.Source
open SolidCore.Refinement SolidCore.Refinement.Abi

/-- SolidCore finishes every call of the generic stage's scope at every value: at value 0 by
`definedAt`, and at any other value because the check on values (`checkValue`) says the
function is not payable, so SolidCore rejects the call (`source_run_value`). -/
theorem definedAtValue {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State}
    {s : List (Nat × Nat)} (hd : SolidCore.Refinement.Wide.DeployedAt fuel c d s) {m : Module}
    {fns : List Fn} {env : EnvFlags} (hchk : check fuel mirFuel c.core m fns env = true)
    (hval : checkValue mirFuel c.core m fns env = true) :
    Defined (solidCore fuel) c (fun call => ∃ σ v, Covers s σ ∧ fullScopeValue fns σ v call) := by
  rintro _ ⟨σ, v, hcov, hv, f, hf, args, hlen, hargs, rfl⟩
  by_cases hv0 : v = 0
  · subst hv0
    exact definedAt hd hchk _ ⟨σ, hcov, f, hf, args, hlen, hargs, rfl⟩
  have hcf := List.all_eq_true.mp hchk f hf
  have hcv := List.all_eq_true.mp hval f hf
  unfold checkFn at hcf
  unfold checkValueFn at hcv
  cases hfind : c.core.findFunctionBySelector? f.sel with
  | none => simp [hfind] at hcf
  | some fn =>
  cases ht1 : eraseFn (envOf c.core) fuel fn with
  | none => simp [hfind, ht1] at hcf
  | some t1 =>
  cases ht2 : symTreeValue m f.sel f.params.length mirFuel env with
  | none => simp [hfind, ht2] at hcv
  | some T =>
  simp only [hfind, ht1, Bool.and_eq_true, decide_eq_true_eq] at hcf
  obtain ⟨hsel, hpl, -⟩ := hcf
  simp only [hfind, ht2, Bool.and_eq_true, Bool.not_eq_true'] at hcv
  obtain ⟨hpay, -⟩ := hcv
  obtain ⟨ws, hw⟩ := eraseFn_widths ht1
  have hsrc := source_run_value hd hsel hfind hw hpay args (by rw [hlen, hpl]) hargs hv0 hv σ
  change (Source.run fuel c _).isSome = true
  rw [hsrc]
  rfl

/-- At every value, from any storage, for a constructor that leaves no storage. -/
theorem definedValue {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State}
    (hd : SolidCore.Refinement.Wide.DeployedAt fuel c d []) {m : Module} {fns : List Fn}
    {env : EnvFlags} (hchk : check fuel mirFuel c.core m fns env = true)
    (hval : checkValue mirFuel c.core m fns env = true) :
    Defined (solidCore fuel) c (fun call => ∃ σ v, fullScopeValue fns σ v call) :=
  fun call ⟨σ, v, h⟩ =>
    definedAtValue hd hchk hval call ⟨σ, v, fun _ hkv => absurd hkv List.not_mem_nil, h⟩

end SolidCore.Refinement.Generic
