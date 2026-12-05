import Certify.Shape.Part
import Verify.AnyCaller.Theorem
import Certify.Data.CallerRoute

/-! # `#certify any_caller "<request>"`: translation from every caller

What tools/certify/shape_gen.py wrote as `NAME.AnyCaller` (`published_any`), built by applying
`Certify.SpecToBytecode.anyCaller`: in namespace `<module>.AnyCaller` the same declarations with the
same statements, `norm_eq`, `guard_eq`, `gas_le` (the bound of the checker with contexts, from the
`CtxGas` module's certificate), `contract_ok` and `published_any`, on the Lowering module's check for
every caller (`check_sym_stage0`, `checkValueSym_stage0`), the backend chain under every oracle (the
stage proofs' run lemmas) and the `CtxGas` module's `check_ok` (`certify_ctxgas`). The run's caller
route (`Certify.Data.CallerRoute`, generic.py's `decide_route`) must be every caller, at the gas bound
this part proves (`gas_le`). Module plan: `NAME.AnyCaller` is `import Certify.Shape`, the Lowering
module, `NAME.Proofs.Stages`, the export's `Manifest` and `NAME.CtxGas`; then
`#certify any_caller "<request>"`. -/

namespace Certify.Shape

open Lean Elab Command Meta Term Certify.Schema
open Certify.Stages (i num natList)

/-- `#certify any_caller`. -/
def anyCallerPart : PartM Unit := do
  let route ← Certify.Data.CallerRoute.routeOfPart
  unless route.isAny do refusePart "input" s!"the run is not stated for every caller: {route.note}"
  let r ← readRun
  let st ← readStages r
  let env ← getEnv
  let X := r.gen
  let L := r.low
  let C := X ++ `CtxGas
  let ns := r.root ++ `AnyCaller
  let aux := ns ++ `_aux
  for n in [L ++ `shape_eq, L ++ `check_sym_stage0, L ++ `checkValueSym_stage0, L ++ `storageLit] do
    unless env.contains n do refusePart "input" s!"{n} is not in the environment (the Lowering module's check for every caller)"
  for n in [C ++ `check_ok, C ++ `guarded_eq, C ++ `cx, C ++ `F, C ++ `code] do
    unless env.contains n do refusePart "input" s!"{n} is not in the environment (import the CtxGas module)"
  let .chain .. := st.backend | refusePart "stages" "every caller is composed on a chain of run equations, not cut-point stages"
  unless st.first.getString! == "stage0" do refusePart "stages" "the backend does not start at stage0"
  let N := st.fuel
  let K : Nat ← evalTermAs Nat natTy (← `(SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $(i (C ++ `cx ++ `base)) $(num N)))
  if K ≥ 2 ^ 64 then refusePart "gas" s!"the checker with contexts' gas bound {K} is not below 2^64"
  -- The statement states the decision's bound unless the request names the certificate itself.
  let ctxDoc := (← PartM.asmCerts).any (·.2.route == "contexts")
  if !ctxDoc && route.gas? != some K then
    refusePart "gas" s!"the caller route's gas bound {route.gas?} is not the checker with contexts' {K} at the stages' fuel {N}"
  let reads : Nat ← evalTermAs Nat natTy (← `(if $(i (C ++ `cx ++ `base ++ `reads)) then 1 else 0))
  let skipped : Nat ← evalTermAs Nat natTy (← `(($(i (C ++ `F))).length))
  if reads != 0 || skipped != 0 then
    refusePart "outside" "the checker with contexts leaves the export's environment reads or blocks unchecked"
  declareChain r.proofs st.backend aux
  let last := i st.last
  let Kt := num K
  let Nt := num N
  let Lc := i (L ++ `contract?)
  let Lf := i (L ++ `fuel)
  let validT ← `(SolidCore.Refinement.Shapes.genericValid ($(i (L ++ `fns))) ($(i (L ++ `storageLit))))
  let c := i `c
  let opens := #[i `SolarTV, i `SolidCore.Refinement, i `SolidCore.Refinement.Solar, i `SolidCore.Refinement.Generic]
  inNs ns opens do
    declare (ns ++ `norm_eq) "certificate" (← `(command|
      theorem $(i `norm_eq) : AssembleCtx.norm $last = $last := rfl))
    declare (ns ++ `guard_eq) "certificate" (← `(command|
      theorem $(i `guard_eq) : AssembleCtxGas.guard $(i (C ++ `F)) (AssembleCtx.norm $last) = $last :=
        $(i (C ++ `guarded_eq)).trans rfl))
    declare (ns ++ `gas_le) "gas" (← `(command|
      theorem $(i `gas_le) : AssembleLoop.gasBoundL $(i (C ++ `cx ++ `base)) $Nt ≤ $Kt := by decide +kernel))
    declare (ns ++ `contract_ok) "source" (← `(command|
      theorem $(i `contract_ok) : ∃ c, $Lc = .ok c :=
        (Certify.SpecToBytecode.source_of_shape $(i (L ++ `shape_eq))).imp fun _ h => h.1))
    declare (ns ++ `published_any) "any_caller" (← `(command|
      theorem $(i `published_any) : ∀ ctx : SolidCore.Verify.Generic.Context, (ctx).Ok →
          ∃ c, $Lc = .ok $c ∧ ∀ call, $validT call →
            ∀ gas, (fun _ => $Kt) call ≤ gas →
              SolidCore.Verify.Generic.runAt ctx gas $(i (C ++ `code)) call =
                (solidCoreFrom (ctx).caller $Lf).run $c call :=
        Certify.SpecToBytecode.anyCaller $(i (L ++ `shape_eq)) $(i (aux ++ `chain)) $(i (L ++ `check_sym_stage0))
          $(i (L ++ `checkValueSym_stage0)) $(i (aux ++ `runs)) rfl $(i (ns ++ `norm_eq)) $(i (ns ++ `guard_eq))
          $(i (C ++ `check_ok)) rfl $(i (ns ++ `gas_le))))
  for n in [`norm_eq, `guard_eq, `gas_le, `contract_ok, `published_any] do recordDecl (ns ++ n)
  PartM.probe "gas_bound" (toJson K)

syntax "certify_any_caller_part " str : command
elab_rules : command
  | `(certify_any_caller_part $r) => runPart "any_caller" r.getString anyCallerPart
macro_rules | `(#certify any_caller $r) => `(certify_any_caller_part $r)

end Certify.Shape
