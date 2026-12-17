import Certify.Shape.Common
import Certify.SpecToBytecode
import Certify.Stages.CallProof
import Verify.ShapeCall
import Certify.Data.Documents

/-! # `#certify call_route "<request>"`: the call route's claim

What tools/certify/call_route.py wrote as `NAME.CallProof` (its `claim`), built by applying
`Certify.SpecToBytecode.openFunctional`: in namespace `<module>.CallProof` the same declarations with the
same statements:

* `selSig<k>`/`selSig<k>_eq`, `selectorTable`, `selector_eq`: the selector of every external function's
  signature (the `interface` document's, in its order), evaluated here and re-checked by
  `kernel_rfl`;
* `check`, `check_eq` and `check_eq'`: the kernel's evaluation of `Shapes.callCheck` on the statement
  input (`<module>.CallSpec`'s `contract?`, `fuel`, `fns`) and the first lowered MIR;
* `claim`: `Shapes.OpenFunctional` under `EcrecoverAgree`, from `check_eq'`, the backend as the chain
  of the stage proofs' run lemmas under every oracle (declared in `<module>.CallProof._aux`) and
  the checker with contexts' `bytecode_run` (the export's `Ctx` module).

Module plan (`lake exe certify modules`): `NAME.CallProof` is `import Certify.Shape.CallRoute`,
`NAME.CallSpec`, the export's `Manifest`, `NAME.Proofs.Stages` and `NAME.Ctx`; then `#certify call_route "<request>"`.
The request's tier is `open_functional`. -/

namespace Certify.Shape

open Lean Elab Command Meta Term Certify.Schema
open Certify.Stages (i num)

/-- The signatures of the `interface` document's external functions, in its order. -/
def interfaceSignatures : PartM (Array String) := do
  let some iface ← PartM.document? Certify.Data.Doc.Interface "interface"
    | refusePart "input" "the request names no interface"
  return iface.functions.map (·.signature)

/-- `#certify call_route`. -/
def callRoutePart : PartM Unit := do
  let req := (← read).req
  unless req.tier == .openFunctional do
    refusePart "input" "the call route states the open functional tier (open_functional)"
  let r ← readRun
  let st ← readStages r
  let env ← getEnv
  let X := r.gen
  let CS := r.root ++ `CallSpec
  let Cx := X ++ `Ctx
  let ns := r.root ++ `CallProof
  let aux := ns ++ `_aux
  for n in [CS ++ `contract?, CS ++ `fuel, CS ++ `fns] do
    unless env.contains n do refusePart "input" s!"{n} is not in the environment (import the statement input, NAME.CallSpec)"
  unless env.contains (Cx ++ `bytecode_run) do
    refusePart "input" s!"{Cx}.bytecode_run is not in the environment (import the checker with contexts, NAME.Ctx)"
  let .chain .. := st.backend | refusePart "stages" "the call route is composed on a chain of run equations, not cut-point stages"
  let sigs ← interfaceSignatures
  if sigs.isEmpty then refusePart "input" "interface: no external function"
  let sel ← Certify.Stages.evalIn (String → Nat) ``SolidCore.Solidity.Source.ABI.selectorFromSignature
  let fns ← Certify.Stages.evalIn (List SolidCore.Refinement.Generic.CFn) (CS ++ `fns)
  if fns.isEmpty then refusePart "input" s!"{CS}.fns is empty: the call route covers no function"
  declareChain r.proofs st.backend aux
  let W : Term ← `(SolidCore.Solidity.Shared.Word)
  let selFn := i ``SolidCore.Solidity.Source.ABI.selectorFromSignature
  let contract := i (CS ++ `contract?)
  let fuel := i (CS ++ `fuel)
  let csFns := i (CS ++ `fns)
  let stage0 := i st.first
  let mirFuel := num Certify.Stages.callMirFuel
  let fnsT ← fns.foldr (fun f acc => do
      let tgt ← match f.target with | none => `(none) | some t => `((some $(num t)))
      let acc ← acc
      `(⟨$(num f.sel), $(num f.n), $tgt⟩ :: $acc)) (`([]) : CommandElabM Term)
  let code : Term ← `(⟨($(i (X ++ `bytecode)).map UInt8.ofNat).toArray⟩)
  let opens := #[i `SolidCore.Refinement, i `SolidCore.Refinement.Generic, i `SolidCore.Refinement.Shapes,
    i `SolidCore.Refinement.Solar]
  let mut names : Array Name := #[]
  let mut eqs : Array Term := #[]
  let mut rows : Array Term := #[]
  for (s, k) in sigs.toList.zipIdx do
    names := names ++ #[Name.mkSimple s!"selSig{k}", Name.mkSimple s!"selSig{k}_eq"]
    eqs := eqs.push (i (ns ++ Name.mkSimple s!"selSig{k}_eq"))
    rows := rows.push (← `(($(Syntax.mkStrLit s), $(num (sel s)))))
  inNs ns opens do
    for (s, k) in sigs.toList.zipIdx do
      let d := i (Name.mkSimple s!"selSig{k}")
      declare (ns ++ Name.mkSimple s!"selSig{k}") "selector" (← `(command| def $d : $W := $selFn $(Syntax.mkStrLit s)))
      declare (ns ++ Name.mkSimple s!"selSig{k}_eq") "selector" (← `(command|
        kernel_rfl $(i (Name.mkSimple s!"selSig{k}_eq")) $d $(num (sel s))))
    declare (ns ++ `selectorTable) "selector" (← `(command|
      def $(i `selectorTable) : String → $W := KernelTable.tableOr $selFn [$rows,*]))
    declare (ns ++ `selector_eq) "selector" (← `(command|
      theorem $(i `selector_eq) : $selFn = $(i (ns ++ `selectorTable)) := KernelTable.eq_tableOr ⟨$eqs,*, trivial⟩))
    declare (ns ++ `check) "check" (← `(command|
      def $(i `check) : Bool := callCheck $contract $fuel $mirFuel $stage0 $csFns))
    declare (ns ++ `check_eq) "check" (← `(command|
      kernel_rfl $(i `check_eq) $(i (ns ++ `check)) true using $(i (ns ++ `selector_eq)) SolidCore.Verify.VC.mkIdx_eq))
    declare (ns ++ `check_eq') "check" (← `(command|
      theorem $(i `check_eq') : callCheck $contract $fuel $mirFuel $stage0 ($fnsT) = true := $(i (ns ++ `check_eq))))
    let h := i `h
    declare (ns ++ `claim) "claim" (← `(command|
      theorem $(i `claim) ($h : AssembleCallPre.EcrecoverAgree) :
          ∃ c, $contract = .ok c ∧
            OpenFunctional $fuel c $code (CallEnvOk $csFns $code)
              CallWorldOk CallWorldOk (CValid $csFns) (fun _ _ _ => True) (fun _ _ _ => True) :=
        Certify.SpecToBytecode.openFunctional $(i (aux ++ `chain)) $(i (ns ++ `check_eq')) $(i (aux ++ `runs)) rfl
          (fun env hwf gas hg call hv hr => by
            obtain ⟨o, W, a1, a2, a3, a4, a5, a6⟩ :=
              $(i (Cx ++ `bytecode_run)) (CValid $csFns) $h env hwf gas hg call hv hr
            exact ⟨o, W, a1, a2, a3, a4, a5, a6⟩)))
  names := names ++ #[`selectorTable, `selector_eq, `check, `check_eq, `check_eq', `claim]
  for n in names do recordDecl (ns ++ n)

syntax "certify_call_route_part " str : command
elab_rules : command
  | `(certify_call_route_part $r) => runPart "call_route" r.getString callRoutePart
macro_rules | `(#certify call_route $r) => `(certify_call_route_part $r)

end Certify.Shape
