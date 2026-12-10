import Lean
import Certify.Stages.Run
import SolidCore.Refinement.KernelRfl
import SolidCore.Refinement.KernelTable
import Verify.VC.KernelIdx
import Verify.ShapeCall
import SolidCore.Refinement.Solar.AssembleCallOpen

/-! # `certify_call_proof`: the call route's proof

The proof side of solar's tools/certify/call_route.py (`NAME.CallProof`): the kernel's evaluation
of `Shapes.callCheck` for the contract on the call route, with the selectors of its signatures by
table, and the claim `Shapes.OpenFunctional` by `openFunctional_of_check` from the backend stages
(`<label>_mir_to_evmir`) and the checker with contexts' `bytecode_run` (`certify_ctx`).

`certify_call_proof G spec CS stages N as L ctx C in NS (signatures := ["f()", ..])`: `CS` is the
statement input (`contract?`, `fuel`, `fns`, written by the statement's part); the signatures are
every external function's of the source unit (the `interface` document's), whose selectors are
evaluated here and re-checked by `kernel_rfl`. -/

namespace Certify.Stages

open Lean Elab Command

instance : Inhabited SolidCore.Refinement.Generic.CFn := ⟨⟨0, 0, none⟩⟩

declare_syntax_cat certify_sigs
syntax "(" &"signatures" " := " "[" str,* "]" ")" : certify_sigs

syntax (name := certifyCallProof) "certify_call_proof " ident &" spec " ident &" stages " ident " as " ident
  &" ctx " ident " in " ident certify_sigs : command

/-- The MIR fuel of the call route's check (call_route.py's `MIR_FUEL`). -/
def callMirFuel : Nat := 4096

@[command_elab certifyCallProof] def elabCallProof : CommandElab := fun stx => do
  let `(certify_call_proof $gen spec $cs stages $st as $label ctx $ctx in $ns (signatures := [$sigs,*])) := stx
    | throwUnsupportedSyntax
  let gen := gen.getId
  let cs := cs.getId
  let sigs := sigs.getElems.toList.map (·.getString)
  let sel ← evalIn (String → Nat) ``SolidCore.Solidity.Source.ABI.selectorFromSignature
  let fns ← evalIn (List SolidCore.Refinement.Generic.CFn) (cs ++ `fns)
  let ps ← programStages gen
  let some (some first) := ps[0]? | refuse { kind := "input", message := "the first lowered MIR is not in the environment" }
  let W : Term ← `(SolidCore.Solidity.Shared.Word)
  let selFn := i ``SolidCore.Solidity.Source.ABI.selectorFromSignature
  let mut cmds : Array Command := #[]
  let mut eqs : Array Term := #[]
  let mut rows : Array Term := #[]
  for (s, k) in sigs.zipIdx do
    let d := i (Name.mkSimple s!"selSig{k}")
    let e := i (Name.mkSimple s!"selSig{k}_eq")
    cmds := cmds.push (← `(command| def $d : $W := $selFn $(Syntax.mkStrLit s)))
    cmds := cmds.push (← `(command| kernel_rfl $e $d $(num (sel s))))
    eqs := eqs.push e
    rows := rows.push (← `(($(Syntax.mkStrLit s), $(num (sel s)))))
  let table := i `selectorTable
  cmds := cmds.push (← `(command| def $table : String → $W := KernelTable.tableOr $selFn [$rows,*]))
  cmds := cmds.push (← `(command| theorem $(i `selector_eq) : $selFn = $table := KernelTable.eq_tableOr ⟨$eqs,*, trivial⟩))
  let contract := i (cs ++ `contract?)
  let fuel := i (cs ++ `fuel)
  let csFns := i (cs ++ `fns)
  let stage0 := i first.defn
  let check := i `check
  cmds := cmds.push (← `(command| def $check : Bool := callCheck $contract $fuel $(num callMirFuel) $stage0 $csFns))
  cmds := cmds.push (← `(command|
    kernel_rfl $(i `check_eq) $check true using $(i `selector_eq) SolidCore.Verify.VC.mkIdx_eq))
  let fnsT ← fns.foldr (fun f acc => do
      let tgt ← match f.target with | none => `(none) | some t => `((some $(num t)))
      let acc ← acc
      `(⟨$(num f.sel), $(num f.n), $tgt⟩ :: $acc)) (`([]) : CommandElabM Term)
  cmds := cmds.push (← `(command| theorem $(i `check_eq') : callCheck $contract $fuel $(num callMirFuel)
      $stage0 ($fnsT) = true := $(i `check_eq)))
  let code : Term ← `(⟨($(i (gen ++ `bytecode)).map UInt8.ofNat).toArray⟩)
  let final := i (st.getId ++ label.getId.appendAfter "_mir_to_evmir")
  let run := i (ctx.getId ++ `bytecode_run)
  cmds := cmds.push (← `(command| theorem $(i `claim) ($(i `h) : AssembleCallPre.EcrecoverAgree) :
      ∃ c, $contract = .ok c ∧
        OpenFunctional $fuel c $code
          (CallEnvOk $csFns $code)
          CallWorldOk CallWorldOk (CValid $csFns) (fun _ _ _ => True) (fun _ _ _ => True) :=
    openFunctional_of_check $(i `check_eq') (fun o => ($final o).mono fun _ _ => trivial)
      (fun env hwf gas hg call hv hr => by
        obtain ⟨o, W, a1, a2, a3, a4, a5, a6⟩ :=
          $run (CValid $csFns) $(i `h) env hwf gas hg call hv hr
        exact ⟨o, W, a1, a2, a3, a4, a5, a6⟩)))
  inNamespace ns.getId #[i `SolidCore.Refinement, i `SolidCore.Refinement.Generic, i `SolidCore.Refinement.Shapes,
    i `SolidCore.Refinement.Solar] cmds
  checkAxioms (ns.getId ++ `claim)

end Certify.Stages
