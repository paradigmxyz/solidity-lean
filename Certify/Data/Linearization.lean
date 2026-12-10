import Certify.Data.Stage

/-!
# `#certify c3 "<request>"`: the C3 theorem of an inherited contract, from the request

The module `<name>/Linearization.lean` (`Certified.<name>.Linearization`) that `linearization.py`
writes today for a contract with bases: `linearization_eq` states, by `decide`, that the Lean
frontend's C3 order of the contract over `<name>.Source` (`ContractDecl.dispatchOrder?`, the order
`CheckedInput.contract` flattens it by) is the linearization the `interface` document the request
names gives (solar's front end, the contract first). The theorem is the text's own shape with the
order spliced in, elaborated where it is declared; the kernel checks it, so a wrong order fails the
module. A contract without bases has no such module: the part refuses one.

`#certify linearization` (`Certify.Statement.Linearization`) builds the same theorem from solc's AST
and a configuration; this part reads the run's request and its `interface` document instead.
-/

set_option hygiene false

namespace Certify.Data

open Lean Elab Command Meta Schema

/-- The fields of an `interface` body this part reads, decoded once (its whole shape is checked
against `Schema.Form.interface` when it is read). -/
structure InterfaceView where
  contract : String
  linearization : List String
  deriving FromJson

instance : AboutContract InterfaceView := ⟨(.contract ·.contract)⟩

/-- `#certify c3 "<request>"`. -/
syntax (name := certifyLinearizationCmd) "certify_linearization_module " str : command

@[command_elab certifyLinearizationCmd]
def elabCertifyLinearization : CommandElab := fun stx => do
  let some path := stx[1].isStrLit? | throwError "certify_linearization_module: expected the request's path"
  runPart "linearization" path do
    let c ← read
    let some iface ← PartM.document? InterfaceView "interface"
      | throwError "#certify c3: the request names no interface document"
    let contract := iface.contract
    let order := iface.linearization
    unless contract == c.req.contract do
      throwError "#certify c3: the interface is {contract}'s, the request certifies {c.req.contract}"
    unless order.head? == some contract do
      throwError "#certify c3: {contract}'s linearization {order} does not start with it"
    if order.length ≤ 1 then
      throwError "#certify c3: {contract} has no bases, so the run has no Linearization module"
    let unit := mkIdent (`Certified ++ c.req.name.toName ++ `Src ++ `importedSourceUnit)
    let thm := mkIdent (`Certified ++ c.req.name.toName ++ `Linearization ++ `linearization_eq)
    let cname := Syntax.mkStrLit contract
    let names : Array Term := order.toArray.map fun s => ⟨Syntax.mkStrLit s⟩
    elabCommand (← `(/-- The Lean frontend flattens the contract (CheckedInput.contract) over its C3 order
(the linearization of the interface document the request names). -/
      theorem $thm :
        ((SolidCore.Solidity.Executable.SourceUnit.findContract? $unit $cname).bind
          (SolidCore.Solidity.Executable.ContractDecl.dispatchOrder?
            (SolidCore.Solidity.Executable.SourceUnit.contracts $unit))).map
          (List.map (fun d : SolidCore.Solidity.ContractDecl => d.name)) = some [$names,*] := by decide))
    PartM.record { name := s!"{thm.getId}", status := .checked, statement := some s!"linearization {order}" }

macro_rules | `(#certify c3 $r) => `(certify_linearization_module $r)

end Certify.Data
