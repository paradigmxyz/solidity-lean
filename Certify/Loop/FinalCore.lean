import Certify.Loop.ResourcesCore
import SolidCore.Solidity.Checked
import SolidCore.Refinement.KernelRfl
import SolidCore.Refinement.KernelTable

/-!
# `certify_loop_core`: the loop route's core module

The command form of solar's `loop_final.py` `LoopCore` module: the front end's AST of the source
(the definitions of the statement's source module, `<src>.importedContractDecl<i>` ..
`importedContractAccepted`, copied as the same terms into the core namespace, with the checkout-relative
`importedSourceName`), the statement fuel, SolidCore's checked contract, and the selector table with
each entry checked by the kernel (`kernel_rfl`, `KernelTable.eq_tableOr`).
-/

namespace Certify.Loop.FinalCore

open Lean Elab Command
open Certify.Loop

set_option hygiene false

def num (n : Nat) : Term := Syntax.mkNumLit (toString n)

/-- `certify_loop_core`'s input. -/
structure CoreInput where
  ns : String
  /-- The statement's source module namespace, e.g. `Certified.x.Src`. -/
  source : String
  contract : String
  /-- The checkout-relative source path (`importedSourceName`). -/
  relSrc : String
  /-- The selector table: signature and selector. -/
  entries : List (String × Nat)
  deriving FromJson, Repr, Inhabited

/-- The AST definitions the core module copies, in order. -/
def astDecls (n : Nat) : List String :=
  (List.range n).map (s!"importedContractDecl{·}") ++
    ["importedContract", "importedContracts", "importedSourceUnit", "importedContractAccepted"]

def runCore (j : Json) : CommandElabM Unit := do
  let r : CoreInput ← decode "core" j
  let src := nameOf r.source
  let dst := nameOf r.ns
  let env ← getEnv
  let mut k := 0
  while env.contains (src ++ Name.mkSimple s!"importedContractDecl{k}") do k := k + 1
  if k == 0 then refuseRecord "core" s!"{r.source} has no importedContractDecl0"
  let rename (e : Expr) : Expr := e.replace fun
    | .const n us => if n.getPrefix == src then some (.const (dst ++ Name.mkSimple n.getString!) us) else none
    | _ => none
  -- importedSourceName: the checkout-relative path
  let addC (d : Declaration) : CommandElabM Unit := liftCoreM do
    addDecl d
    compileDecl d
  addC (.defnDecl {
    name := dst ++ `importedSourceName, levelParams := [], type := mkConst `String,
    value := mkStrLit r.relSrc, hints := .abbrev, safety := .safe })
  for d in astDecls k do
    let some ci := env.find? (src ++ Name.mkSimple d) | refuseRecord "core" s!"{r.source}.{d} is missing"
    let .defnInfo v := ci | refuseRecord "core" s!"{r.source}.{d} is not a definition"
    addC (.defnDecl { v with name := dst ++ Name.mkSimple d, value := rename v.value, type := rename v.type })
  let ns := identOf r.ns
  let unit := identOf (r.ns ++ ".importedSourceUnit")
  let cname := Syntax.mkStrLit r.contract
  let cmds : Array (String × Syntax) ← liftMacroM do
    let mut out : Array (String × Syntax) := #[]
    out := out.push ("fuel", ← `(command| def fuel : Nat := 2 ^ 256 + 8))
    out := out.push ("contract?", ← `(command| def contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract :=
      TypeCheck.CheckedInput.contract $unit $cname))
    let mut i := 0
    let mut eqs : Array Term := #[]
    let mut rows : Array Term := #[]
    for (sig, sel) in r.entries do
      let s := mkIdent (Name.mkSimple s!"selSig{i}")
      let se := mkIdent (Name.mkSimple s!"selSig{i}_eq")
      out := out.push (s!"selSig{i}", ← `(command| def $s : SolidCore.Solidity.Shared.Word :=
        SolidCore.Solidity.Source.ABI.selectorFromSignature $(Syntax.mkStrLit sig)))
      out := out.push (s!"selSig{i}_eq", ← `(command| kernel_rfl $se $s $(num sel)))
      eqs := eqs.push ⟨se.raw⟩
      rows := rows.push (← `(($(Syntax.mkStrLit sig), $(num sel))))
      i := i + 1
    eqs := eqs.push (← `(trivial))
    out := out.push ("selectorTable", ← `(command| def selectorTable : String → SolidCore.Solidity.Shared.Word :=
      KernelTable.tableOr SolidCore.Solidity.Source.ABI.selectorFromSignature [$rows,*]))
    out := out.push ("selector_eq", ← `(command| theorem selector_eq : SolidCore.Solidity.Source.ABI.selectorFromSignature = selectorTable :=
      KernelTable.eq_tableOr ⟨$eqs,*⟩))
    pure out
  elabCommand (← `(command| namespace $ns))
  elabCommand (← `(command| open SolidCore.Refinement SolidCore.Solidity SolidCore.Solidity.Source))
  for (d, stx) in cmds do
    elabDecl "core" d stx
  elabCommand (← `(command| end $ns))

syntax (name := loopCore) "certify_loop_core " (str <|> ident) : command

@[command_elab loopCore]
def elabLoopCore : CommandElab := fun stx => do runCore (← jsonOfSource stx[1])

end Certify.Loop.FinalCore
