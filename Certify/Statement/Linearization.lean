import Lean
import Certify.Statement.Basic
import Certify.Command

/-!
# The C3 theorem of an inherited contract (linearization.py)

`certify_linearization "<config>"` states, in `Certified.NAME.Linearization`, that the Lean
frontend's C3 order of CONTRACT over `NAME.Source` (`ContractDecl.dispatchOrder?`, the order
`CheckedInput.contract` flattens it by) is solc's `linearizedBaseContracts`, kernel-checked by
`decide`. The order is read from solc's AST of the run's source (the config's `ast`, the AST object
or the path of solc's standard-json output or AST) and computed here as solc does; a contract with
bases whose order this computation does not reproduce is refused, as the driver always refused it.
A contract without bases gets no theorem (`certify_linearization` then declares nothing and says so).
-/

set_option hygiene false

namespace Certify.Statement.Linearization

open Lean Elab Command

structure LinConfig where
  name : String
  contract : String
  /-- solc's AST of the source unit, or the path of a file holding it (or solc's standard-json
  output, whose first source's `ast` is taken). -/
  ast : Json
  deriving FromJson, ToJson

structure CDef where
  id : Nat
  name : String
  bases : Array (Option Nat)
  linearized : Option (Array Nat)

/-- What C3 reads of a base of solc's `ContractDefinition`: the declaration it refers to. -/
structure BaseNameNode where
  referencedDeclaration : Option Nat := none
  deriving FromJson

/-- A base of solc's `ContractDefinition`. -/
structure BaseNode where
  baseName : Option BaseNameNode := none
  deriving FromJson

/-- What C3 reads of an AST node: its type and, of a `ContractDefinition`, its id, name, bases and
the order solc reports, each absent when the node has none. -/
structure AstNode where
  nodeType : Option String := none
  id : Option Nat := none
  name : Option String := none
  baseContracts : Option (Array BaseNode) := none
  linearizedBaseContracts : Option (Array Nat) := none
  deriving FromJson

/-- Every ContractDefinition node of the AST (each object decoded once as an `AstNode`, its
children walked). -/
partial def contracts (j : Json) (acc : Array CDef := #[]) : Array CDef := Id.run do
  let mut acc := acc
  match j with
  | .obj kvs =>
    if let .ok (n : AstNode) := fromJson? j then
      if n.nodeType == some "ContractDefinition" then
        if let some id := n.id then
          let bases := (n.baseContracts.getD #[]).map fun b => b.baseName.bind (·.referencedDeclaration)
          acc := acc.push { id, name := n.name.getD "", bases, linearized := n.linearizedBaseContracts }
    for (_, v) in kvs.toArray do acc := contracts v acc
    return acc
  | .arr a => return a.foldl (fun acc v => contracts v acc) acc
  | _ => return acc

/-- C3's merge (NameAndTypeResolver), or none when the sequences have none. -/
partial def merge (seqs : List (List Nat)) : Option (List Nat) :=
  let seqs := seqs.filter (!·.isEmpty)
  if seqs.isEmpty then some [] else
  match seqs.find? (fun q => !(seqs.any fun r => r.tail.contains q.head!)) with
  | none => none
  | some q =>
    let h := q.head!
    (merge ((seqs.map fun r => r.filter (· != h)).filter (!·.isEmpty))).map (h :: ·)

/-- CDEF's C3 order as solc computes it, or why there is none. -/
partial def lin (byId : Array CDef) (cid : Nat) (stack : List Nat) : Except String (List Nat) := do
  if stack.contains cid then throw "the inheritance graph has a cycle"
  let some c := byId.find? (·.id == cid) | throw "a base outside the source unit"
  let mut bases := #[]
  for b in c.bases do
    match b with
    | some r => if byId.any (·.id == r) then bases := bases.push r else throw s!"{c.name}: a base outside the source unit"
    | none => throw s!"{c.name}: a base outside the source unit"
  let rev := bases.reverse.toList
  let ls ← rev.mapM fun b => lin byId b (cid :: stack)
  match merge (ls ++ [rev]) with
  | some m => return cid :: m
  | none => throw s!"{c.name}: no C3 linearization of its bases"

/-- CONTRACT's order (most derived first) by name, or none for a contract without bases. -/
def order (ast : Json) (contract : String) : Except String (Option (List String)) := do
  let cs := contracts ast
  let names := cs.map (·.name)
  let some c := cs.find? (·.name == contract) | throw s!"linearization: no contract {contract} in the source"
  if c.bases.isEmpty then return none
  unless names.toList.eraseDups.length == names.size do
    throw "linearization: two contracts share a name, and the Lean frontend finds bases by name"
  let o ← (lin cs c.id []).mapError ("linearization: " ++ ·)
  let shown (ids : List Nat) := ", ".intercalate (ids.map fun i => ((cs.find? (·.id == i)).map (·.name)).getD (toString i))
  unless c.linearized == some o.toArray do
    throw s!"linearization: the C3 order {shown o} is not the order solc reports ({shown ((c.linearized.getD #[]).toList)}): refused rather than flattened by either"
  return some (o.map fun i => ((cs.find? (·.id == i)).map (·.name)).getD "")

/-- solc's standard-json output, as far as the AST is read from it: its sources by path. -/
structure StandardOutput where
  sources : Option Json := none
  deriving FromJson

/-- A source of solc's standard-json output: its AST. -/
structure SourceOutput where
  ast : Option Json := none
  deriving FromJson

def readAst (j : Json) : CommandElabM Json := do
  let j ← match j with
    | .str p => match Json.parse (← IO.FS.readFile p) with
      | .ok v => pure v
      | .error e => refuse s!"linearization: {p} does not read as JSON: {e}"
    | v => pure v
  -- solc's standard-json output: its first source's AST (a source without one gives `null`)
  match (fromJson? j : Except String StandardOutput) with
  | .ok { sources := some (.obj kvs) } => match kvs.toArray[0]? with
    | some (_, s) => return ((fromJson? s : Except String SourceOutput).toOption.bind (·.ast)).getD .null
    | none => return j
  | _ => return j

syntax (name := certifyLinearization) "certify_linearization " str : command
macro_rules | `(#certify linearization $r) => `(certify_linearization $r)

@[command_elab certifyLinearization] def elabLinearization : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let cfg : LinConfig ← match Json.parse s >>= fromJson? (α := LinConfig) with
    | .ok c => pure c
    | .error e => refuse s!"linearization: the config does not read: {e}"
  unless isLeanName cfg.name do refuse "linearization: the run's name is not a Lean name"
  let ast ← readAst cfg.ast
  match order ast cfg.contract with
  | .error e => refuse e
  | .ok none => logInfo m!"linearization: none: {cfg.contract} has no bases"
  | .ok (some names) =>
    let unit := mkIdent (nameOf s!"Certified.{cfg.name}.Src.importedSourceUnit")
    let ns := mkIdent (nameOf s!"Certified.{cfg.name}.Linearization")
    let lits : Array Term := names.toArray.map (⟨Syntax.mkStrLit ·⟩)
    let c := Syntax.mkStrLit cfg.contract
    elabCommand (← `(open SolidCore.Solidity))
    elabCommand (← `(namespace $ns))
    elabCommand (← `($(mkDoc s!" The Lean frontend flattens {cfg.contract} (CheckedInput.contract) over solc's C3 order of it\n(linearizedBaseContracts in the AST the driver's envelope checked). "):docComment
      theorem linearization_eq :
        ((Executable.SourceUnit.findContract? $unit $c).bind
          (Executable.ContractDecl.dispatchOrder? (Executable.SourceUnit.contracts $unit))).map
          (List.map (fun d : ContractDecl => d.name)) = some [$lits,*] := by decide))
    elabCommand (← `(end $ns))

end Certify.Statement.Linearization
