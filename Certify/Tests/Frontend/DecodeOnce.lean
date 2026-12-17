import Certify.Frontend

/-! Each object of solc's AST is decoded once, through the record of its node type, and its head
(node type, name, id, solc's types, referenced declaration) is that record's: every node type's
record extends `HeadJ`. A head field of the wrong type is therefore refused by the node type's
own record, where the front end used to decode each object twice, first as a bare `HeadJ` and then
as its node type's record, and refused it as the bare head's. The fixture is
`fixtures/state_var.ast.json` with `x`'s `typeDescriptions.typeString` set to `5`. -/

namespace Certify.Tests.Frontend.DecodeOnce

open Certify.Frontend

/-- The translation of a fixture: accepted, or the refusal. -/
def outcome (file : String) : IO String := do
  let text ← IO.FS.readFile ("Certify/Tests/Frontend/fixtures/" ++ file)
  return match translateText text "C" "Certify.Tests.Frontend.DecodeOnce.C" with
    | .ok t => s!"accepted, {t.contracts.size} contract(s)"
    | .error r => r.toJson.compress

/--
info: accepted, 1 contract(s)
{"class":"translate","message":"malformed AST: VariableDeclaration: Certify.Frontend.VariableDeclarationJ.typeDescriptions: Certify.Frontend.TypeDesc.typeString: String expected","stage":"frontend"}
-/
#guard_msgs in #eval show IO Unit from do
  IO.println (← outcome "state_var.ast.json")
  IO.println (← outcome "state_var_head_mistyped.ast.json")

/-- A node's head is a projection of its record: no second decode gives it. -/
example (r : VariableDeclarationJ) : HeadJ := r.toHeadJ
example (r : ExternalReferenceJ) : HeadJ := r.toHeadJ
example (r : UsingEntryJ) : HeadJ := r.toHeadJ

end Certify.Tests.Frontend.DecodeOnce
