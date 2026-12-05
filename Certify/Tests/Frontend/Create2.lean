import Certify.Frontend

/-! The one inline assembly shape the front end covers (`target := create2(...)`) is classified
field by field before the translation reads it: solc's AST (pinned solc 0.8.35) of it is
translated, and the same AST with a field nobody classified in its Yul block (`unreviewed`, a
scalar or an unknown node) or in one of its external references is refused, where the guard
used to leave the whole block out unexamined. A field nobody classified is refused by its
presence alone: `unreviewed` holding `[]` or `{}` (no leaf for the guard to see) is refused
too, where the guard used to accept it. The source is `fixtures/sol/create2.sol`. -/

namespace Certify.Tests.Frontend.Create2

open Certify.Frontend

/-- The translation of a fixture: its `create2` statements, or the refusal. -/
def outcome (file : String) : IO String := do
  let text ← IO.FS.readFile ("Certify/Tests/Frontend/fixtures/" ++ file)
  return match translateText text "Deployer" "Certify.Tests.Frontend.Create2.Deployer" with
    | .ok t => s!"accepted, {t.contracts.size} contract(s)"
    | .error r => r.toJson.compress

/--
info: accepted, 1 contract(s)
{"class":"unclassified-scalar-field","message":"unclassified Solidity AST scalar fields present: YulBlock.unreviewed","stage":"frontend"}
{"class":"unimplemented-node","message":"unimplemented Solidity AST nodes present: ReviewUnknownNode","stage":"frontend"}
{"class":"unclassified-scalar-field","message":"unclassified Solidity AST scalar fields present: InlineAssembly.externalReferences.unreviewed","stage":"frontend"}
{"class":"unclassified-field","message":"unclassified Solidity AST fields present: YulBlock.unreviewed","stage":"frontend"}
{"class":"unclassified-field","message":"unclassified Solidity AST fields present: YulBlock.unreviewed","stage":"frontend"}
-/
#guard_msgs in #eval show IO Unit from do
  IO.println (← outcome "create2.ast.json")
  IO.println (← outcome "create2_yul_scalar.ast.json")
  IO.println (← outcome "create2_yul_node.ast.json")
  IO.println (← outcome "create2_ref_field.ast.json")
  IO.println (← outcome "create2_yul_empty_list.ast.json")
  IO.println (← outcome "create2_yul_empty_object.ast.json")

end Certify.Tests.Frontend.Create2

certify_source Certify.Tests.Frontend.Create2Src from "fixtures/create2.ast.json" contract "Deployer"

#guard Certify.Tests.Frontend.Create2Src.importedContractAccepted
