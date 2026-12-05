import Certify.Frontend

/-! A semantic field of solc's AST must be there and of its type. solc's AST (pinned solc 0.8.35)
of a contract with one state variable translates to one state variable; with
`stateVariable: 1` in its declaration, or without `stateVariable`, it is refused, where the
front end used to read it as not a state variable and drop it. The source is
`fixtures/sol/state_var.sol`. -/

namespace Certify.Tests.Frontend.Fields

open Certify.Frontend

/-- The contract's state variables. -/
def stateVars (t : Translation) : Nat :=
  (t.contracts.toList.flatMap (·.items)).countP fun
    | .stateVar _ => true
    | _ => false

/-- The translation of a fixture: its state variables, or the refusal. -/
def outcome (file : String) : IO String := do
  let text ← IO.FS.readFile ("Certify/Tests/Frontend/fixtures/" ++ file)
  return match translateText text "C" "Certify.Tests.Frontend.Fields.C" with
    | .ok t => s!"accepted, {stateVars t} state variable(s)"
    | .error r => r.toJson.compress

/--
info: accepted, 1 state variable(s)
{"class":"unknown-scalar-value","message":"unknown Solidity AST source scalar values present: VariableDeclaration.stateVariable","stage":"frontend"}
{"class":"translate","message":"malformed AST: VariableDeclaration: Certify.Frontend.VariableDeclarationJ.stateVariable: Bool expected","stage":"frontend"}
-/
#guard_msgs in #eval show IO Unit from do
  IO.println (← outcome "state_var.ast.json")
  IO.println (← outcome "state_var_flag_one.ast.json")
  IO.println (← outcome "state_var_flag_missing.ast.json")

end Certify.Tests.Frontend.Fields
