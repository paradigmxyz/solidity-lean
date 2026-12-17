import Certify.Frontend

/-! An event's parameters are its `ParameterList` node, and each parameter's name is a string, as
solc writes them: `""` for an unnamed parameter, an empty list for an event without parameters.
solc's AST (pinned solc 0.8.35) of `fixtures/sol/events.sol`, with an event without parameters and
one with unnamed parameters, translates to its events as declared, and that of
`fixtures/sol/event_payable.sol` to its one event. Edits of the latter are refused as malformed:
its event's `parameters` replaced by `{}`, where the front end used to read an event without
parameters, and its parameter `to`'s name replaced by `5`, `[]` or `{}`, where it used to read an
unnamed parameter. A function parameter's name of another type is refused the same way, since
every `VariableDeclaration` is decoded through one record, and so is an error's `parameters`
replaced by `{}` in the former, where the front end used to read an error without parameters. -/

namespace Certify.Tests.Frontend.Events

open Certify.Frontend
open SolidCore.Solidity

def eventParamText (p : EventParam) : String :=
  p.name.getD "_" ++ (if p.indexed then " indexed" else "")

def paramText (p : Parameter) : String :=
  p.name.getD "_"

/-- The contract's events and errors. -/
def itemText : ContractItem → Option String
  | .eventDecl e => some s!"event {e.name}({", ".intercalate (e.params.map eventParamText)})"
  | .errorDecl e => some s!"error {e.name}({", ".intercalate (e.params.map paramText)})"
  | _ => none

/-- The translation of a fixture: its events and errors, or the refusal. -/
def outcome (file : String) : IO String := do
  let text ← IO.FS.readFile ("Certify/Tests/Frontend/fixtures/" ++ file)
  return match translateText text "E" "Certify.Tests.Frontend.Events.E" with
    | .ok t =>
      let items := (t.contracts.toList.flatMap (·.items)).filterMap itemText
      if items.isEmpty then "accepted with no event or error" else
      "accepted: " ++ "; ".intercalate items
    | .error r => r.toJson.compress

/--
info: events.ast.json: accepted: event Paid(to indexed, amount); event Pinged(); event Sent(_ indexed, _); error Denied(code); error Closed()
event_payable.ast.json: accepted: event Paid(to indexed, amount)
event_params_object.ast.json: {"class":"translate","message":"malformed AST: EventDefinition: parameters is not a ParameterList","stage":"frontend"}
event_param_name_number.ast.json: {"class":"translate","message":"malformed AST: VariableDeclaration: name 5 is not a string","stage":"frontend"}
event_param_name_list.ast.json: {"class":"translate","message":"malformed AST: VariableDeclaration: name [] is not a string","stage":"frontend"}
event_param_name_object.ast.json: {"class":"translate","message":"malformed AST: VariableDeclaration: name {} is not a string","stage":"frontend"}
events_fn_param_name_number.ast.json: {"class":"translate","message":"malformed AST: VariableDeclaration: name 5 is not a string","stage":"frontend"}
error_params_object.ast.json: {"class":"translate","message":"malformed AST: ErrorDefinition: parameters is not a ParameterList","stage":"frontend"}
-/
#guard_msgs in #eval show IO Unit from do
  for file in ["events.ast.json", "event_payable.ast.json", "event_params_object.ast.json",
      "event_param_name_number.ast.json", "event_param_name_list.ast.json",
      "event_param_name_object.ast.json", "events_fn_param_name_number.ast.json",
      "error_params_object.ast.json"] do
    IO.println s!"{file}: {← outcome file}"

end Certify.Tests.Frontend.Events

certify_source Certify.Tests.Frontend.EventsSrc from "fixtures/events.ast.json" contract "E"

#guard Certify.Tests.Frontend.EventsSrc.importedContractAccepted
