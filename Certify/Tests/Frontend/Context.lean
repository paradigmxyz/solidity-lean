import Certify.Frontend

/-! A semantic field that only some nodes have must be there where the translation reads it.

solc's AST (pinned solc 0.8.35) of a contract with an event whose first parameter is indexed and a
payable address state variable translates to both; without the event parameter's `indexed`, or
without the payable address type's `stateMutability`, it is refused, where the front end used to
read the parameter as not indexed and the type as a plain address. The source is
`fixtures/sol/event_payable.sol`.

An `address` type name's `stateMutability` is required where solc writes it and may be absent,
reading as non-payable, only where solc leaves it out (`Translate.TypeSite`). solc 0.8.35 leaves it
out of a mapping's key type, of an `ElementaryTypeNameExpression`'s type name (`address(0)`) and of
the element type of an array type a local declaration names (`address[] memory trail`); it writes
it on every other address type name: state variables, parameters, a local's own type, a mapping's
value type, a `new` expression's element type. `fixtures/sol/address_sites.sol` (an Ownable-like
contract) has one of each, and its AST `fixtures/address_sites.ast.json` is solc's own output, so
the first case reads the absent ones as `address`. Each `address_sites_<site>_missing` variant is
that AST with `stateMutability` removed from the one address type name at `<site>`, which solc
writes, and is refused; each `address_sites_<site>_view` variant sets it to `"view"` there, which
no site takes. -/

namespace Certify.Tests.Frontend.Context

open Certify.Frontend
open SolidCore.Solidity

def paramText (p : EventParam) : String :=
  p.name.getD "_" ++ (if p.indexed then " indexed" else "")

def tyText : Ty → String
  | .address true => "address payable"
  | .address false => "address"
  | .uint n => s!"uint{n}"
  | .mapping k v => s!"mapping({tyText k} => {tyText v})"
  | .array t none => s!"{tyText t}[]"
  | .array t (some n) => s!"{tyText t}[{n}]"
  | _ => "other"

/-- The contract's events and state variables. -/
def itemText : ContractItem → Option String
  | .eventDecl e => some s!"event {e.name}({", ".intercalate (e.params.map paramText)})"
  | .stateVar v => some s!"{v.name} : {tyText v.ty}"
  | _ => none

/-- The translation of a fixture: its events and state variables, or the refusal. -/
def outcome (file : String) : IO String := do
  let text ← IO.FS.readFile ("Certify/Tests/Frontend/fixtures/" ++ file)
  return match translateText text "E" "Certify.Tests.Frontend.Context.E" with
    | .ok t =>
      let items := (t.contracts.toList.flatMap (·.items)).filterMap itemText
      if items.isEmpty then "accepted with no event or state variable" else
      "accepted: " ++ "; ".intercalate items
    | .error r => r.toJson.compress

/--
info: accepted: event Paid(to indexed, amount); owner : address payable
{"class":"translate","message":"malformed AST: event parameter: VariableDeclaration has no indexed","stage":"frontend"}
{"class":"translate","message":"malformed AST: ElementaryTypeName: an address type has no stateMutability","stage":"frontend"}
-/
#guard_msgs in #eval show IO Unit from do
  IO.println (← outcome "event_payable.ast.json")
  IO.println (← outcome "event_payable_indexed_missing.ast.json")
  IO.println (← outcome "event_payable_mutability_missing.ast.json")

/-! ### Where an address type name may leave out `stateMutability` -/

mutual

/-- The types an expression names, in source order: `cast T` for a type name (`address(0)`),
`new T` for a `new` expression's type. -/
def exprTypes : Nat → Expr → List String
  | 0, _ => ["out of fuel"]
  | n + 1, e =>
    match e with
    | .typeName t => [s!"cast {tyText t}"]
    | .newExpr t args => s!"new {tyText t}" :: argsTypes n args
    | .call f args => exprTypes n f ++ argsTypes n args
    | .member a _ | .unary _ a | .payableConversion a => exprTypes n a
    | .index a b | .binary _ a b | .assign a _ b => exprTypes n a ++ exprTypes n b
    | _ => []

def argsTypes : Nat → List Arg → List String
  | 0, _ => ["out of fuel"]
  | _, [] => []
  | n + 1, .positional e :: rest | n + 1, .named _ e :: rest => exprTypes n e ++ argsTypes n rest

end

/-- The types a statement names: `local T` for a local's declared type, and its expressions'. -/
def stmtTypes : Nat → Stmt → List String
  | 0, _ => ["out of fuel"]
  | n + 1, s =>
    match s with
    | .block ss => ss.flatMap (stmtTypes n)
    | .varDecl bs init =>
      bs.map (fun b => s!"local {(b.ty.map tyText).getD "none"}") ++ ((init.map (exprTypes n)).getD [])
    | .expr e | .emitEvent e => exprTypes n e
    | _ => []

/-- The contract's state variables, and each function's parameter types and the types its body
names. -/
def siteText : ContractItem → Option String
  | .stateVar v => some s!"{v.name} : {tyText v.ty}"
  | .function f =>
    let body := (f.body.map (stmtTypes 64)).getD []
    some s!"{f.name.getD "constructor"}({", ".intercalate (f.params.map (tyText ·.ty))}) names [{", ".intercalate body}]"
  | _ => none

/-- The translation of an `address_sites` fixture, or the refusal. -/
def sitesOutcome (file : String) : IO String := do
  let text ← IO.FS.readFile ("Certify/Tests/Frontend/fixtures/" ++ file)
  return match translateText text "Owned" "Certify.Tests.Frontend.Context.Owned" with
    | .ok t =>
      let items := (t.contracts.toList.flatMap (·.items)).filterMap siteText
      if items.isEmpty then "accepted with no state variable or function" else
      "accepted: " ++ "; ".intercalate items
    | .error r => r.toJson.compress

-- solc's own AST: the mapping key, the cast and the local array's element have no
-- `stateMutability` and read as `address`.
/--
info: accepted: owner : address; balances : mapping(address => uint256); nominees : mapping(uint256 => address); constructor() names []; transferOwnership(address) names [cast address, local address, local address[], new address[]]
-/
#guard_msgs in #eval show IO Unit from do
  IO.println (← sitesOutcome "address_sites.ast.json")

-- Without `stateMutability` where solc writes it: refused.
/--
info: state_var: {"class":"translate","message":"malformed AST: ElementaryTypeName: an address type has no stateMutability","stage":"frontend"}
param: {"class":"translate","message":"malformed AST: ElementaryTypeName: an address type has no stateMutability","stage":"frontend"}
mapping_value: {"class":"translate","message":"malformed AST: ElementaryTypeName: an address type has no stateMutability","stage":"frontend"}
local: {"class":"translate","message":"malformed AST: ElementaryTypeName: an address type has no stateMutability","stage":"frontend"}
new_element: {"class":"translate","message":"malformed AST: ElementaryTypeName: an address type has no stateMutability","stage":"frontend"}
-/
#guard_msgs in #eval show IO Unit from do
  for site in ["state_var", "param", "mapping_value", "local", "new_element"] do
    IO.println s!"{site}: {← sitesOutcome s!"address_sites_{site}_missing.ast.json"}"

-- `"view"` at each site, those that may leave it out included: refused (by the guard's domain
-- for `ElementaryTypeName.stateMutability`, before the translation reads it).
/--
info: state_var: {"class":"unknown-scalar-value","message":"unknown Solidity AST source scalar values present: ElementaryTypeName.stateMutability","stage":"frontend"}
param: {"class":"unknown-scalar-value","message":"unknown Solidity AST source scalar values present: ElementaryTypeName.stateMutability","stage":"frontend"}
mapping_key: {"class":"unknown-scalar-value","message":"unknown Solidity AST source scalar values present: ElementaryTypeName.stateMutability","stage":"frontend"}
mapping_value: {"class":"unknown-scalar-value","message":"unknown Solidity AST source scalar values present: ElementaryTypeName.stateMutability","stage":"frontend"}
cast: {"class":"unknown-scalar-value","message":"unknown Solidity AST source scalar values present: ElementaryTypeName.stateMutability","stage":"frontend"}
local: {"class":"unknown-scalar-value","message":"unknown Solidity AST source scalar values present: ElementaryTypeName.stateMutability","stage":"frontend"}
local_array_element: {"class":"unknown-scalar-value","message":"unknown Solidity AST source scalar values present: ElementaryTypeName.stateMutability","stage":"frontend"}
new_element: {"class":"unknown-scalar-value","message":"unknown Solidity AST source scalar values present: ElementaryTypeName.stateMutability","stage":"frontend"}
-/
#guard_msgs in #eval show IO Unit from do
  for site in ["state_var", "param", "mapping_key", "mapping_value", "cast", "local",
      "local_array_element", "new_element"] do
    IO.println s!"{site}: {← sitesOutcome s!"address_sites_{site}_view.ast.json"}"

end Certify.Tests.Frontend.Context

certify_source Certify.Tests.Frontend.ContextSrc from "fixtures/event_payable.ast.json" contract "E"

#guard Certify.Tests.Frontend.ContextSrc.importedContractAccepted

certify_source Certify.Tests.Frontend.ContextSitesSrc from "fixtures/address_sites.ast.json" contract "Owned"

#guard Certify.Tests.Frontend.ContextSitesSrc.importedContractAccepted
