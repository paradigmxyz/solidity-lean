import Certify.Tests.Schema25

/-! # Schema 2.6

Solar's 2.6 schema is vendored at `fixtures/schema/2.6.schema.json` and pinned by its digest. 2.6
adds `lean.budgets` to the `certify_request`: each module's own Lean budget (`Budget`: `heartbeats`
and `max_rec_depth`, both required), by its full module name, always written, `{}` when no module
has its own. Every other kind is unchanged from 2.5. Checked here:

* the forms are the schema's: `LeanOptions`' and `Budget`'s properties, each required, are the forms'
  fields, and `CertifyRequest`'s properties are the 2.6 request form's;
* a 2.6 request reads, and one without `budgets`, or with a budget that lacks a field or has another,
  is refused; a 2.4 or 2.5 request reads, stated as 2.6 states it (`budgets` `{}`), and one that names
  `budgets` is refused;
* every other kind reads at 2.6 as at 2.5 (each 2.5 `asm_cert` fixture, its version 2.6, reads as the
  same certificate), and 2.8 is refused (2.7 reads every kind in its 2.6 shape: `Schema27`);
* the budgets are typed, and refused as solar refuses them; Lean writes a request at 2.6. -/

namespace Certify.Tests.Schema26

open Lean Certify Certify.Schema Certify.Stages

/-- info: "2338723aa68be62234507e0155e2bb54ef90d94511b152e8c7b39e4d80573667" -/
#guard_msgs in #eval show IO String from do
  return Sha256.hexDigest (← IO.FS.readBinFile "Certify/Tests/fixtures/schema/2.6.schema.json")

/-! ## The forms are the schema's -/

/-- A definition of the schema, as far as these checks read it. -/
structure SchemaDef where
  properties : Json
  required : List String
  deriving FromJson

/-- The schema's definitions this test reads, decoded once. -/
structure Defs where
  LeanOptions : SchemaDef
  Budget : SchemaDef
  CertifyRequest : SchemaDef
  deriving FromJson

/-- The schema's `$defs`. -/
structure SchemaDoc where
  «$defs» : Defs
  deriving FromJson

/-- info: LeanOptions [budgets, heartbeats, max_rec_depth], Budget [heartbeats, max_rec_depth] -/
#guard_msgs in #eval show IO Unit from do
  let s : SchemaDoc ← IO.ofExcept (Json.parse (← IO.FS.readFile "Certify/Tests/fixtures/schema/2.6.schema.json") >>= fromJson?)
  let d := s.«$defs»
  let keysOf := Certify.Tests.Schema25.keysOf
  let formKeys := Certify.Tests.Schema25.formKeys
  for (what, def_, form) in [("LeanOptions", d.LeanOptions, Form.leanOptions), ("Budget", d.Budget, Form.budget),
      ("CertifyRequest", d.CertifyRequest, Form.certifyRequest26)] do
    let props := keysOf def_.properties
    if props.isEmpty then throw (IO.userError s!"{what}: no properties")
    unless def_.required.mergeSort (· ≤ ·) == props do throw (IO.userError s!"{what} requires {def_.required}, has {props}")
    unless formKeys form == props do throw (IO.userError s!"{what}: the form has {formKeys form}, the schema {props}")
  -- 2.5's lean form is 2.6's without budgets.
  unless formKeys Form.leanOptions25 == (formKeys Form.leanOptions).filter (· != "budgets") do
    throw (IO.userError "leanOptions25")
  IO.println s!"LeanOptions {keysOf d.LeanOptions.properties}, Budget {keysOf d.Budget.properties}"

/-! ## Reading requests -/

/-- The fixture request (a 2.4 document) at `version`, its `lean` written as `lean` (the JSON text
of the object's fields), edited in its text: the version string and the `lean` object. -/
def requestText (version lean : String) : IO String := do
  let t ← IO.FS.readFile "Certify/Tests/fixtures/certify_request.json"
  let old := "\"lean\": {\n      \"heartbeats\": 2000000,\n      \"max_rec_depth\": null\n    }"
  unless (t.splitOn old).length == 2 do throw (IO.userError "the fixture's lean is not as expected")
  unless (t.splitOn "\"version\": \"2.4\"").length == 2 do throw (IO.userError "the fixture is not a 2.4 document")
  let t := t.replace old s!"\"lean\": \{{lean}}"
  return t.replace "\"version\": \"2.4\"" s!"\"version\": \"{version}\""

/-- The `lean` fields of a request with one module's budget. -/
def withBudget : String :=
  "\"budgets\": {\"entry_example.Proofs.Runs.Evm1\": {\"heartbeats\": 8000000, \"max_rec_depth\": 100000}}, " ++
  "\"heartbeats\": 2000000, \"max_rec_depth\": null"

/-- The `lean` fields of a 2.5 request. -/
def without : String := "\"heartbeats\": 2000000, \"max_rec_depth\": null"

/-- How a request text reads: `ok` and its name, or the refusal. -/
def readAs (text : String) : String :=
  match parseDocument text >>= decodeRequest "request.json" with
  | .ok r => s!"ok {r.name}"
  | .error e => e

/--
info: 2.6 with budgets: ok entry_example
2.6 with no module's budget: ok entry_example
2.6 without budgets: version 2.6: certify_request.lean: missing field "budgets"
2.6 budget without depth: version 2.6: certify_request.lean.budgets.entry_example.Proofs.Runs.Evm1: missing field "max_rec_depth"
2.6 budget with more: version 2.6: certify_request.lean.budgets.entry_example.Proofs.Runs.Evm1: unknown field "per_theorem"
2.6 budgets not an object: version 2.6: certify_request.lean.budgets: expected an object, got []
2.5: ok entry_example
2.4: ok entry_example
2.5 with budgets: version 2.5: certify_request.lean: unknown field "budgets"
2.4 with budgets: version 2.4: certify_request.lean: unknown field "budgets"
2.8: solar-certify document version 2.8 is not readable at version 2.4 or 2.5 or 2.6 or 2.7
-/
#guard_msgs in #eval show IO Unit from do
  let cases : List (String × String × String) := [
    ("2.6 with budgets", "2.6", withBudget),
    ("2.6 with no module's budget", "2.6", "\"budgets\": {}, " ++ without),
    ("2.6 without budgets", "2.6", without),
    ("2.6 budget without depth", "2.6",
      "\"budgets\": {\"entry_example.Proofs.Runs.Evm1\": {\"heartbeats\": 1}}, " ++ without),
    ("2.6 budget with more", "2.6",
      "\"budgets\": {\"entry_example.Proofs.Runs.Evm1\": {\"heartbeats\": 1, \"max_rec_depth\": 1, \"per_theorem\": 1}}, " ++ without),
    ("2.6 budgets not an object", "2.6", "\"budgets\": [], " ++ without),
    ("2.5", "2.5", without), ("2.4", "2.4", without),
    ("2.5 with budgets", "2.5", withBudget), ("2.4 with budgets", "2.4", withBudget),
    ("2.8", "2.8", withBudget)]
  for (what, v, lean) in cases do
    IO.println s!"{what}: {readAs (← requestText v lean)}"

/-! ## Every other kind reads at 2.6 as at 2.5 -/

/-- info: ["asm_cert", "asm_cert_bounded_memory", "asm_cert_known_contexts", "asm_cert_recursive", "asm_cert_run_contexts"] -/
#guard_msgs in #eval show IO (List String) from do
  let mut same := []
  for f in ["asm_cert", "asm_cert_bounded_memory", "asm_cert_known_contexts", "asm_cert_recursive",
      "asm_cert_run_contexts"] do
    let t ← IO.FS.readFile s!"Certify/Tests/fixtures/v2.5/{f}.json"
    unless (t.splitOn "\"version\": \"2.5\"").length == 2 do throw (IO.userError s!"{f} is not a 2.5 document")
    let at26 := Certify.Tests.Schema25.verdict (t.replace "\"version\": \"2.5\"" "\"version\": \"2.6\"")
    unless at26.startsWith "ok " do throw (IO.userError s!"{f} at 2.6: {at26}")
    if at26 == Certify.Tests.Schema25.verdict t then same := same ++ [f]
  return same

/-- info: Except.error "solar-certify document version 2.8 is not readable at version 2.4 or 2.5 or 2.6 or 2.7" -/
#guard_msgs in #eval openEnvelope "pins" (Json.mkObj [("schema", "solar-certify"), ("version", "2.8"),
  ("kind", "pins"), ("body", Json.null)]) |>.map (·.compress)

/-! ## The budgets, typed

A request's `lean.budgets` is decoded into `LeanOptions.budgets`, a map from the full module name to
its `Budget` (`heartbeats`, `maxRecDepth`); a 2.4 or 2.5 request has none. A budget is refused, as
solar's `LeanOptions::validate` refuses it, when it is 0 (no limit to Lean) or above its cap, or names
no module. Lean writes a request at 2.6, with its budgets, and reads it back as it wrote it. -/

/-- A request text's budgets, or the refusal. -/
def budgetsOf (text : String) : String :=
  match parseDocument text >>= decodeRequest "request.json" with
  | .ok r => s!"{r.lean.budgets.toList.map fun (m, b) => (m, b.heartbeats, b.maxRecDepth)}"
  | .error e => e

/-- The `lean` fields of a 2.6 request whose one budget is `module`'s, `hb` and `depth`. -/
def oneBudget (module : String) (hb depth : Nat) : String :=
  s!"\"budgets\": \{\"{module}\": \{\"heartbeats\": {hb}, \"max_rec_depth\": {depth}}}, " ++ without

/--
info: 2.6: [(entry_example.Proofs.Runs.Evm1, (8000000, 100000))]
2.6 with none: []
2.5: []
heartbeats 0: Certify.Schema.CertifyRequestJ.lean: lean.budgets r.Evm1: heartbeats is 0, which Lean reads as no limit
heartbeats over: Certify.Schema.CertifyRequestJ.lean: lean.budgets r.Evm1: heartbeats 50000001 is above the cap 50000000
depth 0: Certify.Schema.CertifyRequestJ.lean: lean.budgets r.Evm1: max_rec_depth is 0, which Lean reads as no limit
depth over: Certify.Schema.CertifyRequestJ.lean: lean.budgets r.Evm1: max_rec_depth 100001 is above the cap 100000
at the caps: [(r.Evm1, (50000000, 100000))]
empty module: Certify.Schema.CertifyRequestJ.lean: lean.budgets names "", not a module name
empty component: Certify.Schema.CertifyRequestJ.lean: lean.budgets names "r..Evm1", not a module name
-/
#guard_msgs in #eval show IO Unit from do
  let cases : List (String × String × String) := [
    ("2.6", "2.6", withBudget), ("2.6 with none", "2.6", "\"budgets\": {}, " ++ without), ("2.5", "2.5", without),
    ("heartbeats 0", "2.6", oneBudget "r.Evm1" 0 1), ("heartbeats over", "2.6", oneBudget "r.Evm1" 50000001 1),
    ("depth 0", "2.6", oneBudget "r.Evm1" 1 0), ("depth over", "2.6", oneBudget "r.Evm1" 1 100001),
    ("at the caps", "2.6", oneBudget "r.Evm1" 50000000 100000),
    ("empty module", "2.6", oneBudget "" 1 1), ("empty component", "2.6", oneBudget "r..Evm1" 1 1)]
  for (what, v, lean) in cases do
    IO.println s!"{what}: {budgetsOf (← requestText v lean)}"

/-- info: written at 2.6, read back with its budgets: true; a request without budgets is written with {}: true -/
#guard_msgs in #eval show IO Unit from do
  let some r := (parseDocument (← requestText "2.6" withBudget) >>= decodeRequest "request.json").toOption
    | throw (IO.userError "the 2.6 request does not read")
  let dir : System.FilePath := ".lake/build/certify-tests/schema26"
  IO.FS.createDirAll dir
  writeDocument (dir / "request.json") "certify_request" (toJson r)
  let text ← IO.FS.readFile (dir / "request.json")
  let (back, _) ← readRequest (dir / "request.json")
  let none_ : CertifyRequest := { r with lean := { heartbeats := 200000, maxRecDepth := none, budgets := {} } }
  writeDocument (dir / "none.json") "certify_request" (toJson none_)
  let (noneBack, _) ← readRequest (dir / "none.json")
  let noneText ← IO.FS.readFile (dir / "none.json")
  let wrote := (text.splitOn "\"version\": \"2.6\"").length == 2 &&
    back.lean.budgets.toList == r.lean.budgets.toList && !back.lean.budgets.isEmpty
  let empty := noneBack.lean.budgets.isEmpty && (noneText.splitOn "\"budgets\": {}").length == 2
  IO.println s!"written at 2.6, read back with its budgets: {wrote}; a request without budgets is written with \{}: {empty}"

end Certify.Tests.Schema26
