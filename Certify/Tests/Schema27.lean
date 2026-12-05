import Certify.Tests.Schema26

/-! # Schema 2.7

The 2.7 schema is vendored at `fixtures/schema/2.7.schema.json` and pinned by its digest. 2.7 adds the
kind `creation_code` (`CreationCode`: `contract`, `init_hex`, `init_sha256`, `args_hex`, each required),
which a request of 2.7 may name; every other kind is unchanged from 2.6. Checked here:

* the forms are the schema's: `CreationCode`'s properties, each required, are `Form.creationCode`'s
  fields, `CertifyRequest`'s the request form's, the `Kind` enum and the envelopes' kinds are
  `Form.kinds` in order, the 2.6 kinds and `creation_code`, and every envelope is version 2.7;
* a 2.7 request reads, naming a `creation_code` or not; a 2.6 request naming one is refused, as 2.6
  has no such kind;
* every other kind reads at 2.7 as at 2.6 (each 2.5 `asm_cert` fixture, its version 2.7, reads as the
  same certificate). -/

namespace Certify.Tests.Schema27

open Lean Certify Certify.Schema

/-- info: "161137e1d47b2bb92a1e9421140f7d4536878496ba6c816faea14cfbd5d84b6f" -/
#guard_msgs in #eval show IO String from do
  return Sha256.hexDigest (← IO.FS.readBinFile "Certify/Tests/fixtures/schema/2.7.schema.json")

/-! ## The forms are the schema's -/

/-- A constant of the schema (`{"const": ...}`). -/
structure Const where
  «const» : String
  deriving FromJson

/-- One kind of the schema's `Kind` enum. -/
structure KindConst where
  «const» : String
  deriving FromJson

/-- The schema's `Kind`. -/
structure KindDef where
  oneOf : Array KindConst
  deriving FromJson

/-- The schema's definitions this test reads, decoded once. -/
structure Defs where
  CreationCode : Certify.Tests.Schema26.SchemaDef
  CertifyRequest : Certify.Tests.Schema26.SchemaDef
  Kind : KindDef
  deriving FromJson

/-- An envelope's properties, as far as this test reads them. -/
structure EnvelopeProps where
  kind : Const
  version : Const
  deriving FromJson

/-- One envelope of the schema's `oneOf`. -/
structure EnvelopeDef where
  properties : EnvelopeProps
  deriving FromJson

/-- The schema, as far as this test reads it. -/
structure SchemaDoc where
  «$defs» : Defs
  oneOf : Array EnvelopeDef
  deriving FromJson

/-- info: CreationCode [args_hex, contract, init_hex, init_sha256], 26 kinds, the last creation_code -/
#guard_msgs in #eval show IO Unit from do
  let s : SchemaDoc ← IO.ofExcept (Json.parse (← IO.FS.readFile "Certify/Tests/fixtures/schema/2.7.schema.json") >>= fromJson?)
  let d := s.«$defs»
  let keysOf := Certify.Tests.Schema25.keysOf
  let formKeys := Certify.Tests.Schema25.formKeys
  for (what, def_, form) in [("CreationCode", d.CreationCode, Form.creationCode),
      ("CertifyRequest", d.CertifyRequest, Form.certifyRequest)] do
    let props := keysOf def_.properties
    if props.isEmpty then throw (IO.userError s!"{what}: no properties")
    unless def_.required.mergeSort (· ≤ ·) == props do throw (IO.userError s!"{what} requires {def_.required}, has {props}")
    unless formKeys form == props do throw (IO.userError s!"{what}: the form has {formKeys form}, the schema {props}")
  let enum := (d.Kind.oneOf.map (·.«const»)).toList
  unless enum == Form.kinds do throw (IO.userError s!"Kind is {enum}, the forms' kinds {Form.kinds}")
  unless enum == Form.kinds26 ++ ["creation_code"] do throw (IO.userError "2.7's kinds are not 2.6's and creation_code")
  let envs := (s.oneOf.map (·.properties.kind.«const»)).toList
  unless envs == Form.kinds do throw (IO.userError s!"the envelopes' kinds are {envs}")
  unless s.oneOf.all (·.properties.version.«const» == "2.7") do throw (IO.userError "an envelope is not version 2.7")
  IO.println s!"CreationCode {keysOf d.CreationCode.properties}, {enum.length} kinds, the last {enum.getLast!}"

/-! ## Requests naming a creation_code -/

/-- The fixture request at `version`, with 2.6's `lean`, naming a `creation_code` document or not. -/
def requestText (version : String) (creation : Bool) : IO String := do
  let t ← Certify.Tests.Schema26.requestText version ("\"budgets\": {}, " ++ Certify.Tests.Schema26.without)
  let old := "\"documents\": ["
  unless (t.splitOn old).length == 2 do throw (IO.userError "the fixture's documents are not as expected")
  if !creation then return t
  return t.replace old (old ++ "{\"kind\": \"creation_code\", \"path\": \"creation_code.json\", \"sha256\": \"" ++
    String.ofList (List.replicate 64 'a') ++ "\"}, ")

/--
info: 2.7: ok entry_example
2.7 naming a creation_code: ok entry_example
2.6: ok entry_example
2.6 naming a creation_code: version 2.6: certify_request.documents[0].kind: unknown "creation_code"
2.5 naming a creation_code: version 2.5: certify_request.documents[0].kind: unknown "creation_code"
-/
#guard_msgs in #eval show IO Unit from do
  for (what, v, c) in [("2.7", "2.7", false), ("2.7 naming a creation_code", "2.7", true), ("2.6", "2.6", false),
      ("2.6 naming a creation_code", "2.6", true), ("2.5 naming a creation_code", "2.5", true)] do
    let t ← if v == "2.5" then do
        let t ← requestText "2.6" c
        pure ((t.replace "\"budgets\": {}, " "").replace "\"version\": \"2.6\"" "\"version\": \"2.5\"")
      else requestText v c
    IO.println s!"{what}: {Certify.Tests.Schema26.readAs t}"

/-! ## Every other kind reads at 2.7 as at 2.6 -/

/-- info: ["asm_cert", "asm_cert_bounded_memory", "asm_cert_known_contexts", "asm_cert_recursive", "asm_cert_run_contexts"] -/
#guard_msgs in #eval show IO (List String) from do
  let mut same := []
  for f in ["asm_cert", "asm_cert_bounded_memory", "asm_cert_known_contexts", "asm_cert_recursive",
      "asm_cert_run_contexts"] do
    let t ← IO.FS.readFile s!"Certify/Tests/fixtures/v2.5/{f}.json"
    unless (t.splitOn "\"version\": \"2.5\"").length == 2 do throw (IO.userError s!"{f} is not a 2.5 document")
    let at27 := Certify.Tests.Schema25.verdict (t.replace "\"version\": \"2.5\"" "\"version\": \"2.7\"")
    unless at27.startsWith "ok " do throw (IO.userError s!"{f} at 2.7: {at27}")
    if at27 == Certify.Tests.Schema25.verdict t then same := same ++ [f]
  return same

/-- info: Except.ok "null" -/
#guard_msgs in #eval openEnvelope "pins" (Json.mkObj [("schema", "solar-certify"), ("version", "2.7"),
  ("kind", "pins"), ("body", Json.null)]) |>.map (·.compress)

end Certify.Tests.Schema27
