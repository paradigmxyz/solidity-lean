import Certify.Schema.Document
import Certify.Schema.AsmCert
import Certify.Data.Stage
import Certify.Frontend.Closure
import Certify.SpecConnect.SpecExport

/-! Tests of the interchange's Lean side: SHA-256 against FIPS 180-4's vectors, version and
envelope checks, and strict field reading. -/

open Certify Certify.Schema Lean

/-- info: "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" -/
#guard_msgs in #eval Sha256.hexDigest "".toUTF8

/-- info: "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" -/
#guard_msgs in #eval Sha256.hexDigest "abc".toUTF8

/-- info: "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" -/
#guard_msgs in #eval Sha256.hexDigest "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8

/-- info: "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0" -/
#guard_msgs in #eval Sha256.hexDigest (ByteArray.mk (Array.replicate 1000000 (97 : UInt8)))

/-- info: Except.ok (1, 0) -/
#guard_msgs in #eval parseVersion "1.0"

/-- info: Except.error "version \"1.01\" is not MAJOR.MINOR" -/
#guard_msgs in #eval parseVersion "1.01"

#guard readable "pins" (2, 4) && readable "pins" (2, 5) && readable "pins" (2, 6) && readable "pins" (2, 7) &&
  !readable "pins" (2, 0) && !readable "pins" (2, 1) && !readable "pins" (2, 3) && !readable "pins" (1, 12) &&
  !readable "pins" (2, 8) && !readable "pins" (3, 4)
-- An asm_cert reads at 2.0 to 2.7: its 2.0 to 2.4 shape is 2.4's, its 2.6 and 2.7 shape 2.5's.
#guard [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7)].all (readable "asm_cert") &&
  !readable "asm_cert" (1, 13) && !readable "asm_cert" (2, 8) && !readable "asm_cert" (3, 0)
-- A certify_request reads at 2.4 to 2.7.
#guard readable "certify_request" (2, 4) && readable "certify_request" (2, 5) &&
  readable "certify_request" (2, 6) && readable "certify_request" (2, 7) && !readable "certify_request" (2, 3) &&
  !readable "certify_request" (2, 8)
-- A creation_code reads only at 2.7, the version that adds it.
#guard readable "creation_code" (2, 7) && !readable "creation_code" (2, 6) && !readable "creation_code" (2, 4) &&
  !readable "creation_code" (2, 8)

/-- info: Except.error "expected a stage document, got pins" -/
#guard_msgs in #eval (openEnvelope "stage" (envelope "pins" (Json.mkObj [])) |>.map (·.compress))

/-- info: Except.error "envelope: unknown field \"extra\"" -/
#guard_msgs in #eval openEnvelope "pins" (Json.mkObj [("schema", "solar-certify"), ("version", "1.1"),
  ("kind", "pins"), ("body", Json.null), ("extra", 1)]) |>.map (·.compress)

/-- info: Except.error "solar-certify document version 1.13 is not readable at version 2.4 or 2.5 or 2.6 or 2.7" -/
#guard_msgs in #eval openEnvelope "pins" (Json.mkObj [("schema", "solar-certify"), ("version", "1.13"),
  ("kind", "pins"), ("body", Json.null)]) |>.map (·.compress)

/-- info: Except.error "integer \"007\" is not canonical" -/
#guard_msgs in #eval (fromJson? (Json.str "007") : Except String BigInt) |>.map (·.val)

/-- info: (entry_example, 6, 1, true, stage mismatch) -/
#guard_msgs in #eval show IO Unit from do
  let (r, _) ← readRequest "Certify/Tests/fixtures/certify_request.json"
  IO.println s!"({r.name}, {r.documents.size}, {r.routes.size}, {r.anyCaller}, {(r.negative.map (·.expectedClass)).getD ""})"

/-- info: Except.error "refused: duplicate key \"kind\"" -/
#guard_msgs in #eval noDuplicateKeys "{\"kind\": \"a\", \"body\": {\"x\": [1, {\"y\": 2}]}, \"kind\": \"b\"}"

/-- info: Except.error "refused: duplicate key \"a\"" -/
#guard_msgs in #eval noDuplicateKeys "{\"b\": [{\"a\": 1, \"\\u0061\": 2}]}"

#guard (noDuplicateKeys "{\"a\": {\"a\": [\"a\", {\"a\": null}]}, \"b\": \"}\\\"{\"}").isOk

-- Two spellings of a key are one key exactly when `Json.parse` reads them as one: a supplementary
-- character against its surrogate pair (either case of hex), two different supplementary characters,
-- and lone surrogates, which it reads as U+FFFD (never as NUL).
#guard [("\"😀\"", "\"\\ud83d\\ude00\""), ("\"\\uD83D\\uDE00\"", "\"😀\""),
    ("\"\\ud83d\\ude00\"", "\"\\ud83d\\ude01\""), ("\"\\ud800\"", "\"\\udfff\""),
    ("\"\\ud83d\"", "\"\\ufffd\""), ("\"\\ud83dx\"", "\"\\ufffdx\""), ("\"\\u0000\"", "\"\\ud800\""),
    ("\"a\"", "\"\\u0061\"")].all fun (a, b) =>
  let t := "{" ++ a ++ ": 1, " ++ b ++ ": 2}"
  let merged := match Json.parse t with
    | .ok (.obj kvs) => kvs.toArray.size == 1
    | _ => false
  (Json.parse t).isOk && (noDuplicateKeys t).isOk == !merged

/-- info: Except.error "refused: duplicate key \"😀\"" -/
#guard_msgs in #eval noDuplicateKeys "{\"😀\": 1, \"\\ud83d\\ude00\": 2}"

-- Every field of a request is required: the fixture without `negative` (or with a field twice) is
-- refused, not read with a default.
#eval show IO Unit from do
  let text ← IO.FS.readFile "Certify/Tests/fixtures/certify_request.json"
  let j ← IO.ofExcept (Json.parse text)
  let body := match j.getObjValD "body" with
    | .obj kvs => Json.mkObj (kvs.toArray.toList.filter (·.1 != "negative"))
    | b => b
  IO.FS.createDirAll ".lake"
  let cases := [("no negative", (j.setObjVal! "body" body).compress, "missing field \"negative\""),
    ("tier twice", text.replace "\"tier\": " "\"tier\": \"compiled\", \"tier\": ", "duplicate key \"tier\""),
    -- Each integer has the width request.rs gives it.
    ("heartbeats past u64", text.replace "\"heartbeats\": 2000000" "\"heartbeats\": 18446744073709551616",
      "18446744073709551616 does not fit in u64"),
    ("a constructor width past u16", text.replace "\"constructor_widths\": []" "\"constructor_widths\": [65536]",
      "65536 does not fit in u16"),
    ("a route selector past u32", text.replace "\"selector\": 2404511224\n" "\"selector\": 4294967296\n",
      "4294967296 does not fit in u32")]
  for (what, doc, needle) in cases do
    IO.FS.writeFile ".lake/certify-request-refused.json" doc
    let r ← (readRequest ".lake/certify-request-refused.json" >>= fun _ => pure "read").toBaseIO
    let msg := match r with
      | .ok s => s
      | .error e => toString e
    unless (msg.splitOn needle).length > 1 do
      throw (IO.userError s!"{what}: expected a refusal with {needle.quote}, got {msg}")

/-! ## Schema 2.4: every kind Lean reads, against solar's 2.4 fixtures

Each fixture is `crates/certify-schema/tests/fixtures` of solar's schema 2.4 release, copied
verbatim (the request, report, receipt and spec export keep this library's names, with 2.4's
fields). Each opens at 2.4 and its body passes its kind's form; the same body with any one field
removed, or with an unknown field added, is refused. -/

/-- The fixtures of the kinds Lean reads, each with its kind. -/
def fixtures24 : List (String × String) := [
  ("certify_request", "certify_request"), ("spec_export", "spec_export"),
  ("spec_export_closure", "spec_export"), ("interface", "interface"), ("source_facts", "source_facts"),
  ("loop_heads", "loop_heads"), ("solc_ast", "solc_ast"), ("solc_ast_closure", "solc_ast"),
  ("stage_manifest", "stage_manifest"), ("schedule", "schedule"), ("backend_output", "backend_output"),
  ("asm_cert", "asm_cert"), ("asm_cert_recursive", "asm_cert"), ("loop_fuel", "loop_fuel"),
  ("loop_candidate", "loop_candidate"), ("loop_leaves", "loop_leaves")]

/-- The body of a fixture, opened as a document of its kind. -/
def fixtureBody (file kind : String) : IO Json := do
  let text ← IO.FS.readFile s!"Certify/Tests/fixtures/{file}.json"
  let j ← IO.ofExcept (parseDocument text)
  -- An asm_cert is opened only by its version's reader: the body here is as its version, 2.4, writes
  -- it (`openEnvelopeAt`), which that reader reads once.
  if kind == "asm_cert" then
    discard <| IO.ofExcept ((openAsmCert j).mapError (s!"{file}: " ++ ·))
    return (← IO.ofExcept ((openEnvelopeAt kind j).mapError (s!"{file}: " ++ ·))).2
  IO.ofExcept ((openEnvelope kind j).mapError (s!"{file}: " ++ ·))

/-- The fields of an object, in order. -/
def fieldsOf : Json → List (String × Json)
  | .obj kvs => kvs.toArray.toList
  | _ => []

/-- The sorted field names of an object. -/
def keysOf (j : Json) : List String := ((fieldsOf j).map (·.1)).mergeSort (· ≤ ·)

#eval show IO Unit from do
  for (file, kind) in fixtures24 do
    let body ← fixtureBody file kind
    -- A 2.4 asm_cert's form is its version's (`Form.asmCert24`, without 2.5's `mem`).
    let some f := (if kind == "asm_cert" then some Form.asmCert24 else Form.ofKind? kind)
      | throw (IO.userError s!"{kind}: no form")
    IO.ofExcept ((checkForm kind f body).mapError (s!"{file}: " ++ ·))
    let fs := fieldsOf body
    if fs.isEmpty then throw (IO.userError s!"{file}: the body is not an object with fields")
    for (k, _) in fs do
      let less := Json.mkObj (fs.filter (·.1 != k))
      if (checkForm kind f less).isOk then throw (IO.userError s!"{file}: the body without {k} is read")
    if (checkForm kind f (Json.mkObj (fs ++ [("unknown_2_4", Json.null)]))).isOk then
      throw (IO.userError s!"{file}: an unknown field is read")

-- 2.4's new fields: a solc_ast and a spec_export carry their closure (the fixtures `*_closure`
-- hold one, the others `null`), each read by its reader, and a tree word may be `mod`.
#eval show IO Unit from do
  for (file, has) in [("solc_ast", false), ("solc_ast_closure", true)] do
    let d : Frontend.Closure.SolcAstDoc ←
      IO.ofExcept ((fromJson? (← fixtureBody file "solc_ast")).mapError (s!"{file}: " ++ ·))
    unless d.closure.isSome == has do throw (IO.userError s!"{file}: closure {d.closure.isSome}")
  for (file, has) in [("spec_export", false), ("spec_export_closure", true)] do
    let e ←
      IO.ofExcept ((SpecConnect.decodeSpecExport (← fixtureBody file "spec_export")).mapError (s!"{file}: " ++ ·))
    unless e.closure.isSome == has do throw (IO.userError s!"{file}: closure {e.closure.isSome}")
  let some wexpr := Form.invariantDefs.lookup "WExpr" | throw (IO.userError "no WExpr form")
  let mod := Json.mkObj [("bin", Json.mkObj [("a", "caller"), ("b", "caller"), ("op", "mod")])]
  IO.ofExcept (wexpr.check Form.defs "WExpr" mod)

-- A document at 2.3 is refused, whatever its body.
/-- info: Except.error "solar-certify document version 2.3 is not readable at version 2.4 or 2.5 or 2.6 or 2.7" -/
#guard_msgs in #eval openEnvelope "certify_request" (Json.mkObj [("schema", "solar-certify"),
  ("version", "2.3"), ("kind", "certify_request"), ("body", Json.null)]) |>.map (·.compress)

/-! ## A stage manifest's bytecode is lowercase hex bytes

`bytecode.hex` is the schema's `Hex`: lowercase hex, two digits a byte, without `0x`. The fixture's
manifest, read by its reader, with its bytecode's hex replaced: non-hex digits, an odd number of
digits, uppercase and a `0x` prefix are refused; bytes are read, and so is no bytes. -/

/-- info: ["zz: stage_manifest.bytecode.hex: \"zz\" is not lowercase hex bytes",
  "0: stage_manifest.bytecode.hex: \"0\" is not lowercase hex bytes",
  "AA: stage_manifest.bytecode.hex: \"AA\" is not lowercase hex bytes",
  "0x00: stage_manifest.bytecode.hex: \"0x00\" is not lowercase hex bytes", "00ff: read", ": read"] -/
#guard_msgs in #eval show IO (List String) from do
  let m : Data.StageManifest ← IO.ofExcept (fromJson? (← fixtureBody "stage_manifest" "stage_manifest"))
  let read (hex : String) : String :=
    match (fromJson? (toJson { m with bytecode := { m.bytecode with hex } }) : Except String Data.StageManifest) with
    | .ok r => if r.bytecode.hex == hex then "read" else s!"read as {r.bytecode.hex}"
    | .error e => e
  return ["zz", "0", "AA", "0x00", "00ff", ""].map fun h => s!"{h}: {read h}"

/-! ## The documents Lean writes have exactly 2.4's fields

The report and the receipt this library writes have the fields of solar's 2.4 fixtures (the
receipt's `statement_sha256` is the statement digest the driver binds); a theorem result carries
`companion_of`, the report `capabilities`, the receipt `companion`, each always written. Each is
read as the schema writes it: decoded `strictly` into a structure with every field of the schema's
type (an unknown or a missing field is refused), the fixtures and what this library writes alike. -/

/-- `lean::TheoremResult` as the schema writes it. -/
structure TheoremResultW where
  name : String
  status : String
  axioms : Array String
  statement : Option String
  why : Option String
  error : Option Json
  «class» : Option String
  companion_of : Option String
  deriving FromJson, ToJson

/-- `lean::LeanReport` as the schema writes it. -/
structure LeanReportW where
  «module» : String
  tool : String
  theorems : Array TheoremResultW
  probes : Json
  capabilities : Array String
  deriving FromJson, ToJson

/-- `lean::ReplayReceipt` as the schema writes it. -/
structure ReplayReceiptW where
  closure : Nat
  replayed_count : Nat
  trusted_count : Nat
  trusted : Json
  unaccounted : Array String
  unit : String
  «theorem» : String
  statement : String
  closure_sha256 : String
  kinds : Json
  theorem_proofs : Nat
  axioms : Array String
  axioms_allowed : Array String
  sorry_present : Bool
  constants : Array (Array String)
  shards : Json
  checker : Json
  toolchain : String
  companion : Option String
  statement_sha256 : String
  deriving FromJson, ToJson

/-- A receipt this library writes, with `statementSha256` and `companion`. -/
def receiptOf (statementSha256 : String) (companion : Option String := none) : ReplayReceipt :=
  { closure := 1, replayedCount := 1, theoremName := "t", statement := "S",
    closureSha256 := "", kinds := [], theoremProofs := 1, axioms := #[], sorryPresent := false,
    constants := #[], shards := #[], checker := default, toolchain := "", statementSha256, companion }

#eval show IO Unit from do
  let fixRep : LeanReportW ← IO.ofExcept (strictly "lean_report fixture" (← fixtureBody "lean_report" "lean_report"))
  unless fixRep.theorems.size > 0 do throw (IO.userError "the lean_report fixture has no theorem")
  let rep : LeanReport :=
    { module := "M", tool := "check_final",
      theorems := #[{ name := "Certified.n.Final.final", status := .checked }] }
  let repW : LeanReportW ← IO.ofExcept (strictly "lean_report" (toJson rep))
  unless repW.theorems.map (·.name) == #["Certified.n.Final.final"] do
    throw (IO.userError s!"lean_report theorems {repW.theorems.map (·.name)}")
  let _ : ReplayReceiptW ← IO.ofExcept (strictly "replay_receipt fixture" (← fixtureBody "replay_receipt" "replay_receipt"))
  let _ : ReplayReceiptW ← IO.ofExcept (strictly "replay_receipt" (toJson (receiptOf "")))

-- The companion is written either way: its name, or null.
/-- info: Except.ok (none, some "Certified.n.Final.satisfiable", #[], none) -/
#guard_msgs in #eval show Except String _ from do
  let r0 : ReplayReceiptW ← strictly "replay_receipt" (toJson (receiptOf ""))
  let r1 : ReplayReceiptW ← strictly "replay_receipt" (toJson (receiptOf "" (some "Certified.n.Final.satisfiable")))
  let rep : LeanReportW ← strictly "lean_report" (toJson ({ module := "M", tool := "t" } : LeanReport))
  let thm : TheoremResultW ← strictly "theorem" (toJson ({ name := "t", status := .checked } : TheoremResult))
  return (r0.companion, r1.companion, rep.capabilities, thm.companion_of)

-- A field the writer leaves out, or one the schema does not have, is refused by that reading.
/-- info: ["without companion: refused", "with an extra field: refused"] -/
#guard_msgs in #eval
  let j := toJson (receiptOf "d")
  let fs := fieldsOf j
  let read (j : Json) : String := match (strictly "replay_receipt" j : Except String ReplayReceiptW) with
    | .ok _ => "read"
    | .error e => if (e.splitOn "not in the schema's encoding").length > 1 then "refused" else e
  [s!"without companion: {read (Json.mkObj (fs.filter (·.1 != "companion")))}",
    s!"with an extra field: {read (Json.mkObj (fs ++ [("extra", Json.null)]))}"]

/-! ## Solar's 2.4 schema, pinned

`fixtures/schema/2.4.schema.json` is solar's 2.4 schema, copied verbatim, and its digest is pinned
here: a change to the schema fails this pin until the fixtures, the forms and the pin move with
it. The receipt this library writes has exactly the schema's receipt properties, each required. -/

/-- info: "9d5aaa13aedd7e48cd0598748379088a3642c0da21ef17b790cb2c5054598001" -/
#guard_msgs in #eval show IO String from do
  return Sha256.hexDigest (← IO.FS.readBinFile "Certify/Tests/fixtures/schema/2.4.schema.json")

/-- A definition of the schema, as far as these checks read it: its properties by name. -/
structure SchemaDef where
  properties : Std.TreeMap String Json
  required : List String
  deriving FromJson

/-- The schema's definitions these checks read. -/
structure SchemaDefs where
  ReplayReceipt : SchemaDef
  deriving FromJson

/-- The schema document, as far as these checks read it. -/
structure SchemaDoc where
  «$defs» : SchemaDefs
  deriving FromJson

#eval show IO Unit from do
  let schema : SchemaDoc ← IO.ofExcept (Json.parse
    (← IO.FS.readFile "Certify/Tests/fixtures/schema/2.4.schema.json") >>= fromJson?)
  let rec_ := schema.«$defs».ReplayReceipt
  let props := rec_.properties.keys
  unless props.length > 0 && rec_.required.mergeSort (· ≤ ·) == props do
    throw (IO.userError s!"ReplayReceipt requires {rec_.required}, has {props}")
  unless keysOf (toJson (receiptOf "")) == props do
    throw (IO.userError s!"replay_receipt fields {keysOf (toJson (receiptOf ""))}, the schema's {props}")

-- The receipt is written with its digest as a string; the fixture's reads, and the same body with
-- the digest null or without it is refused by the typed reader.
/-- info: (d, 1515151515151515151515151515151515151515151515151515151515151515, replay_receipt: ReplayReceiptW.statement_sha256: String expected, replay_receipt: ReplayReceiptW.statement_sha256: String expected) -/
#guard_msgs in #eval show IO Unit from do
  let w : ReplayReceiptW ← IO.ofExcept (strictly "replay_receipt" (toJson (receiptOf "d")))
  let body ← fixtureBody "replay_receipt" "replay_receipt"
  let fx : ReplayReceiptW ← IO.ofExcept (strictly "replay_receipt" body)
  let fs := fieldsOf body
  let err (j : Json) : String := match (strictly "replay_receipt" j : Except String ReplayReceiptW) with
    | .ok r => s!"read {r.statement_sha256}"
    | .error e => e
  let nulled := Json.mkObj (fs.map fun (k, v) => if k == "statement_sha256" then (k, Json.null) else (k, v))
  let without := Json.mkObj (fs.filter (·.1 != "statement_sha256"))
  IO.println s!"({w.statement_sha256}, {fx.statement_sha256}, {err nulled}, {err without})"
