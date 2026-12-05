import Certify.Stages.AsmCert

/-! # Schema 2.5's `asm_cert`

Solar's 2.5 schema is vendored at `fixtures/schema/2.5.schema.json` and pinned by its digest, and its
`asm_cert` fixtures at `fixtures/v2.5/`, byte for byte (solar's `crates/certify-schema/tests/fixtures`).
2.5 adds the routes `runContexts`, `knownContexts` and `boundedMemory`, and `mem`, the memory bound of
`boundedMemory`, always written and null on every other route. Checked here:

* the forms are the schema's: `AsmCert`'s, `MemBound`'s and `MemFuel`'s properties, each required,
  are the forms' fields, and `AsmRoute`'s names are `Form.asmRoutes`;
* every 2.5 fixture reads, `mem` set exactly for `boundedMemory`; the real 2.4 fixtures read at 2.0 to
  2.4 as the same certificate as their 2.5 twins, with `mem` null;
* at 2.0 to 2.4 an `asm_cert` of a route 2.5 adds is refused with why, and so is one with a `mem`;
* at 2.5 each of the decoder's refusals (solar's `cert::AsmCert::validate`) is its own case, with
  solar's reason, and each case's unmodified document reads, so each refusal is the change's alone. -/

namespace Certify.Tests.Schema25

open Lean Certify Certify.Schema Certify.Stages

/-- info: "039af8095365945d8372dcbeb3055d579392d18bd96013e80a6a8998cfac9210" -/
#guard_msgs in #eval show IO String from do
  return Sha256.hexDigest (← IO.FS.readBinFile "Certify/Tests/fixtures/schema/2.5.schema.json")

/-! ## The forms are the schema's -/

/-- A definition of the schema, as far as these checks read it. -/
structure SchemaDef where
  properties : Json
  required : List String
  deriving FromJson

/-- One constant of an enumeration's `oneOf`. -/
structure ConstDef where
  const : String
  deriving FromJson

/-- An enumeration of the schema. -/
structure EnumDef where
  oneOf : List ConstDef
  deriving FromJson

/-- The schema's definitions this test reads, decoded once. -/
structure Defs where
  AsmCert : SchemaDef
  MemBound : SchemaDef
  MemFuel : SchemaDef
  AsmRoute : EnumDef
  LengthDecode : EnumDef
  deriving FromJson

/-- The schema's `$defs`. -/
structure SchemaDoc where
  «$defs» : Defs
  deriving FromJson

/-- The sorted field names of an object. -/
def keysOf : Json → List String
  | .obj kvs => (kvs.toArray.toList.map (·.1)).mergeSort (· ≤ ·)
  | _ => []

/-- The sorted field names of an object form. -/
def formKeys : Form → List String
  | .obj fs => (fs.map (·.1)).mergeSort (· ≤ ·)
  | _ => []

#eval show IO Unit from do
  let s : SchemaDoc ← IO.ofExcept (Json.parse (← IO.FS.readFile "Certify/Tests/fixtures/schema/2.5.schema.json") >>= fromJson?)
  let d := s.«$defs»
  for (what, def_, form) in [("AsmCert", d.AsmCert, Form.asmCert), ("MemBound", d.MemBound, Form.memBound),
      ("MemFuel", d.MemFuel, Form.memFuel)] do
    let props := keysOf def_.properties
    if props.isEmpty then throw (IO.userError s!"{what}: no properties")
    unless def_.required.mergeSort (· ≤ ·) == props do throw (IO.userError s!"{what} requires {def_.required}, has {props}")
    unless formKeys form == props do throw (IO.userError s!"{what}: the form has {formKeys form}, the schema {props}")
  unless d.AsmRoute.oneOf.map (·.const) == Form.asmRoutes do
    throw (IO.userError s!"AsmRoute: {d.AsmRoute.oneOf.map (·.const)}")
  unless d.LengthDecode.oneOf.map (·.const) == ["solidityBytes"] do throw (IO.userError "LengthDecode")
  -- 2.4's form is 2.5's without mem.
  unless formKeys Form.asmCert24 == (formKeys Form.asmCert).filter (· != "mem") && (formKeys Form.asmCert).contains "mem" do
    throw (IO.userError "asmCert24")

/-! ## Reading -/

/-- A document's text read as an `asm_cert`: no key twice, the envelope, the body decoded once in its
version's shape and a 2.0 to 2.4 value upgraded to 2.5's (`openAsmCert`), then stated. -/
def readText (text : String) : Except String AsmCertDoc := do
  let j ← parseDocument text
  let d ← openAsmCert j
  d.toDoc.mapError (·.message)

/-- The text of an `asm_cert` document at `version` around `body`. -/
def docText (version : String) (body : Json) : String :=
  (Json.mkObj [("schema", "solar-certify"), ("version", version), ("kind", "asm_cert"), ("body", body)]).compress

/-- A fixture's text. -/
def fixture (f : String) : IO String := IO.FS.readFile s!"Certify/Tests/fixtures/{f}.json"

/-- A 2.5 fixture's body, decoded once. -/
def bodyOf (f : String) : IO AsmCertJ := do
  let j ← IO.ofExcept (parseDocument (← fixture f))
  IO.ofExcept (openAsmCert j)

/-- An object without the field `k`: a body as 2.0 to 2.4 write it, without `mem`. -/
def without (k : String) : Json → Json
  | .obj kvs => Json.mkObj (kvs.toArray.toList.filter (·.1 != k))
  | j => j

/-- What a certificate read states, for comparing two reads. -/
def summary (d : AsmCertDoc) : String :=
  s!"{d.route.name} {repr d.mem} {d.gasBound} {d.ctxs.isSome} {d.frames.isSome} {d.skipped} " ++
    s!"{d.cert.offsets} {d.cert.top} {d.cert.maxs} {d.cert.knowns}"

/-- The reader's verdict: `ok <summary>` or the refusal. -/
def verdict (text : String) : String :=
  match readText text with
  | .ok d => s!"ok {summary d}"
  | .error e => e

-- Every 2.5 fixture reads, with mem exactly on boundedMemory, whose bound is solar's example.
#eval show IO Unit from do
  let want := [("v2.5/asm_cert", "contexts"), ("v2.5/asm_cert_recursive", "recursive"),
    ("v2.5/asm_cert_run_contexts", "runContexts"), ("v2.5/asm_cert_known_contexts", "knownContexts"),
    ("v2.5/asm_cert_bounded_memory", "boundedMemory")]
  for (f, route) in want do
    let d ← IO.ofExcept (readText (← fixture f))
    unless d.route.name == route do throw (IO.userError s!"{f}: route {d.route.name}")
    unless d.mem.isSome == (route == "boundedMemory") do throw (IO.userError s!"{f}: mem {repr d.mem}")
  let d ← IO.ofExcept (readText (← fixture "v2.5/asm_cert_bounded_memory"))
  unless d.mem == some { slots := [3], base := 128, perWord := 32, blocks := [1], entry := 3, body := 1, exit := 0 } &&
      d.gasBound.isNone && d.cert.knowns == some [[], [some 64, none]] && d.ctxs.map (·.length) == some 2 do
    throw (IO.userError s!"bounded memory: {summary d}")
  let k ← IO.ofExcept (readText (← fixture "v2.5/asm_cert_known_contexts"))
  unless k.gasBound == some 1502803 && k.mem.isNone && k.cert.knowns.isSome do
    throw (IO.userError s!"known contexts: {summary k}")

-- The real 2.4 fixtures read with mem null at 2.0 to 2.4, as the same certificate as their 2.5 twins.
#eval show IO Unit from do
  for (old, new) in [("asm_cert", "v2.5/asm_cert"), ("asm_cert_recursive", "v2.5/asm_cert_recursive")] do
    let text ← fixture old
    let twin := verdict (← fixture new)
    unless twin.startsWith "ok " do throw (IO.userError s!"{new}: {twin}")
    for v in ["2.0", "2.1", "2.2", "2.3", "2.4"] do
      let at_ := text.replace "\"version\": \"2.4\"" s!"\"version\": \"{v}\""
      if v != "2.4" && at_ == text then throw (IO.userError s!"{old}: no version to replace")
      let got := verdict at_
      unless got == twin do throw (IO.userError s!"{old} at {v}: {got}, the 2.5 twin {twin}")

/-! ## Refused before 2.5 -/

-- An asm_cert of a route 2.5 adds is refused at 2.0 to 2.4 (in its 2.4 shape, without mem), with
-- why; one with a mem, null or a bound, is refused as an unknown field: 15 and 10 cases.
#eval show IO Unit from do
  let mut n := 0
  for (f, route) in [("v2.5/asm_cert_run_contexts", "runContexts"), ("v2.5/asm_cert_known_contexts", "knownContexts"),
      ("v2.5/asm_cert_bounded_memory", "boundedMemory")] do
    let body := without "mem" (toJson (← bodyOf f))
    for v in ["2.0", "2.1", "2.2", "2.3", "2.4"] do
      let got := verdict (docText v body)
      unless got == s!"a version {v} asm_cert has the route {route}, which version 2.5 adds" do
        throw (IO.userError s!"{route} at {v}: {got}")
      n := n + 1
  for f in ["v2.5/asm_cert", "v2.5/asm_cert_bounded_memory"] do
    let body := toJson (← bodyOf f)
    unless (verdict (docText "2.5" body)).startsWith "ok " do throw (IO.userError s!"{f} at 2.5")
    for v in ["2.0", "2.1", "2.2", "2.3", "2.4"] do
      let got := verdict (docText v body)
      unless got == "asm_cert: unknown field \"mem\"" do throw (IO.userError s!"{f} at {v}: {got}")
      n := n + 1
  unless n == 25 do throw (IO.userError s!"{n} cases")

/-! ## Refused at 2.5: solar's reasons -/

/-- Solar's prefix of a refusal of the fields a route reads. -/
def P : String := "asm_cert: an asm_cert whose route's fields do not hold: "

/-- One refusal case: its name, the document's text, and the refusal it must have. -/
structure Case where
  name : String
  text : String
  want : String

/-- Every refusal case, each one field of an accepted 2.5 fixture changed. -/
def cases : IO (List Case) := do
  let b ← bodyOf "v2.5/asm_cert_bounded_memory"
  let k ← bodyOf "v2.5/asm_cert_known_contexts"
  let some m := b.mem | throw (IO.userError "the bounded fixture has no mem")
  let at25 (d : AsmCertJ) := docText "2.5" (toJson d)
  let mut out : List Case := []
  -- A memory bound on any other route.
  out := out ++ [⟨"known with mem", at25 { k with mem := some m }, P ++ "route knownContexts has a memory bound, which only boundedMemory states"⟩]
  for (f, route) in [("v2.5/asm_cert", "contexts"), ("v2.5/asm_cert_recursive", "recursive"),
      ("v2.5/asm_cert_run_contexts", "runContexts")] do
    let d ← bodyOf f
    out := out ++ [⟨s!"{route} with mem", at25 { d with mem := some m }, P ++ s!"route {route} has a memory bound, which only boundedMemory states"⟩]
  let bm (m' : MemBound.MemBoundDoc) := at25 { b with mem := some m' }
  out := out ++ [
    ⟨"bounded without mem", at25 { b with mem := none }, P ++ "route boundedMemory has no memory bound"⟩,
    ⟨"bounded with a gas bound", at25 { b with gas_bound := some "1502803" }, P ++ "route boundedMemory has a gas bound"⟩,
    ⟨"bounded without ctxs", at25 { b with ctxs := none }, P ++ "route boundedMemory has no ctxs"⟩,
    ⟨"bounded without knowns", at25 { b with knowns := none }, P ++ "route boundedMemory has no knowns"⟩,
    ⟨"known without ctxs", at25 { k with ctxs := none }, P ++ "route knownContexts has no ctxs"⟩,
    ⟨"known without knowns", at25 { k with knowns := none }, P ++ "route knownContexts has no knowns"⟩,
    ⟨"no slot", bm { m with slots := [] }, P ++ "the memory bound names no slot"⟩,
    ⟨"no block", bm { m with blocks := [] }, P ++ "the memory bound names no block"⟩,
    ⟨"a block past the program's", bm { m with blocks := [1, 2] },
      P ++ "the memory bound's block 2 is not one of the program's 2 blocks"⟩,
    ⟨"a negative slot", bm { m with slots := ["-3"] }, P ++ "the memory bound's slot -3 is negative"⟩,
    ⟨"a slot of 2^256", bm { m with slots := [toString (2 ^ 256 : Nat)] },
      P ++ s!"the memory bound's slot {2 ^ 256} is not below 2^256"⟩,
    ⟨"a negative base", bm { m with base := "-1" }, P ++ "the memory bound's base -1 is negative"⟩,
    ⟨"a negative per_word", bm { m with per_word := "-32" }, P ++ "the memory bound's per_word -32 is negative"⟩,
    ⟨"a negative fuel entry", bm { m with fuel := { m.fuel with entry := "-3" } },
      P ++ "the memory bound's fuel entry -3 is negative"⟩,
    ⟨"a negative fuel body", bm { m with fuel := { m.fuel with body := "-1" } },
      P ++ "the memory bound's fuel body -1 is negative"⟩,
    ⟨"a negative fuel exit", bm { m with fuel := { m.fuel with exit := "-1" } },
      P ++ "the memory bound's fuel exit -1 is negative"⟩,
    -- Every reason at once, in solar's order.
    ⟨"two reasons", at25 { b with gas_bound := some "1", ctxs := none },
      P ++ "route boundedMemory has no ctxs; route boundedMemory has a gas bound"⟩,
    -- The checkers with known contexts read no frames (refused here, beyond solar's decoder).
    ⟨"known with frames", at25 { k with frames := some { blocks := [], calls := [] } }, "asm_cert: the route knownContexts takes no frames"⟩,
    ⟨"bounded with frames", at25 { b with frames := some { blocks := [], calls := [] } }, "asm_cert: the route boundedMemory takes no frames"⟩,
    ⟨"another decode", bm { m with decode := "other" }, "asm_cert.mem.decode: unknown \"other\""⟩]
  -- An unknown field in the bound or its fuel, by the form, on the fixture's own text.
  let text ← fixture "v2.5/asm_cert_bounded_memory"
  for (name, a, z, want) in [("an unknown field in mem", "\"per_word\": \"32\",", "\"per_word\": \"32\", \"top\": \"0\",",
        "asm_cert.mem: unknown field \"top\""),
      ("an unknown field in the fuel", "\"exit\": \"0\"", "\"exit\": \"0\", \"loop\": \"0\"",
        "asm_cert.mem.fuel: unknown field \"loop\"")] do
    let t := text.replace a z
    if t == text then throw (IO.userError s!"{name}: nothing replaced")
    out := out ++ [⟨name, t, want⟩]
  return out

#eval show IO Unit from do
  let cs ← cases
  unless cs.length == 26 do throw (IO.userError s!"{cs.length} cases")
  for c in cs do
    let got := verdict c.text
    unless got == c.want do throw (IO.userError s!"{c.name}: {got}, want {c.want}")
  -- Each case's base reads: the fixtures, re-encoded from their decoded bodies, read as they do.
  for f in ["v2.5/asm_cert_bounded_memory", "v2.5/asm_cert_known_contexts", "v2.5/asm_cert", "v2.5/asm_cert_recursive",
      "v2.5/asm_cert_run_contexts"] do
    let got := verdict (docText "2.5" (toJson (← bodyOf f)))
    unless got == verdict (← fixture f) && got.startsWith "ok " do throw (IO.userError s!"{f} re-encoded: {got}")

-- The largest slot, 2^256 - 1, still reads.
#eval show IO Unit from do
  let b ← bodyOf "v2.5/asm_cert_bounded_memory"
  let some m := b.mem | throw (IO.userError "no mem")
  let d ← IO.ofExcept (readText (docText "2.5" (toJson { b with mem := some { m with slots := [toString (2 ^ 256 - 1 : Nat)] } })))
  unless (d.mem.map (·.slots)) == some [2 ^ 256 - 1] do throw (IO.userError s!"{repr d.mem}")

end Certify.Tests.Schema25
