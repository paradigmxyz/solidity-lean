import Lean.Data.Json
import Certify.Schema.Sha256
import Certify.Schema.Duplicate
import Certify.Schema.Form

/-!
# The `solar-certify` interchange, Lean side

Every file the certify driver and Lean exchange is an envelope
`{"schema": "solar-certify", "version": "MAJOR.MINOR", "kind": K, "body": ...}` (the schema's
crate, `crates/certify-schema` in solar, defines it; its README holds the encoding and the
versioning rules). This module reads and writes the envelope, checks a document's version and
digest before reading it, and mirrors the kinds Lean reads or writes itself: the
`certify_request`, the `lean_report` and the `replay_receipt`. Bodies that mirror a Lean
inductive (stages, the spec bundle, the assembly certificate) are read with that inductive's own
`FromJson` by the modules that build them.

Readers read exactly version 2.1 (each version has its own decoder; one without a decoder here,
such as 2.0, is refused, never read as another), refuse an object with a key twice
(`noDuplicateKeys`, before the text is parsed), and refuse unknown and missing fields: every field
is required and always written, so a document is never half read.
-/

namespace Certify.Schema

open Lean

/-- The schema's identifier. -/
def schemaId : String := "solar-certify"

/-- The version this reader and writer implement. -/
def version : Nat × Nat := (2, 1)

/-- Reads `"MAJOR.MINOR"`, refusing leading zeros and anything else. -/
def parseVersion (s : String) : Except String (Nat × Nat) := do
  let part (p : String) : Except String Nat :=
    if p.isEmpty || (p.length > 1 && p.front == '0') || !p.all Char.isDigit then
      .error s!"version {s.quote} is not MAJOR.MINOR"
    else .ok p.toNat!
  match s.splitOn "." with
  | [a, b] => return (← part a, ← part b)
  | _ => .error s!"version {s.quote} is not MAJOR.MINOR"

/-- Whether this reader reads a document at `v`: exactly its own version (each version has its own
decoder; one without a decoder here is refused, never read as another version). -/
def readable (v : Nat × Nat) : Bool := v == version

/-- Reads a value with its derived decoder, refusing JSON it does not re-encode to exactly: Lean's
derived `FromJson` skips unknown fields and reads a missing `Option` field as `none`, and the
derived `ToJson` writes every field (`none` as `null`), so the round trip refuses an unknown or
missing field, a structure written as an array and a number not written canonically. -/
def strictly {α} [FromJson α] [ToJson α] (what : String) (j : Json) : Except String α := do
  let v : α ← (fromJson? j).mapError (s!"{what}: " ++ ·)
  unless toJson v == j do
    .error s!"{what}: not in the schema's encoding (an unknown or missing field): {(j.compress.take 200).toString}"
  return v

/-- The JSON of a document's text, refusing an object with a key twice before it is parsed. -/
def parseDocument (text : String) : Except String Json := do
  noDuplicateKeys text
  Json.parse text

/-- A document reference of a request: its kind (one of `Form.kinds`), path relative to the request,
and SHA-256. -/
structure DocumentRef where
  kind : String
  path : String
  sha256 : String
  deriving Repr, Inhabited, FromJson, ToJson

/-- A kind of the schema (`Form.kinds`), refusing any other. -/
def checkKind (what kind : String) : Except String Unit :=
  unless Form.kinds.contains kind do .error s!"{what}: unknown kind {kind.quote}"

/-- The tier a run asks for. -/
inductive Tier where
  | compiled | functional | openFunctional | certified | lifecycle
  deriving Repr, Inhabited, DecidableEq

instance : FromJson Tier where
  fromJson?
    | .str "compiled" => .ok .compiled
    | .str "functional" => .ok .functional
    | .str "open_functional" => .ok .openFunctional
    | .str "certified" => .ok .certified
    | .str "lifecycle" => .ok .lifecycle
    | j => .error s!"tier: unknown {j.compress}"

/-- The source file of a run, relative to the request, with its SHA-256. -/
structure SourceFile where
  path : String
  sha256 : String
  deriving Repr, Inhabited, FromJson

/-- Lean's resource settings for the run. -/
structure LeanOptions where
  heartbeats : Nat
  maxRecDepth : Option Nat
  deriving Repr, Inhabited

/-- `request::LeanOptions` as the schema writes it. -/
structure LeanOptionsJ where
  heartbeats : Nat
  max_rec_depth : Option Nat
  deriving FromJson

instance : FromJson LeanOptions where
  fromJson? j := do
    let o : LeanOptionsJ ← fromJson? j
    return { heartbeats := o.heartbeats, maxRecDepth := o.max_rec_depth }

/-- An integer of the interchange that may exceed 2^53: a decimal string. -/
structure BigInt where
  val : Int
  deriving Repr, Inhabited, DecidableEq

instance : FromJson BigInt where
  fromJson?
    | .str s => match s.toInt? with
      | some i => if s == toString i then .ok ⟨i⟩ else .error s!"integer {s.quote} is not canonical"
      | none => .error s!"integer {s.quote} is not a decimal string"
    | j => .error s!"expected a decimal string, got {j.compress}"

instance : ToJson BigInt where
  toJson i := .str (toString i.val)

/-- The call a statement's witness clause requires to succeed (chosen and validated by the
driver). -/
structure SucceedsWitness where
  function : String
  selector : Nat
  arity : Nat
  args : Array BigInt
  value : BigInt
  deriving Repr, Inhabited, FromJson

/-- How a function's source stage is connected; `loop` indexes the run's `source_facts` loops. -/
inductive Route where
  | generic
  | loopErasure (loop : Nat)
  | while (loop : Nat)
  | unrolled (loop : Nat) (iterations : BigInt)
  deriving Repr, Inhabited, FromJson

/-- A function's route. -/
structure FunctionRoute where
  function : String
  selector : Nat
  route : Route
  deriving Repr, Inhabited, FromJson

/-- A negative control: the run is an edited copy and must fail with `expectedClass`. -/
structure Negative where
  id : String
  expectedClass : String
  deriving Repr, Inhabited

/-- `request::Negative` as the schema writes it. -/
structure NegativeJ where
  id : String
  expected_class : String
  deriving FromJson

/-- What the driver asks Lean to prove (`certify_request`). -/
structure CertifyRequest where
  name : String
  contract : String
  module : String
  tier : Tier
  source : SourceFile
  documents : Array DocumentRef
  constructorArgs : Array BigInt
  lean : LeanOptions
  report : String
  succeedsWitness : Option SucceedsWitness := none
  routes : Array FunctionRoute := #[]
  anyCaller : Bool := false
  constructorWidths : Array Nat := #[]
  negative : Option Negative := none
  deriving Repr, Inhabited

/-- `request::CertifyRequest` as the schema writes it, field for field (`Form.certifyRequest` checks
its whole shape first). -/
structure CertifyRequestJ where
  name : String
  contract : String
  module : String
  tier : Tier
  source : SourceFile
  documents : Array DocumentRef
  constructor_args : Array BigInt
  lean : LeanOptions
  report : String
  succeeds_witness : Option SucceedsWitness
  routes : Array FunctionRoute
  any_caller : Bool
  constructor_widths : Array Nat
  negative : Option NegativeJ
  deriving FromJson

instance : FromJson CertifyRequest where
  fromJson? j := do
    let r : CertifyRequestJ ← fromJson? j
    for d in r.documents do checkKind "document" d.kind
    return { name := r.name, contract := r.contract, module := r.module, tier := r.tier, source := r.source,
             documents := r.documents, constructorArgs := r.constructor_args, lean := r.lean, report := r.report,
             succeedsWitness := r.succeeds_witness, routes := r.routes, anyCaller := r.any_caller,
             constructorWidths := r.constructor_widths,
             negative := r.negative.map fun n => { id := n.id, expectedClass := n.expected_class } }

/-- What became of one theorem. -/
inductive TheoremStatus where
  | checked | failed | refused | refuted
  deriving Repr, Inhabited, DecidableEq

instance : ToJson TheoremStatus where
  toJson | .checked => "checked" | .failed => "failed" | .refused => "refused" | .refuted => "refuted"

/-- A Lean error position: 1-based line, 0-based column. -/
structure LeanError where
  file : String
  line : Nat
  column : Nat
  message : String
  deriving Repr, Inhabited

instance : ToJson LeanError where
  toJson e := Json.mkObj [("file", e.file), ("line", e.line), ("column", e.column), ("message", e.message)]

/-- One theorem's result. -/
structure TheoremResult where
  name : String
  status : TheoremStatus
  axioms : Array String := #[]
  statement : Option String := none
  why : Option String := none
  error : Option LeanError := none
  /-- The refusal or failure class, compared against a negative control's expected class. -/
  failureClass : Option String := none
  deriving Repr, Inhabited

instance : ToJson TheoremResult where
  toJson t := Json.mkObj [("name", t.name), ("status", toJson t.status),
    ("axioms", toJson (t.axioms.qsort (· < ·))), ("statement", toJson t.statement),
    ("why", toJson t.why), ("error", toJson t.error), ("class", toJson t.failureClass)]

/-- What Lean checked of one module (`lean_report`). -/
structure LeanReport where
  module : String
  tool : String
  theorems : Array TheoremResult := #[]
  probes : List (String × Json) := []
  deriving Inhabited

instance : ToJson LeanReport where
  toJson r := Json.mkObj [("module", r.module), ("tool", r.tool), ("theorems", toJson r.theorems),
    ("probes", Json.mkObj r.probes)]

/-- One shard of a kernel replay. -/
structure ReplayShard where
  shard : Nat
  of : Nat
  proofsChecked : Nat
  proofsSha256 : String
  outSha256 : String
  exit : Int
  deriving Repr, Inhabited

instance : ToJson ReplayShard where
  toJson s := Json.mkObj [("shard", s.shard), ("of", s.of), ("proofs_checked", s.proofsChecked),
    ("proofs_sha256", s.proofsSha256), ("out_sha256", s.outSha256), ("exit", s.exit)]

/-- The checker that replayed. -/
structure ReplayChecker where
  path : String
  sha256 : String
  tool : String
  toolSha256 : String
  run : String
  exit : Int
  deriving Repr, Inhabited

instance : ToJson ReplayChecker where
  toJson c := Json.mkObj [("path", c.path), ("sha256", c.sha256), ("tool", c.tool),
    ("tool_sha256", c.toolSha256), ("run", c.run), ("exit", c.exit)]

/-- The kernel replay of a theorem's closure, accounted across its shards (`replay_receipt`). -/
structure ReplayReceipt where
  closure : Nat
  replayedCount : Nat
  trustedCount : Nat := 0
  unaccounted : Array String := #[]
  theoremName : String
  statement : String
  closureSha256 : String
  kinds : List (String × Nat)
  theoremProofs : Nat
  axioms : Array String
  axiomsAllowed : Array String := #["propext", "Classical.choice", "Quot.sound"]
  sorryPresent : Bool
  constants : Array (String × String)
  shards : Array ReplayShard
  checker : ReplayChecker
  toolchain : String
  deriving Inhabited

instance : ToJson ReplayReceipt where
  toJson r := Json.mkObj [("closure", r.closure), ("replayed_count", r.replayedCount),
    ("trusted_count", r.trustedCount), ("trusted", Json.mkObj []), ("unaccounted", toJson r.unaccounted),
    ("unit", "constants"), ("theorem", r.theoremName), ("statement", r.statement),
    ("closure_sha256", r.closureSha256), ("kinds", Json.mkObj (r.kinds.map fun (k, n) => (k, toJson n))),
    ("theorem_proofs", r.theoremProofs), ("axioms", toJson r.axioms), ("axioms_allowed", toJson r.axiomsAllowed),
    ("sorry_present", r.sorryPresent), ("constants", toJson (r.constants.map fun (a, b) => #[a, b])),
    ("shards", toJson r.shards), ("checker", toJson r.checker), ("toolchain", r.toolchain)]

/-- An envelope, as every document is written: its schema, version, kind and body. -/
structure Envelope where
  schema : String
  version : String
  kind : String
  body : Json
  deriving FromJson

/-- The form of an envelope: exactly its four fields. -/
def Form.envelope : Form := .obj [("schema", .str), ("version", .str), ("kind", .str), ("body", .any)]

/-- The body of an envelope of kind `kind`, after checking its shape (`Form.envelope`), then the
schema, version and kind of the envelope decoded once. -/
def openEnvelope (kind : String) (j : Json) : Except String Json := do
  checkForm "envelope" Form.envelope j
  let e : Envelope ← fromJson? j
  unless e.schema == schemaId do .error s!"not a {schemaId} document: schema {e.schema.quote}"
  let v ← parseVersion e.version
  unless readable v do
    .error s!"{schemaId} document version {v.1}.{v.2} is not readable at version {version.1}.{version.2}"
  checkKind "envelope" e.kind
  unless e.kind == kind do .error s!"expected a {kind} document, got {e.kind}"
  return e.body

/-- An envelope of kind `kind` around `body`, as a writer writes it. -/
def envelope (kind : String) (body : Json) : Json :=
  Json.mkObj [("schema", schemaId), ("version", s!"{version.1}.{version.2}"), ("kind", kind), ("body", body)]

/-- A string as the schema's writer quotes it (serde_json): `"`, `\` and the control characters
escaped (`\n`, `\r`, `\t`, `\b`, `\f`, else `\u00XX`), everything else as it is. -/
def quoteJson (s : String) : String := Id.run do
  let hex (n : Nat) : String :=
    let d := Nat.toDigits 16 n
    String.ofList (List.replicate (4 - d.length) '0' ++ d)
  let mut out := "\""
  for c in s.toList do
    out := match c with
      | '"' => out ++ "\\\""
      | '\\' => out ++ "\\\\"
      | '\n' => out ++ "\\n"
      | '\r' => out ++ "\\r"
      | '\t' => out ++ "\\t"
      | '\x08' => out ++ "\\b"
      | '\x0c' => out ++ "\\f"
      | c => if c.toNat < 0x20 then out ++ "\\u" ++ hex c.toNat else out.push c
  return out ++ "\""

/-- The schema's canonical text of a value at nesting level `lvl`: every object's keys sorted (Lean's
JSON objects are ordered by key), two-space indentation, one element or field per line, `[]` and `{}`
when empty, as the schema's writer pretty-prints. -/
partial def canonical (j : Json) (lvl : Nat := 0) : String :=
  let ind (k : Nat) := String.ofList (List.replicate (2 * k) ' ')
  match j with
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .str s => quoteJson s
  | .arr xs =>
    if xs.isEmpty then "[]" else
    "[\n" ++ ",\n".intercalate (xs.toList.map fun x => ind (lvl + 1) ++ canonical x (lvl + 1)) ++
      "\n" ++ ind lvl ++ "]"
  | .obj kvs =>
    let fs := kvs.toArray
    if fs.isEmpty then "{}" else
    "{\n" ++ ",\n".intercalate (fs.toList.map fun (k, x) =>
      ind (lvl + 1) ++ quoteJson k ++ ": " ++ canonical x (lvl + 1)) ++ "\n" ++ ind lvl ++ "}"

/-- A document's text as the schema's writer writes it: the envelope's fields in their order
(`schema`, `version`, `kind`, `body`), the body in the canonical text (`canonical`), and a final
newline, so its bytes, and its digest, depend on its content only. -/
def documentText (kind : String) (body : Json) : String :=
  "{\n  \"schema\": " ++ quoteJson schemaId ++ ",\n  \"version\": " ++
    quoteJson s!"{version.1}.{version.2}" ++ ",\n  \"kind\": " ++ quoteJson kind ++ ",\n  \"body\": " ++
    canonical body 1 ++ "\n}\n"

/-- Writes a document (`documentText`). -/
def writeDocument (path : System.FilePath) (kind : String) (body : Json) : IO Unit :=
  IO.FS.writeFile path (documentText kind body)

/-- Reads the file at `path` after checking that its bytes have the SHA-256 `sha256`, and opens
it as a document of kind `kind`: no key twice in an object, exactly this version, and, for a kind
with a form (`Form.ofKind?`), the whole body checked against it. -/
def readChecked (path : System.FilePath) (kind sha256 : String) : IO Json := do
  let bytes ← IO.FS.readBinFile path
  let got := Sha256.hexDigest bytes
  unless got == sha256 do
    throw <| IO.userError s!"{path}: SHA-256 {got}, the request names {sha256}"
  let some text := String.fromUTF8? bytes | throw <| IO.userError s!"{path}: not UTF-8"
  let j ← IO.ofExcept ((parseDocument text).mapError (s!"{path}: " ++ ·))
  let body ← IO.ofExcept ((openEnvelope kind j).mapError (s!"{path}: " ++ ·))
  if let some f := Form.ofKind? kind then
    IO.ofExcept ((checkForm kind f body).mapError (s!"{path}: " ++ ·))
  return body

/-- A request read from `path`, with the directory its references are relative to. -/
def readRequest (path : System.FilePath) : IO (CertifyRequest × System.FilePath) := do
  let j ← IO.ofExcept ((parseDocument (← IO.FS.readFile path)).mapError (s!"{path}: " ++ ·))
  let body ← IO.ofExcept (openEnvelope "certify_request" j)
  IO.ofExcept ((checkForm "certify_request" Form.certifyRequest body).mapError (s!"{path}: " ++ ·))
  let req ← IO.ofExcept (fromJson? body : Except String CertifyRequest)
  return (req, path.parent.getD ".")

/-- The one document of kind `kind` a request names, read and checked; `none` when it names
none, an error when it names several. -/
def CertifyRequest.document? (req : CertifyRequest) (dir : System.FilePath) (kind : String) :
    IO (Option Json) := do
  match req.documents.filter (·.kind == kind) with
  | #[] => return none
  | #[d] => return some (← readChecked (dir / d.path) kind d.sha256)
  | _ => throw <| IO.userError s!"the request names several {kind} documents"

end Certify.Schema
