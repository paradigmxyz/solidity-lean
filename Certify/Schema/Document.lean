import Lean.Data.Json
import Lean.Data.Json.FromToJson.Extra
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

Readers read versions 2.4 to 2.7, an `asm_cert` also at 2.0 to 2.3, and a `creation_code` only at 2.7, the
version that adds it (each version has its own decoder; one without a decoder here, such as any other kind at 2.0 to 2.3, is refused, never read
as another). Every kind's 2.4 shape is its 2.5 shape but `asm_cert`'s: 2.5 adds its routes
`runContexts`, `knownContexts` and `boundedMemory` and its field `mem`, so an `asm_cert` is decoded
once, in its own version's shape, into that version's structure, and a 2.0 to 2.4 value upgraded
to 2.5's (`Certify.Schema.openAsmCert`, solar's `cert::v2_4::upgrade`); `openEnvelope` refuses the
kind, so no reader opens an `asm_cert` body as JSON without its version. Every kind's 2.6
shape is its 2.5 shape but `certify_request`'s: 2.6 adds `lean.budgets`, each module's own budget,
always written, so a request of 2.4 or 2.5 is read in its own shape, refused when it has
`budgets`, and stated as 2.6 states it, with `budgets` `{}` (`upgradeRequest25`). Every kind's 2.7 shape is
its 2.6 shape: 2.7 adds the kind `creation_code` (`Certify.Schema.CertifyRequest.creationCode?`), which a
request of 2.7 may name and one of 2.6 or before may not. Readers refuse
an object with a key twice (`noDuplicateKeys`, before the text is parsed), and refuse unknown and
missing fields: every field is required and always written, so a document is never half read.
Writers write 2.4, which a 2.5, 2.6 or 2.7 reader reads, and a `certify_request` at 2.6, the version that
has `lean.budgets` (`writeVersion`).
-/

namespace Certify.Schema

open Lean

/-- The schema's identifier. -/
def schemaId : String := "solar-certify"

/-- The version the writers write: every kind they write but `certify_request` has the same shape at
2.4, 2.5 and 2.6. -/
def version : Nat × Nat := (2, 4)

/-- The version a writer writes a document of `kind` at: a `certify_request` at 2.6, whose `lean` has
`budgets`, which 2.4 and 2.5 refuse, a `creation_code` at 2.7, the only version that has it; every
other kind at `version`. A request naming a `creation_code` is read only at 2.7, so Lean writes none. -/
def writeVersion (kind : String) : Nat × Nat :=
  if kind == "certify_request" then (2, 6) else if kind == "creation_code" then (2, 7) else version

/-- Reads `"MAJOR.MINOR"`, refusing leading zeros and anything else. -/
def parseVersion (s : String) : Except String (Nat × Nat) := do
  let part (p : String) : Except String Nat :=
    if p.isEmpty || (p.length > 1 && p.front == '0') || !p.all Char.isDigit then
      .error s!"version {s.quote} is not MAJOR.MINOR"
    else .ok p.toNat!
  match s.splitOn "." with
  | [a, b] => return (← part a, ← part b)
  | _ => .error s!"version {s.quote} is not MAJOR.MINOR"

/-- The versions this reader reads a document of `kind` at: 2.4 to 2.7, for an `asm_cert` also 2.0 to
2.3, whose `asm_cert` shape is 2.4's, and for a `creation_code`, which 2.7 adds, only 2.7 (solar's
decoders, `DECODERS`, for the kinds read here). -/
def readVersions (kind : String) : List (Nat × Nat) :=
  if kind == "asm_cert" then [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7)]
  else if kind == "creation_code" then [(2, 7)]
  else [(2, 4), (2, 5), (2, 6), (2, 7)]

/-- Whether this reader reads a document of `kind` at `v` (each version has its own decoder; one
without a decoder here is refused, never read as another version). -/
def readable (kind : String) (v : Nat × Nat) : Bool := (readVersions kind).contains v

/-- `readVersions kind` as the refusal names them: `2.4 or 2.5 or 2.6 or 2.7`. -/
def readVersionsText (kind : String) : String :=
  " or ".intercalate ((readVersions kind).map fun (a, b) => s!"{a}.{b}")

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

instance : ToJson Tier where
  toJson
    | .compiled => "compiled"
    | .functional => "functional"
    | .openFunctional => "open_functional"
    | .certified => "certified"
    | .lifecycle => "lifecycle"

/-- The source file of a run, relative to the request, with its SHA-256. -/
structure SourceFile where
  path : String
  sha256 : String
  deriving Repr, Inhabited, FromJson, ToJson

/-- The cap of a module budget's heartbeats (thousands, as `maxHeartbeats`): solar's
`request::MAX_HEARTBEATS`, which the driver also caps them at. -/
def maxBudgetHeartbeats : Nat := 50000000

/-- The cap of a module budget's recursion depth: solar's `request::MAX_REC_DEPTH`. -/
def maxBudgetRecDepth : Nat := 100000

/-- One module's Lean budget (`request::Budget`, 2.6): the part elaborating that module runs within
`heartbeats` thousand heartbeats (as `maxHeartbeats`) and recursion depth `maxRecDepth`. -/
structure Budget where
  heartbeats : Nat
  maxRecDepth : Nat
  deriving Repr, Inhabited, DecidableEq

/-- `request::Budget` as the schema writes it (`Form.budget`: both fields, nothing else). -/
structure BudgetJ where
  heartbeats : Nat
  max_rec_depth : Nat
  deriving FromJson, ToJson

instance : FromJson Budget where
  fromJson? j := do
    let b : BudgetJ ← fromJson? j
    return { heartbeats := b.heartbeats, maxRecDepth := b.max_rec_depth }

instance : ToJson Budget where
  toJson b := toJson ({ heartbeats := b.heartbeats, max_rec_depth := b.maxRecDepth } : BudgetJ)

/-- Each module's own budget, by its full module name (`req.moduleRoot ++ "." ++ rel`). -/
abbrev Budgets := Std.TreeMap String Budget compare

/-- Lean's resource settings for the run: the request's heartbeats and recursion depth, and the
budget of each module whose part needs another (`budgets`, 2.6; none before). -/
structure LeanOptions where
  heartbeats : Nat
  maxRecDepth : Option Nat
  budgets : Budgets := {}
  deriving Repr, Inhabited

/-- `request::LeanOptions` as the schema writes it (2.6; a 2.4 or 2.5 `lean` is stated with `budgets`
`{}` before it is decoded, `upgradeRequest25`). -/
structure LeanOptionsJ where
  budgets : Budgets
  heartbeats : Nat
  max_rec_depth : Option Nat
  deriving FromJson, ToJson

/-- Refused unless `v` is above zero, which Lean reads as no limit, and at most `cap`. -/
def withinCap (what : String) (v cap : Nat) : Except String Unit :=
  if v == 0 then .error s!"{what} is 0, which Lean reads as no limit"
  else if v > cap then .error s!"{what} {v} is above the cap {cap}"
  else pure ()

/-- Refused unless every module budget names a module (a dotted name of nonempty components) and
its values are within their caps and above zero, as solar's `LeanOptions::validate` refuses them: a
budget of 0 heartbeats would give its part no limit at all. -/
def checkBudgets (bs : Budgets) : Except String Unit := do
  for (m, b) in bs do
    if m.isEmpty || (m.splitOn ".").any (·.isEmpty) then
      .error s!"lean.budgets names {m.quote}, not a module name"
    withinCap s!"lean.budgets {m}: heartbeats" b.heartbeats maxBudgetHeartbeats
    withinCap s!"lean.budgets {m}: max_rec_depth" b.maxRecDepth maxBudgetRecDepth

/-- A request's `lean` as 2.4 and 2.5 write it (`Form.leanOptions25`), decoded once to state it
as 2.6 does (`upgradeRequest25`). -/
structure LeanOptions25J where
  heartbeats : Nat
  max_rec_depth : Option Nat
  deriving FromJson, ToJson

instance : FromJson LeanOptions where
  fromJson? j := do
    let o : LeanOptionsJ ← fromJson? j
    checkBudgets o.budgets
    return { heartbeats := o.heartbeats, maxRecDepth := o.max_rec_depth, budgets := o.budgets }

instance : ToJson LeanOptions where
  toJson o := toJson ({ budgets := o.budgets, heartbeats := o.heartbeats, max_rec_depth := o.maxRecDepth } : LeanOptionsJ)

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
  deriving Repr, Inhabited, FromJson, ToJson

/-- How a function's source stage is connected; `loop` indexes the run's `source_facts` loops. -/
inductive Route where
  | generic
  | loopErasure (loop : Nat)
  | while (loop : Nat)
  | unrolled (loop : Nat) (iterations : BigInt)
  deriving Repr, Inhabited, FromJson, ToJson

/-- A function's route. -/
structure FunctionRoute where
  function : String
  selector : Nat
  route : Route
  deriving Repr, Inhabited, FromJson, ToJson

/-- A negative control: the run is an edited copy and must fail with `expectedClass`. -/
structure Negative where
  id : String
  expectedClass : String
  deriving Repr, Inhabited

/-- `request::Negative` as the schema writes it. -/
structure NegativeJ where
  id : String
  expected_class : String
  deriving FromJson, ToJson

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
  /-- The digest of the source's frozen import closure, or `none` for a single source without
  one. -/
  sourceClosureSha256 : Option String := none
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
  source_closure_sha256 : Option String
  deriving FromJson, ToJson

instance : FromJson CertifyRequest where
  fromJson? j := do
    let r : CertifyRequestJ ← fromJson? j
    for d in r.documents do checkKind "document" d.kind
    return { name := r.name, contract := r.contract, module := r.module, tier := r.tier, source := r.source,
             documents := r.documents, constructorArgs := r.constructor_args, lean := r.lean, report := r.report,
             succeedsWitness := r.succeeds_witness, routes := r.routes, anyCaller := r.any_caller,
             constructorWidths := r.constructor_widths,
             negative := r.negative.map fun n => { id := n.id, expectedClass := n.expected_class },
             sourceClosureSha256 := r.source_closure_sha256 }

/-- A request as the schema writes it, every field (`none` as `null`): what `certify negatives`
writes for a case, read back by the parts with the decoder above. -/
instance : ToJson CertifyRequest where
  toJson r := toJson ({
    name := r.name, contract := r.contract, module := r.module, tier := r.tier, source := r.source,
    documents := r.documents, constructor_args := r.constructorArgs, lean := r.lean, report := r.report,
    succeeds_witness := r.succeedsWitness, routes := r.routes, any_caller := r.anyCaller,
    constructor_widths := r.constructorWidths,
    negative := r.negative.map fun n => { id := n.id, expected_class := n.expectedClass },
    source_closure_sha256 := r.sourceClosureSha256 } : CertifyRequestJ)

/-- A negative control's id as one component of a Lean module name: every character outside
`[A-Za-z0-9_]` becomes `_`, and a leading digit gets an `n` before it (`evm-add-sub` is
`evm_add_sub`). -/
def negativeComponent (id : String) : String :=
  let s := String.ofList (id.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')
  match s.toList.head? with
  | some c => if c.isDigit then "n" ++ s else s
  | none => s

/-- The root of a request's module names: the run's name, or for a negative control
`<name>.Negative.<id'>` (`negativeComponent`), so that a mutant's modules are its own and never
import the run's. The declarations keep the request's `module` namespace either way. -/
def CertifyRequest.moduleRoot (req : CertifyRequest) : String :=
  match req.negative with
  | none => req.name
  | some n => s!"{req.name}.Negative.{negativeComponent n.id}"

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
  /-- The full name of the headline theorem this result is the non-vacuity companion of, or `none`
  when it is no companion. -/
  companionOf : Option String := none
  deriving Repr, Inhabited

instance : ToJson TheoremResult where
  toJson t := Json.mkObj [("name", t.name), ("status", toJson t.status),
    ("axioms", toJson (t.axioms.qsort (· < ·))), ("statement", toJson t.statement),
    ("why", toJson t.why), ("error", toJson t.error), ("class", toJson t.failureClass),
    ("companion_of", toJson t.companionOf)]

/-- What Lean checked of one module (`lean_report`). -/
structure LeanReport where
  module : String
  tool : String
  theorems : Array TheoremResult := #[]
  probes : List (String × Json) := []
  /-- What the tool checks beyond the theorems' own statements, each once (an open list, empty
  when none; `nonvacuity` once check-final enforces the companion). -/
  capabilities : Array String := #[]
  deriving Inhabited

instance : ToJson LeanReport where
  toJson r := Json.mkObj [("module", r.module), ("tool", r.tool), ("theorems", toJson r.theorems),
    ("probes", Json.mkObj r.probes), ("capabilities", toJson r.capabilities)]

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
  /-- The non-vacuity companion replayed with the theorem (`NS.satisfiable` beside `NS.final`):
  its full name, or `none` when the environment holds none. Always written. -/
  companion : Option String := none
  /-- The SHA-256 of the canonical printing of the statement's value (`Certify.Audit.Canon`, the
  printing `statement-dump` digests), the same digest check-final reports. Always written. -/
  statementSha256 : String
  deriving Inhabited

instance : ToJson ReplayReceipt where
  toJson r := Json.mkObj [("closure", r.closure), ("replayed_count", r.replayedCount),
    ("trusted_count", r.trustedCount), ("trusted", Json.mkObj []), ("unaccounted", toJson r.unaccounted),
    ("unit", "constants"), ("theorem", r.theoremName), ("statement", r.statement),
    ("closure_sha256", r.closureSha256), ("kinds", Json.mkObj (r.kinds.map fun (k, n) => (k, toJson n))),
    ("theorem_proofs", r.theoremProofs), ("axioms", toJson r.axioms), ("axioms_allowed", toJson r.axiomsAllowed),
    ("sorry_present", r.sorryPresent), ("constants", toJson (r.constants.map fun (a, b) => #[a, b])),
    ("shards", toJson r.shards), ("checker", toJson r.checker), ("toolchain", r.toolchain),
    ("companion", toJson r.companion), ("statement_sha256", r.statementSha256)]

/-- An envelope, as every document is written: its schema, version, kind and body. -/
structure Envelope where
  schema : String
  version : String
  kind : String
  body : Json
  deriving FromJson

/-- The form of an envelope: exactly its four fields. -/
def Form.envelope : Form := .obj [("schema", .str), ("version", .str), ("kind", .str), ("body", .any)]

/-- The `lean` of a request body, decoded once (`upgradeRequest25`). -/
structure RequestLeanOf where
  lean : LeanOptions25J
  deriving FromJson

/-- A `certify_request` body of version `v`, 2.4 or 2.5, as 2.6 states it: checked against its own
form (`Form.certifyRequest25`, so a `lean.budgets` is an unknown field, refused) and written with
`lean.budgets` `{}`: a request before 2.6 gives no module a budget of its own. -/
def upgradeRequest25 (v : Nat × Nat) (body : Json) : Except String Json := do
  (checkForm "certify_request" Form.certifyRequest25 body).mapError (s!"version {v.1}.{v.2}: " ++ ·)
  let r : RequestLeanOf ← (fromJson? body).mapError ("certify_request: " ++ ·)
  return body.setObjVal! "lean" ((toJson r.lean).setObjVal! "budgets" (Json.mkObj []))

/-- The version and the body of an envelope of kind `kind`, the body as its version writes it: the
envelope's shape checked (`Form.envelope`), then its schema, version and kind, decoded once. -/
def openEnvelopeAt (kind : String) (j : Json) : Except String ((Nat × Nat) × Json) := do
  checkForm "envelope" Form.envelope j
  let e : Envelope ← fromJson? j
  unless e.schema == schemaId do .error s!"not a {schemaId} document: schema {e.schema.quote}"
  let v ← parseVersion e.version
  unless readable e.kind v do
    .error s!"{schemaId} document version {v.1}.{v.2} is not readable at version {readVersionsText e.kind}"
  checkKind "envelope" e.kind
  unless e.kind == kind do .error s!"expected a {kind} document, got {e.kind}"
  return (v, e.body)

/-- The body of an envelope of kind `kind` (`openEnvelopeAt`), a `certify_request` before 2.6 as 2.6
states it (`upgradeRequest25`), and one of 2.6 checked against 2.6's form (`Form.certifyRequest26`: it
names no `creation_code`). An `asm_cert` is refused: its body is decoded once, in its version's
shape, by `Certify.Schema.openAsmCert`, never opened as JSON without its version. -/
def openEnvelope (kind : String) (j : Json) : Except String Json := do
  if kind == "asm_cert" then
    .error "an asm_cert is read by its version's typed reader (Certify.Schema.openAsmCert), not as JSON"
  let (v, body) ← openEnvelopeAt kind j
  if kind == "certify_request" && v.2 < 6 then return ← upgradeRequest25 v body
  -- A 2.6 request is 2.7's but for the kinds it may name: no `creation_code`, which 2.7 adds.
  if kind == "certify_request" && v.2 == 6 then
    (checkForm "certify_request" Form.certifyRequest26 body).mapError (s!"version {v.1}.{v.2}: " ++ ·)
  return body

/-- An envelope of kind `kind` around `body`, as a writer writes it. -/
def envelope (kind : String) (body : Json) : Json :=
  let v := writeVersion kind
  Json.mkObj [("schema", schemaId), ("version", s!"{v.1}.{v.2}"), ("kind", kind), ("body", body)]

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
    quoteJson s!"{(writeVersion kind).1}.{(writeVersion kind).2}" ++ ",\n  \"kind\": " ++ quoteJson kind ++ ",\n  \"body\": " ++
    canonical body 1 ++ "\n}\n"

/-- Writes a document (`documentText`). -/
def writeDocument (path : System.FilePath) (kind : String) (body : Json) : IO Unit :=
  IO.FS.writeFile path (documentText kind body)

/-- The document at `path`, parsed, after checking that its bytes have the SHA-256 `sha256` and are
UTF-8 with no key twice in an object. -/
def readCheckedJson (path : System.FilePath) (sha256 : String) : IO Json := do
  let bytes ← IO.FS.readBinFile path
  let got := Sha256.hexDigest bytes
  unless got == sha256 do
    throw <| IO.userError s!"{path}: SHA-256 {got}, the request names {sha256}"
  let some text := String.fromUTF8? bytes | throw <| IO.userError s!"{path}: not UTF-8"
  IO.ofExcept ((parseDocument text).mapError (s!"{path}: " ++ ·))

/-- Reads the file at `path` after checking that its bytes have the SHA-256 `sha256`, and opens
it as a document of kind `kind`: no key twice in an object, exactly this version, and, for a kind
with a form (`Form.ofKind?`), the whole body checked against it. An `asm_cert` is refused
(`openEnvelope`): `Certify.Schema.readAsmCertChecked` reads it. -/
def readChecked (path : System.FilePath) (kind sha256 : String) : IO Json := do
  let j ← readCheckedJson path sha256
  let body ← IO.ofExcept ((openEnvelope kind j).mapError (s!"{path}: " ++ ·))
  if let some f := Form.ofKind? kind then
    IO.ofExcept ((checkForm kind f body).mapError (s!"{path}: " ++ ·))
  return body

/-- A request decoded from its parsed document `j` (read from `path`, which errors name): the
envelope opened, the body checked against its form, then decoded once. -/
def decodeRequest (path : System.FilePath) (j : Json) : Except String CertifyRequest := do
  let body ← openEnvelope "certify_request" j
  (checkForm "certify_request" Form.certifyRequest body).mapError (s!"{path}: " ++ ·)
  fromJson? body

/-- A request read from `path`, with the directory its references are relative to. -/
def readRequest (path : System.FilePath) : IO (CertifyRequest × System.FilePath) := do
  let j ← IO.ofExcept ((parseDocument (← IO.FS.readFile path)).mapError (s!"{path}: " ++ ·))
  let req ← IO.ofExcept (decodeRequest path j)
  return (req, path.parent.getD ".")

/-- The request at `path`, read once: decoded from one read of its bytes (as `readRequest` decodes
it), with the directory its references are relative to and the SHA-256 of exactly those bytes, so
the digest a report gives the request is that of the request the part or check-final read, whatever
the file holds later (`runPart`, `check-final`). -/
def readRequestOnce (path : System.FilePath) : IO (CertifyRequest × System.FilePath × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw <| IO.userError s!"{path}: not UTF-8"
  let j ← IO.ofExcept ((parseDocument text).mapError (s!"{path}: " ++ ·))
  let body ← IO.ofExcept ((openEnvelope "certify_request" j).mapError (s!"{path}: " ++ ·))
  IO.ofExcept ((checkForm "certify_request" Form.certifyRequest body).mapError (s!"{path}: " ++ ·))
  let req ← IO.ofExcept ((fromJson? body : Except String CertifyRequest).mapError (s!"{path}: " ++ ·))
  return (req, path.parent.getD ".", Sha256.hexDigest bytes)

/-- What a document is about, as the structure a part decodes its body into gives it: the one
contract an `interface`, `source_facts`, `stage_manifest`, `schedule` or `stage` body names, or
the contracts a `spec_export` body exports. -/
inductive About where
  /-- The body names this contract (its `contract` field). -/
  | contract (name : String)
  /-- The body exports these contracts (a `spec_export`'s `contracts[].name`). -/
  | exports (names : Array String)
  /-- The structure does not keep what the body is about. -/
  | unknown

/-- What the decoded body of a document says it is about (`About`), so the document is bound to
the request on the body the part decoded, once (`CertifyRequest.decodeBound`). A structure a part
reads a `boundKinds` or `spec_export` document into declares it; any other structure keeps the
default, `unknown`, which binding refuses for those kinds, so a part never reads them unbound. -/
class AboutContract (α : Type) where
  about : α → About

instance (priority := low) AboutContract.unknownOf {α : Type} : AboutContract α := ⟨fun _ => .unknown⟩

/-- The kinds whose body names exactly the contract it is about (its top-level `contract`). -/
def boundKinds : List String := ["interface", "source_facts", "stage_manifest", "schedule", "stage", "creation_code"]

/-- Refuses a document read for the request `req` that is about another contract, from what its
decoded body says it is about (`about`): an `interface`, `source_facts`, `stage_manifest`,
`schedule`, `stage` or `creation_code` body names exactly the request's contract, and a `spec_export` exports it.
A body decoded into a structure that does not keep what it is about is refused for those kinds.
A part's declarations, witnesses and routes come only from documents about the contract it
certifies. -/
def CertifyRequest.bindDocument (req : CertifyRequest) (path : System.FilePath) (kind : String)
    (about : About) : Except String Unit := do
  let fail (what : String) : Except String Unit :=
    .error s!"{path}: the {kind} document {what}; the request certifies {req.contract.quote}"
  let unbound : Except String Unit :=
    .error (s!"{path}: the {kind} document is decoded into a structure without the contract it is " ++
      s!"about, so it is not bound to the request's contract {req.contract.quote}")
  if boundKinds.contains kind then
    match about with
    | .contract c => unless c == req.contract do fail s!"is about {c.quote}"
    | _ => unbound
  else if kind == "spec_export" then
    match about with
    | .exports cs => unless cs.contains req.contract do fail s!"exports {(cs.map (·.quote)).toList}"
    | _ => unbound

/-- A document's body read for the request `req` from `path`, decoded once into `α` and bound to
the request on that decoded body (`CertifyRequest.bindDocument`). -/
def CertifyRequest.decodeBound (α : Type) [FromJson α] [AboutContract α] (req : CertifyRequest)
    (path : System.FilePath) (kind : String) (body : Json) : Except String α := do
  let v : α ← (fromJson? body).mapError (s!"the request's {kind} document: " ++ ·)
  req.bindDocument path kind (AboutContract.about v)
  return v

/-- The one document of kind `kind` a request names, read and checked (its digest and its form),
decoded once into `α` and bound to the request's contract on that body
(`CertifyRequest.decodeBound`); `none` when it names none, an error when it names several. -/
def CertifyRequest.document? (α : Type) [FromJson α] [AboutContract α] (req : CertifyRequest)
    (dir : System.FilePath) (kind : String) : IO (Option α) := do
  match req.documents.filter (·.kind == kind) with
  | #[] => return none
  | #[d] =>
    let body ← readChecked (dir / d.path) kind d.sha256
    return some (← IO.ofExcept (req.decodeBound α (dir / d.path) kind body))
  | _ => throw <| IO.userError s!"the request names several {kind} documents"

end Certify.Schema
