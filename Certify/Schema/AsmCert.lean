import Lean.Data.Json
import Certify.Schema.Document

/-! # The `asm_cert` document, typed per version

An `asm_cert` body is decoded once, in the shape its own version writes, into that version's
structure: `AsmCertJ24` for 2.0 to 2.4 (solar's `cert::v2_4::AsmCert`, without `mem`) and `AsmCertJ`
for 2.5 and 2.6 (`cert::AsmCert`, which 2.6 keeps). The 2.4 value is then upgraded to the current
one (`AsmCertJ24.upgrade`, solar's `cert::v2_4::upgrade`): refused with why when it names a route
2.5 adds, else stated with `mem` none. Each reader selects a certificate by the route of that one
typed value; nothing reads an `asm_cert` body as JSON again, or decodes a projection of it.

`openAsmCert` opens a parsed document (its envelope as `Certify.Schema.openEnvelopeAt` checks it,
then its version's body) and `readAsmCertChecked` reads a file a request names, after its SHA-256
checks. `Certify.Schema.openEnvelope` refuses the kind `asm_cert`, so every other reader of
documents (`readChecked`, a part's `PartM.documents`) refuses one rather than read it without its
version. The structures live here, beside the schema, so that the readers that only select a
certificate (the module plan, the statement) need not import the assembly checkers.

A certificate is accepted only for the stage and bytecode it names (`AsmTarget`): its `stage`, its
`stage_sha256` and its `bytecode_sha256` must be the stage document's file and digest and the
bytecode's digest of what it is used for (`AsmCertJ.checkTarget`), else it is refused with the class
`asm_target` (`asmTargetKind`). Every version an `asm_cert` is read at (2.0 to 2.6) requires the
three fields (`Form.asmCertFields24`, `Form.asmCert`: the digests 64 lowercase hex digits), so
missing metadata is refused by the form, and an empty `stage` by `checkTarget`. A request's
certificates are bound when they are read (`CertifyRequest.asmCerts`): to the target its caller
knows, or else to the request's own `stage_manifest` (`CertifyRequest.asmTarget`: its last checked
stage, the last EVM IR stage or, on a schedule-only manifest, the schedule, whose document is the one
the assembly checkers' program is, and its bytecode). A command on an export reads the row of its
program from the export's `Manifest.stages`, each row typed (`ManifestRow`) and the row selected by
the program's full name (`selectManifestRow`), never by its last component. -/

namespace Certify.Stages

open Lean

/-- `cert::Cert`, the assembly checker's certificate, as the schema writes it. -/
structure AsmCertCert where
  offsets : List Nat
  needs : List Nat
  top : String
  turned : List Nat
  costs : List Nat
  types : List (List (Option Bool))
  rets : List Nat
  env : Bool
  reads : Bool
  calls : Bool
  creates : Bool
  deriving FromJson, ToJson, Inhabited

/-- One calling context of a block (`cert::Ctx`). -/
structure CtxJ where
  need : Nat
  max : Nat
  types : List (Option Bool)
  labs : List (Option (List Nat))
  succ : List (Nat × Nat)
  rets : List Nat
  deriving FromJson, ToJson, Inhabited

/-- `AssembleRec.Frames`: the recursive function's blocks, and each call site's return label with
the types of the words it keeps below the callee and where its caller's own label is among them.
Each call is Lean's `Nat × List (Option Bool) × Option Nat`, which is
`Nat × (List (Option Bool) × Option Nat)`: the schema writes it `[ret, [keep, pos]]`. -/
structure FramesJ where
  blocks : List Nat
  calls : List (Nat × List (Option Bool) × Option Nat)
  deriving ToJson, FromJson, Inhabited

end Certify.Stages

namespace Certify.Stages.MemBound

open Lean

/-- `cert::MemFuel` as the schema writes it. -/
structure MemFuelDoc where
  entry : String
  body : String
  exit : String
  deriving FromJson, ToJson, Repr, DecidableEq

/-- `cert::MemBound` as the schema writes it, field for field. -/
structure MemBoundDoc where
  slots : List String
  decode : String
  base : String
  per_word : String
  blocks : List Nat
  fuel : MemFuelDoc
  deriving FromJson, ToJson, Repr, DecidableEq

end Certify.Stages.MemBound

namespace Certify.Stages

open Lean

/-- An `asm_cert` body of 2.0 to 2.4 as those versions write it (`cert::v2_4::AsmCert`), field for
field: 2.5's without `mem`. -/
structure AsmCertJ24 where
  stage : String
  stage_sha256 : String
  bytecode_sha256 : String
  route : String
  cert : AsmCertCert
  maxs : List Nat
  knowns : Option (List (List (Option String)))
  ctxs : Option (List (List CtxJ))
  frames : Option FramesJ
  skipped : List Nat
  gas_bound : Option String
  deriving FromJson, ToJson

/-- An `asm_cert` document's body as the schema writes it (`cert::AsmCert`, 2.5 and 2.6), field for
field: the current version, which every read states. -/
structure AsmCertJ where
  stage : String
  stage_sha256 : String
  bytecode_sha256 : String
  route : String
  cert : AsmCertCert
  maxs : List Nat
  knowns : Option (List (List (Option String)))
  ctxs : Option (List (List CtxJ))
  frames : Option FramesJ
  skipped : List Nat
  gas_bound : Option String
  mem : Option MemBound.MemBoundDoc
  deriving FromJson, ToJson

/-- The stage and bytecode an `asm_cert` is used for: the stage document's file as the stage manifest
lists it (`Evm7.json`), that row's SHA-256 (the stage document's: `Certify.Data.readStage` reads the
document only after its bytes have it) and the SHA-256 of the runtime bytecode the checkers read. -/
structure AsmTarget where
  stage : String
  stageSha256 : String
  bytecodeSha256 : String
  deriving Repr, BEq, Inhabited

/-- The refusal class of a certificate that does not name the stage and bytecode it is used for:
the `kind` of its refusal record. -/
def asmTargetKind : String := "asm_target"

/-- Why the certificate `d` is not one for the target `t`, every reason: it names no stage, or
another stage, or another stage digest, or another bytecode digest. -/
def AsmCertJ.targetWhy (d : AsmCertJ) (t : AsmTarget) : List String := Id.run do
  let mut why : List String := []
  if d.stage.isEmpty then why := why ++ ["the asm_cert names no stage"]
  else if d.stage != t.stage then
    why := why ++ [s!"the asm_cert is for the stage {d.stage.quote}, but it is used for the stage {t.stage.quote}"]
  if d.stage_sha256 != t.stageSha256 then
    why := why ++ [s!"the asm_cert names the stage digest {d.stage_sha256}, but the stage {t.stage.quote} it is used for has the digest {t.stageSha256}"]
  if d.bytecode_sha256 != t.bytecodeSha256 then
    why := why ++ [s!"the asm_cert names the bytecode digest {d.bytecode_sha256}, but the bytecode it is used for has the digest {t.bytecodeSha256}"]
  return why

/-- Refuses the certificate `d` unless it names the target `t` (`AsmCertJ.targetWhy`), with every
reason, the message starting with the class `asm_target`. -/
def AsmCertJ.checkTarget (d : AsmCertJ) (t : AsmTarget) : Except String Unit := do
  let why := d.targetWhy t
  unless why.isEmpty do
    .error s!"{asmTargetKind}: the asm_cert is not for the stage and bytecode it is used for: {"; ".intercalate why}"

/-- A row of an export's `Manifest.stages` (`(file stem, definition, pass, SHA-256)`), typed: the
definition is the name of the stage's constant in the export's namespace. -/
structure ManifestRow where
  stem : String
  definition : Name
  pass : String
  sha256 : String
  deriving BEq, Repr

/-- The row `r`, typed: its definition read as the name it declares (`String.toName`), refused unless
that name is not anonymous and prints back as exactly the row's text, so that no text is read as a
name it only starts with or that drops part of it. -/
def ManifestRow.ofTuple (r : String × String × String × String) : Except String ManifestRow := do
  let (stem, d, pass, sha256) := r
  let n := d.toName
  if n.isAnonymous || n.toString != d then
    .error s!"the row {stem.quote} has the definition {d.quote}, which is not exactly a name"
  return { stem, definition := n, pass, sha256 }

/-- The stage document a row names: its stem's `.json` file. -/
def ManifestRow.file (r : ManifestRow) : String :=
  if r.stem.endsWith ".json" then r.stem else r.stem ++ ".json"

/-- The row of `rows` for the program `prog` of the export `gen`: the one row whose definition, in
the export's namespace, is `prog` (`gen ++ definition == prog`, names compared component by
component, never by their last component or their text). Refused when no row is, when several are,
and when another row names the same stage document, which a certificate's `stage` could not tell
apart. -/
def selectManifestRow (rows : List ManifestRow) (gen prog : Name) : Except String ManifestRow := do
  match rows.filter (gen ++ ·.definition == prog) with
  | [r] =>
    let same := rows.filter (·.file == r.file)
    unless same.length == 1 do
      .error s!"the stage document {r.file.quote} of {prog} is listed by {same.length} rows"
    return r
  | [] => .error s!"no row is the stage {prog}"
  | rs => .error s!"{rs.length} rows are the stage {prog}"

end Certify.Stages

namespace Certify.Schema

open Lean Certify.Stages

/-- The refusal record (`{"ok": false, "kind": "asm_target", "message": ..}`) of a certificate that is
not for its target, as the text of an error: what a part's report reads its class from
(`Certify.refusalKind?`). -/
def asmTargetRefusal (message : String) : String :=
  (Json.mkObj [("ok", false), ("kind", asmTargetKind), ("message", message)]).compress

/-- Refuses with the class `asm_target` (`asmTargetRefusal`), for the reason `m`. -/
def refuseAsmTarget {α : Type} (m : String) : IO α :=
  throw (IO.userError (asmTargetRefusal s!"{asmTargetKind}: {m}"))

/-- The bytes of lowercase hex, two digits each; `none` for anything else. -/
def hexBytes? (s : String) : Option ByteArray := do
  let cs := s.toList.toArray
  unless cs.size % 2 == 0 do none
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else none
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (UInt8.ofNat (16 * (← digit cs[2 * i]!) + (← digit cs[2 * i + 1]!)))
  return out

/-- `manifest::StageEntry` as the binding of a certificate reads it: the stage document's file, its
SHA-256 and the stage's kind. -/
structure AsmStageRowJ where
  file : String
  sha256 : String
  kind : String
  deriving FromJson

/-- `manifest::Bytecode` as the binding of a certificate reads it: the runtime bytecode in hex and
its SHA-256. -/
structure AsmBytecodeJ where
  hex : String
  sha256 : String
  deriving FromJson

/-- The fields of a `stage_manifest` body that say what a certificate is for: its contract, its
stages and its bytecode. Its reader (`CertifyRequest.document?`) checks its digest and the whole body
against `Form.stageManifest` first, and binds its contract to the request's. -/
structure AsmManifestJ where
  contract : String
  stages : List AsmStageRowJ
  bytecode : AsmBytecodeJ
  deriving FromJson

instance : AboutContract AsmManifestJ := ⟨(.contract ·.contract)⟩

/-- The stage the assembly checkers read, of a `stage_manifest`'s stages: its last checked stage, the
one the bytecode is assembled from. That is the last EVM IR stage (kind `evm`) when it lists one, else
(a schedule-only manifest, whose EVM IR passes ran none) the schedule (kind `sched`); a manifest
listing neither has no such stage. -/
def asmStageRow? (stages : List AsmStageRowJ) : Option AsmStageRowJ :=
  (stages.reverse.find? (·.kind == "evm")).orElse fun _ => stages.reverse.find? (·.kind == "sched")

/-- The stage and bytecode the `asm_cert` documents of the request `req` (its references relative to
`dir`) are for: the last checked stage its `stage_manifest` lists (`asmStageRow?`: the last EVM IR
stage, or the schedule of a schedule-only manifest; the program the assembly checkers read, the one
the bytecode is assembled from), whose document's bytes must have the digest the row names, and the
manifest's bytecode, whose bytes must have the digest it names. A request without a
`stage_manifest` names nothing a certificate could be bound to, and is refused. Every refusal is an
`asm_target` record (`asmTargetRefusal`). -/
def CertifyRequest.asmTarget (req : CertifyRequest) (dir : System.FilePath) : IO AsmTarget := do
  let some m ← req.document? AsmManifestJ dir "stage_manifest"
    | refuseAsmTarget "the request names asm_cert documents and no stage_manifest: nothing names the stage and bytecode they are for"
  let some mref := req.documents.find? (·.kind == "stage_manifest")
    | refuseAsmTarget "the request's stage_manifest has no reference"
  let mdir := (dir / mref.path).parent.getD dir
  let some row := asmStageRow? m.stages
    | refuseAsmTarget "the stage_manifest lists no EVM IR stage or schedule for an asm_cert to be for"
  let bytes ← match ← (IO.FS.readBinFile (mdir / row.file)).toBaseIO with
    | .ok b => pure b
    | .error e => refuseAsmTarget s!"the stage document {row.file} the stage_manifest lists is unreadable: {e}"
  let got := Sha256.hexDigest bytes
  unless got == row.sha256 do
    refuseAsmTarget s!"the stage document {row.file} has the digest {got}, the stage_manifest lists {row.sha256}"
  let some code := hexBytes? m.bytecode.hex | refuseAsmTarget "the stage_manifest's bytecode is not lowercase hex"
  let codeSha := Sha256.hexDigest code
  unless codeSha == m.bytecode.sha256 do
    refuseAsmTarget s!"the stage_manifest's bytecode has the digest {codeSha}, the stage_manifest names {m.bytecode.sha256}"
  return { stage := row.file, stageSha256 := row.sha256, bytecodeSha256 := m.bytecode.sha256 }

/-- A 2.0 to 2.4 body (version `v`) as 2.5 states it (`cert::v2_4::upgrade`): refused with why when
it names a route 2.5 adds, else every field kept and `mem` none. -/
def _root_.Certify.Stages.AsmCertJ24.upgrade (v : Nat × Nat) (d : Certify.Stages.AsmCertJ24) :
    Except String Certify.Stages.AsmCertJ := do
  if Certify.Schema.Form.asmRoutes25.contains d.route then
    .error s!"a version {v.1}.{v.2} asm_cert has the route {d.route}, which version 2.5 adds"
  return { stage := d.stage, stage_sha256 := d.stage_sha256, bytecode_sha256 := d.bytecode_sha256,
           route := d.route, cert := d.cert, maxs := d.maxs, knowns := d.knowns, ctxs := d.ctxs,
           frames := d.frames, skipped := d.skipped, gas_bound := d.gas_bound, mem := none }

/-- The body of an `asm_cert` of version `v`, decoded once in its version's shape: at 2.0 to 2.4
checked against `Form.asmCert24` (so a `mem`, null or a bound, is an unknown field), decoded into
`AsmCertJ24` and upgraded (`AsmCertJ24.upgrade`); at 2.5 and 2.6 checked against `Form.asmCert`
and decoded into `AsmCertJ`. The form checks every field and no other, each integer at its width,
so the derived decoder, which alone would skip an unknown field, reads the whole body. -/
def decodeAsmCertAt (v : Nat × Nat) (body : Json) : Except String AsmCertJ := do
  if v.2 < 5 then
    checkForm "asm_cert" Form.asmCert24 body
    let d : AsmCertJ24 ← (fromJson? body).mapError ("asm_cert: " ++ ·)
    d.upgrade v
  else
    checkForm "asm_cert" Form.asmCert body
    (fromJson? body).mapError ("asm_cert: " ++ ·)

/-- The `asm_cert` of a parsed document: its envelope checked (`openEnvelopeAt`: the schema, a
version an `asm_cert` is read at, the kind), then its body decoded once at that version
(`decodeAsmCertAt`). -/
def openAsmCert (j : Json) : Except String AsmCertJ := do
  let (v, body) ← openEnvelopeAt "asm_cert" j
  decodeAsmCertAt v body

/-- How many `asm_cert` documents this process has read from their bytes (`noteAsmCertRead`): what
a test counts to see that each document a reader selects from is read once. -/
initialize asmCertReads : IO.Ref Nat ← IO.mkRef 0

/-- Counts one `asm_cert` document read from its bytes. -/
def noteAsmCertRead : IO Unit := asmCertReads.modify (· + 1)

/-- The `asm_cert` document at `path`, which a request names with the SHA-256 `sha256`: its bytes
read once and checked against the digest, parsed (no key twice) and opened (`openAsmCert`). -/
def readAsmCertChecked (path : System.FilePath) (sha256 : String) : IO AsmCertJ := do
  let j ← readCheckedJson path sha256
  noteAsmCertRead
  IO.ofExcept ((openAsmCert j).mapError (s!"{path}: " ++ ·))

/-- Every `asm_cert` document the request `req` names (its references relative to `dir`), in the
request's order, each read once (`readAsmCertChecked`) and typed, with its reference, and each bound
to the stage and bytecode it is used for (`AsmCertJ.checkTarget`): `target?` when the caller knows
them (a command on an export), else the request's own (`CertifyRequest.asmTarget`). A certificate for
another stage, stage digest or bytecode is refused with the class `asm_target`. A request naming no
`asm_cert` gives none, and reads nothing. -/
def CertifyRequest.asmCerts (req : CertifyRequest) (dir : System.FilePath)
    (target? : Option AsmTarget := none) : IO (Array (DocumentRef × AsmCertJ)) := do
  let refs := req.documents.filter (·.kind == "asm_cert")
  if refs.isEmpty then return #[]
  let t ← match target? with
    | some t => pure t
    | none => req.asmTarget dir
  refs.mapM fun d => do
    let a ← readAsmCertChecked (dir / d.path) d.sha256
    if let .error e := a.checkTarget t then
      throw (IO.userError (asmTargetRefusal s!"{d.path}: {e}"))
    return (d, a)

end Certify.Schema
