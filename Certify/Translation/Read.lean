import Certify.Translation.LinkLayout
import Certify.Frontend.Part
import Certify.Data.Documents
import Certify.Data.Stage
import Certify.Stages.AsmCert
import Certify.Stages.Cut.Infer
import Certify.Schema.CreationCode
import Certify.Translation.Install
import Certify.Translation.SpecInput

/-!
# Read the compiler's staged request as data

No generated code, no supplied theorem, no pass selected by a hint. Use the *same bytes*
for inspection and for the kernel. The caller supplies the digest of a fresh request
from the pinned exporter (including the pinned solc AST). Hashes protect that binding;
they are not proof of a rewrite, or of how the AST was produced.
-/

namespace Certify.Translation
open Lean Certify.Schema Certify.Frontend.Closure
open SolidCore.Solidity SolidCore.Refinement.Universal

/-- Proposed shortcuts only. Each row is rehashed by kernel reduction before a
table can be substituted in a proof. No table is part of the source semantics. -/
structure Signatures where
  selectors : List (String × Nat) := []
  topics : List (String × Nat) := []
  deriving Inhabited

/-- Pin the caller's own source before running the exporter. A closure digest
includes the files and remappings, but not the selection of the entry. -/
inductive Origin where
  | single (source : String)
  | closure (entry digest : String)
  deriving BEq

/-- Non-semantic annotations on one row. The loop proof builder only uses
them to suggest a correspondence. The machine proofs are about the actual rows. -/
structure Mark where
  names : Array String
  labels : Array Nat

/-- A well-formed input, not evidence. -/
structure Input where
  request : String
  source : String
  contract : String
  unit : SourceUnit
  interface : List (Nat × Nat)
  manifest : Data.StageManifest
  bytes : ByteArray
  path : SolidCore.Refinement.Universal.Path
  assembly : Assembly
  signatures : Signatures
  origin : Origin
  marks : List Mark
  schedule : Option Stages.Cut.Schedule
  documents : Array Schema.DocumentRef
  creation : Option CreationInput
  policy : Option Policy.Selection
  /-- The actual entry submitted to the AST binding check, not a second file read. -/
  fileBytes : ByteArray
  /-- When present, the manifest bytecode is a template; bytes is the deployed code. -/
  linking : Option Link.Plan := none

def sourceUnit (t : Frontend.Translation) : Except String SourceUnit := do
  return ⟨← t.items.mapM fun
    | .item item => pure item
    | .contract i => do
      let some c := t.contracts[i]? | throw s!"missing contract {i}"
      pure (.contract c)⟩

private def refuse {α : Type} (m : String) : IO α := throw (IO.userError m)

/-- Check request references before following them. The driver's private staging
directory must remain immutable for the run; it supplies the trusted request digest. -/
private def regular (dir : System.FilePath) (rel : String) : IO Unit := do
  unless plainPath rel && !rel.contains ':' && !rel.contains (Char.ofNat 0) do
    refuse s!"not a plain request path: {rel}"
  let mut p := dir
  for part in rel.splitOn "/" do
    p := p / part
    if (← p.symlinkMetadata).type == .symlink then refuse s!"symlink in {rel}"
  unless (← p.symlinkMetadata).type == .file do refuse s!"not a regular file: {rel}"

/-- A portable batch names its requests relative to the manifest, not
the working directory. A live driver can instead give absolute paths. -/
def relativeTo (manifest : System.FilePath) (file : String) : IO String := do
  if (file : System.FilePath).isAbsolute then return file
  let base := manifest.parent.getD "."
  regular base file
  return (base / file).toString

def pinSource (path : System.FilePath) : IO Origin := do
  if !(← path.isDir) then
    return .single (Sha256.hexDigest (← IO.FS.readBinFile path))
  regular path "closure.json"
  let text ← IO.FS.readFile (path / "closure.json")
  let l : Listing ← IO.ofExcept ((parseDocument text).bind fromJson?)
  discard <| IO.ofExcept ((checkListing l).mapError (·.message))
  for file in l.sources do regular path ("closure/" ++ file.path)
  discard <| IO.ofExcept ((← checkFiles (path / "closure") l).mapError (·.message))
  let digest := closureSha256 l
  unless digest == l.source_closure_sha256 do refuse "invalid import closure digest"
  return .closure ("closure/" ++ l.entry) digest

def readUnit (dir : System.FilePath) (req : CertifyRequest) :
    IO (SourceUnit × Option (String × List (String × String)) × ByteArray) := do
  let some ast ← req.document? SolcAstDoc dir "solc_ast" | refuse "missing solc_ast"
  let some ref := req.documents.find? (·.kind == "solc_ast") | refuse "missing solc_ast reference"
  if let some c := ast.closure then
    unless c.root == "closure" && req.source.path == s!"closure/{c.listing.entry}" do
      refuse "source closure root or entry mismatch"
    for src in c.listing.sources do regular dir (c.root ++ "/" ++ src.path)
  let file ← Frontend.readSourceBytes dir req
  discard <| IO.ofExcept ((Frontend.bindSource req ref ast file).mapError (·.message))
  let t ← IO.ofExcept ((← Frontend.translateRequest dir req ast "Translation.Input").mapError (·.message))
  return (← IO.ofExcept (sourceUnit t), t.closure, ← IO.ofExcept file)

/-- The ABI is a cross-check, never a way to pick a subset of the source functions. -/
def readInterface (dir : System.FilePath) (req : CertifyRequest) :
    IO (List (Nat × Nat) × Signatures × List (Nat × String)) := do
  let some doc ← req.document? Data.Doc.Interface dir "interface" | refuse "missing interface"
  let mut out := #[]
  for f in doc.functions do
    if f.inputs.any (fun x => (x.words.map (·.size)) != some 1) then
      refuse s!"unsupported ABI shape: {f.signature}"
    if out.any (fun row => row.1 == f.selector) then
      refuse s!"duplicate selector: {f.selector}"
    out := out.push (f.selector, f.inputs.size)
  return (out.toList, {
    selectors := doc.functions.toList.map fun f => (f.signature, f.selector)
    topics := doc.events.toList.filterMap fun e => e.topic.map fun t => (e.signature, t.val) },
    doc.immutables.toList.map (fun x => (x.id, x.name)))

/-- The decoded manifest must be one consecutive chain. In particular a valid digest
cannot make two copies of Sched or a link jumping over a numbered row well-formed. -/
def readPath (m : Data.StageManifest) (dir : System.FilePath) :
    IO (SolidCore.Refinement.Universal.Path × Stages.AsmTarget × List Mark) := do
  let mut first := none
  let mut last := none
  let mut mid := #[]
  let mut marks := #[]
  let mut prev := none
  let mut idx := 0
  for row in m.stages do
    let name ← if first.isNone then pure "Stage0"
      else if last.isSome then pure s!"Evm{idx}"
      else if row.kind == "sched" then pure "Sched"
      else pure s!"Mir{idx}"
    let (defn, kind, index) := Data.expectedOf name
    unless row.previous == prev && row.file == name ++ ".json" && row.definition == defn &&
        row.kind == kind && some row.index == index do
      refuse s!"stage chain: expected {name} after {prev}, got {row.file}"
    if name == "Stage0" && row.pass != "lower-evm-shaped" ||
        name == "Sched" && row.pass != "stack-schedule" then
      refuse s!"stage chain: unexpected pass {row.pass} at {name}"
    let doc ← Data.readStage m dir row
    marks := marks.push (⟨doc.names, doc.labels⟩ : Mark)
    match doc.stage.program with
    | .mir mir =>
      if first.isNone then first := some mir
      else mid := mid.push (Row.mir mir)
      idx := idx + 1
    | .sched evm | .evm evm =>
      if let some p := last then mid := mid.push (.evm p)
      last := some evm
      idx := row.index + 1
    prev := some row.file
  let some start := first | refuse "stage chain: missing initial MIR"
  let some finish := last | refuse "stage chain: missing schedule"
  let some row := m.stages.getLast? | refuse "empty stage chain"
  return (⟨start, mid.toList, finish⟩, ⟨row.file, row.sha256, m.bytecode.sha256⟩, marks.toList)

def readAssembly (dir : System.FilePath) (req : CertifyRequest) (target : Stages.AsmTarget) :
    IO Assembly := do
  let doc ← IO.ofExcept ((← Stages.asmCertOfRequest req dir (some target)).mapError (·.message))
  unless doc.route == .loop || doc.route == .known do
    refuse s!"unsupported assembly route: {doc.route.name}"
  unless doc.skipped.isEmpty && !doc.calls && !doc.creates && doc.ctxs.isNone && doc.frames.isNone do
    refuse "unsupported assembly assumptions"
  let c := doc.cert
  unless (doc.route == .known) == c.knowns.isSome do refuse "inconsistent known stack"
  let known := c.knowns.map (·.map (·.map (·.map (BitVec.ofNat 256))))
  return { cert := { offsets := c.offsets, needs := c.needs, top := c.top.getD Stages.dynTop
                     turned := c.turned, costs := c.costs, types := c.types, rets := c.rets
                     env := c.env, reads := c.reads }
           maxs := c.maxs, known }

/-- In an unoptimized program even a call to the next block can end in JUMP.
Propose retaining the jump if it precedes the successor's label. Do not interpret
this byte test as decoding: both the jump and its destination must pass the full
assembly checker. A valid ordinary layout always takes precedence.

If the local checker forgets a live word under an effect, try the
known-stack checker with *no* entry assumptions. This changes neither the
program nor the supplied block, label, height or gas data. Never erase an
explicit known-stack certificate to repair a failed premise. -/
def layout (a : Assembly) (p : SolarTV.EVM.Program.Program) (code : ByteArray) : Assembly := Id.run do
  let mut retained := #[]
  for block in p.blocks, b in [0:p.blocks.length] do
    if let some (.jump t) := block.getLast? then
      let next := a.cert.offset t
      if t == b + 1 && next > 0 && code.data[next - 1]? == some 0x56 then
        retained := retained.push b
  if a.check p code then return a
  let explicit := { a with retained := retained.toList }
  if a.known.isSome || (!retained.isEmpty && explicit.check p code) then return explicit
  let localFacts := { a with known := some [] }
  if localFacts.check p code then return localFacts
  if !retained.isEmpty then
    let kept := { explicit with known := some [] }
    if kept.check p code then return kept
  return explicit

/-- Reject an unauthenticated worker request before JSON decoding. The
digest is checked on the same bytes passed to the schema reader. -/
def pinnedRequest (request : System.FilePath) (expected : String) :
    IO (CertifyRequest × System.FilePath × String) := do
  let m ← request.symlinkMetadata
  unless m.type == .file && m.byteSize.toNat ≤ 4 * 1024 * 1024 do
    refuse "expected a regular request within the size limit"
  let j ← readCheckedJson request expected
  let req ← IO.ofExcept (decodeRequest request j)
  return (req, request.parent.getD ".", expected)

/-- Check the same manifest, stage links, source and exact runtime that the Rust driver
froze. In particular, no metadata suffix is silently lopped off the input to assembly. -/
def read (request : System.FilePath) (expected : String) : IO Input := do
  let (req, dir, digest) ← pinnedRequest request expected
  unless req.tier == .compiled &&
      req.negative.isNone && req.succeedsWitness.isNone do
    refuse "expected an unconditional compiled request"
  let mut schedule := none
  let mut policy := none
  regular dir req.source.path
  for doc in req.documents do
    regular dir doc.path
    match doc.kind with
    | "spec_export" =>
      if policy.isSome then refuse "duplicate policy"
      let j ← readChecked (dir / doc.path) doc.kind doc.sha256
      policy := some (doc.sha256, j)
    | "source_facts" | "pins" =>
      discard <| readChecked (dir / doc.path) doc.kind doc.sha256
    | "schedule" =>
      if schedule.isSome then refuse "duplicate schedule"
      let j ← readChecked (dir / doc.path) doc.kind doc.sha256
      let proposed ← IO.ofExcept (Stages.Cut.Schedule.ofJson j)
      unless proposed.contract == req.contract do refuse "schedule contract mismatch"
      schedule := some proposed
    | "interface" | "stage_manifest" | "asm_cert" | "solc_ast" | "creation_code" => pure ()
    | _ => refuse s!"unsupported document: {doc.kind}"
  let init ← req.creationCode? dir
  if init.isNone && !req.constructorArgs.isEmpty then refuse "constructor arguments without creation code"
  let creation := init.map fun v =>
    ({ init := v.init, words := req.constructorArgs.toList.map (·.val.toNat) } : CreationInput)
  let some m ← req.document? Data.StageManifest dir "stage_manifest" | refuse "missing manifest"
  let some ref := req.documents.find? (·.kind == "stage_manifest") | refuse "missing manifest reference"
  unless m.arguments.filter (· == "--emit=bin") ==
      (if init.isSome then ["--emit=bin"] else []) do
    refuse "creation code does not match requested outputs"
  unless m.evmVersion == "osaka" do refuse "expected Osaka runtime"
  unless m.data.isEmpty do refuse "unsupported program data"
  let bytes ← IO.ofExcept (Data.bytesOfHex m.bytecode.hex)
  unless !bytes.isEmpty && m.bytecode.codeEnd == bytes.size && Sha256.hexDigest bytes == m.bytecode.sha256 do
    refuse "bytecode: expected nonempty, entire runtime matching digest"
  let property ← policy.mapM fun (sha, body) => do
    let imports := req.sourceClosureSha256.map fun digest => (req.source.path, digest)
    let bundle ← IO.ofExcept (Policy.select body req.contract req.source.sha256 m.bytecode.sha256 imports)
    let some abi ← req.document? Policy.Wire.Interface dir "interface" | refuse "missing interface"
    IO.ofExcept (Policy.Wire.validate abi bundle)
    if bundle.spec.ctor.isSome && creation.isNone then
      refuse "policy: constructor clauses require the creation code and arguments"
    return ({ digest := sha, bundle } : Policy.Selection)
  let (unit, closure, fileBytes) ← readUnit dir req
  let listing : Listing := ⟨req.source.path, m.sources.toArray.map (fun s => ⟨s.path, s.sha256⟩),
    m.remappings.toArray.map (fun (c, p, q) => ⟨c, p, q⟩), ""⟩
  unless m.sourceClosureSha256 == some (closureSha256 listing) do
    refuse "manifest: invalid source closure digest"
  unless req.sourceClosureSha256 == closure.map Prod.fst do refuse "request: source closure mismatch"
  let sources := m.sources.map fun s => (s.path, s.sha256)
  match closure with
  | none =>
    unless sources == [(s!"Certified/{req.name}/{req.source.path}", req.source.sha256)] do
      refuse "manifest: source mismatch"
  | some (digest, files) =>
    unless m.sourceClosureSha256 == some digest && sources.length == files.length &&
        files.all sources.contains do
      refuse "manifest: source files mismatch"
  let (interface, signatures, bindings) ← readInterface dir req
  let mdir := (dir / ref.path).parent.getD dir
  for row in m.stages do regular mdir row.file
  let (path, target, marks) ← readPath m mdir
  let assembly ← readAssembly dir req target
  let (bytes, checkedLayout, linking) ←
    if bindings.isEmpty && m.immutables.isEmpty then
      pure (bytes, layout assembly path.last bytes, none)
    else do
      -- Check the deployed code, never the compiler's zero-filled template.
      -- These evaluations are proposals. Link.sound requires both executions
      -- and all relocations to check again in the kernel.
      let some x := creation | refuse "immutable reads require explicit creation arguments"
      if property.isSome then refuse "linked runtime: policy checks are unsupported"
      let .ok c := TypeCheck.CheckedInput.contract unit req.contract | refuse "source type check"
      unless x.canonical c do refuse "creation: argument count or encoding"
      let some (.returned d _) := x.source c | refuse "creation: source constructor did not return"
      let l : Link.Plan := ⟨bytes.data.toList.map UInt8.toNat, bindings,
        m.immutables.map fun p => (p.id, p.start, p.bytes)⟩
      let some ws := l.words path c.core.immutableFields d
        | refuse "link: missing or unsupported immutable binding"
      let some (runtime, _, _, _) :=
          Verify.Lifecycle.Creation.run x.bytes CreationInput.fuel Verify.Lifecycle.Creation.initCfg
        | refuse "creation: unsupported or failed init code"
      pure (runtime, layout assembly (Link.path (Link.values ws) path).last runtime, some l)
  let origin := match req.sourceClosureSha256 with
    | some sha => Origin.closure req.source.path sha
    | none => Origin.single req.source.sha256
  return ⟨digest, req.source.sha256, req.contract, unit, interface, m, bytes, path,
    checkedLayout, signatures, origin, marks, schedule, req.documents, creation, property, fileBytes, linking⟩

end Certify.Translation
