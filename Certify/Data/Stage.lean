import Certify.Command
import Certify.Data.Json

/-!
# `#certify stage "<request>"`: the exported stages, bytecode and manifest

One module per artifact of `-Zemit-lean-stages`, at the path and with the constant it writes today
(`gen/<C>/Stage0.lean` ... `Mir<N>`, `Sched`, `Evm<N>`, `Bytecode`, `Manifest`), each holding its imports
and `#certify stage "<request>"`. The part learns which artifact from the module's last name
component, the file name the exporter gives it, and builds the constants from data:

- a stage (`Stage0`, `Mir<N>`, `Sched`, `Evm<N>`): the `stage_manifest` the request names (its SHA-256
  checked) lists the stage's document (`<file>.json`, relative to the manifest), its SHA-256, its
  definition's name, kind, index and pass; the document is read after its digest checks, must be
  that stage of that contract, and its program becomes `def <definition> : MIR.Lowered.Module` or
  `EVM.Program.Program` in the manifest's namespace;
- `Bytecode`: `bytecode` (the code before program data), `bytecodeHex`, and `dataStart` and `data`
  when there is program data, from the manifest's bytecode, whose SHA-256 is checked;
- `Manifest`: `<namespace>.Manifest`'s `sources`, `compiler`, `arguments`, `evmVersion`,
  `optimization`, `stages` (each stage's file name, definition, pass and document digest, then the
  bytecode's), `bytecodeHex`, `bytecodeSha256`, and `immutables` and `data` when there are any.

Every document is read and checked before any declaration is added, so a document with a wrong
digest or an unknown field adds nothing.
-/

namespace Certify.Data

open Lean Elab Command Meta Schema

/-! ## The `stage_manifest` document -/

structure StageEntry where
  file : String
  sha256 : String
  definition : String
  kind : String
  index : Nat
  pass : String
  passRun : Nat
  previous : Option String
  deriving Inhabited

structure ManifestSource where
  path : String
  sha256 : String
  deriving FromJson

structure Compiler where
  version : String
  commit : Option String
  treeClean : Bool
  binarySha256 : String
  profile : String

structure DataEntry where
  key : String
  offset : Nat
  size : Nat
  deriving FromJson

structure ImmutablePlaceholder where
  id : Nat
  start : Nat
  bytes : Nat
  deriving FromJson

structure Bytecode where
  hex : String
  sha256 : String
  codeEnd : Nat

/-- A `stage_manifest` document's body (the schema's `StageManifest`). -/
structure StageManifest where
  contract : String
  ns : String
  sources : List ManifestSource
  compiler : Compiler
  arguments : List String
  evmVersion : String
  optimization : String
  stages : List StageEntry
  bytecode : Bytecode
  data : List DataEntry
  immutables : List ImmutablePlaceholder
  /-- Import remappings, each `(context, prefix, path)`. -/
  remappings : List (String × String × String)
  /-- The SHA-256 of the source closure. -/
  sourceClosureSha256 : Option String

instance : AboutContract StageManifest := ⟨(.contract ·.contract)⟩

/-! The body as the schema writes it, field for field (`Schema.Form.stageManifest` checks its whole
shape first: every field, and no other), read by derived decoders. -/

/-- `manifest::StageEntry`. -/
structure StageEntryJ where
  file : String
  sha256 : String
  definition : String
  kind : String
  index : Nat
  pass : String
  pass_run : Nat
  previous : Option String
  deriving FromJson

/-- `manifest::Compiler`. -/
structure CompilerJ where
  version : String
  commit : Option String
  tree_clean : Bool
  binary_sha256 : String
  profile : String
  deriving FromJson

/-- `manifest::Bytecode`. -/
structure BytecodeJ where
  hex : String
  sha256 : String
  code_end : Nat
  deriving FromJson

/-- `manifest::Remapping`. -/
structure RemappingJ where
  context : String
  «prefix» : String
  path : String
  deriving FromJson

/-- `manifest::StageManifest`. -/
structure StageManifestJ where
  contract : String
  «namespace» : String
  sources : List ManifestSource
  compiler : CompilerJ
  arguments : List String
  evm_version : String
  optimization : String
  stages : List StageEntryJ
  bytecode : BytecodeJ
  data : List DataEntry
  immutables : List ImmutablePlaceholder
  remappings : List RemappingJ
  source_closure_sha256 : Option String
  deriving FromJson

def StageEntry.ofWire (e : StageEntryJ) : StageEntry :=
  { file := e.file, sha256 := e.sha256, definition := e.definition, kind := e.kind, index := e.index,
    pass := e.pass, passRun := e.pass_run, previous := e.previous }

instance : FromJson StageEntry := ⟨fun j => return StageEntry.ofWire (← fromJson? j)⟩

instance : ToJson StageEntry where
  toJson e := Json.mkObj [("file", e.file), ("sha256", e.sha256), ("definition", e.definition),
    ("kind", e.kind), ("index", e.index), ("pass", e.pass), ("pass_run", e.passRun), ("previous", toJson e.previous)]

instance : ToJson ManifestSource where
  toJson s := Json.mkObj [("path", s.path), ("sha256", s.sha256)]

instance : ToJson Compiler where
  toJson c := Json.mkObj [("version", c.version), ("commit", toJson c.commit), ("tree_clean", c.treeClean),
    ("binary_sha256", c.binarySha256), ("profile", c.profile)]

instance : ToJson DataEntry where
  toJson d := Json.mkObj [("key", d.key), ("offset", d.offset), ("size", d.size)]

instance : ToJson ImmutablePlaceholder where
  toJson i := Json.mkObj [("id", i.id), ("start", i.start), ("bytes", i.bytes)]

instance : ToJson Bytecode where
  toJson b := Json.mkObj [("hex", b.hex), ("sha256", b.sha256), ("code_end", b.codeEnd)]

/-- A `stage_manifest` body: its whole shape checked against its form, then decoded once. -/
instance : FromJson StageManifest where
  fromJson? j := do
    checkForm "stage_manifest" Form.stageManifest j
    let m : StageManifestJ ← (fromJson? j).mapError ("stage_manifest: " ++ ·)
    return { contract := m.contract, ns := m.«namespace», sources := m.sources,
             compiler := { version := m.compiler.version, commit := m.compiler.commit,
                           treeClean := m.compiler.tree_clean, binarySha256 := m.compiler.binary_sha256,
                           profile := m.compiler.profile },
             arguments := m.arguments, evmVersion := m.evm_version, optimization := m.optimization,
             stages := m.stages.map StageEntry.ofWire,
             bytecode := { hex := m.bytecode.hex, sha256 := m.bytecode.sha256, codeEnd := m.bytecode.code_end },
             data := m.data, immutables := m.immutables,
             remappings := m.remappings.map fun r => (r.context, r.«prefix», r.path),
             sourceClosureSha256 := m.source_closure_sha256 }

instance : ToJson StageManifest where
  toJson m := Json.mkObj [("contract", m.contract), ("namespace", m.ns), ("sources", toJson m.sources),
    ("compiler", toJson m.compiler), ("arguments", toJson m.arguments), ("evm_version", m.evmVersion),
    ("optimization", m.optimization), ("stages", toJson m.stages), ("bytecode", toJson m.bytecode),
    ("data", toJson m.data), ("immutables", toJson m.immutables),
    ("remappings", Json.arr (m.remappings.toArray.map fun (c, p, q) =>
      Json.mkObj [("context", c), ("prefix", p), ("path", q)])),
    ("source_closure_sha256", toJson m.sourceClosureSha256)]

/-! ## Names and bytes -/

/-- A dotted Lean name as the exporter writes it (`SolarTV.Export.run.«C-1»`): components separated
by dots, each an identifier or `«...»`. -/
def parseDotted (s : String) : Except String Name := do
  let mut n := Name.anonymous
  let mut cur : List Char := []
  let mut quoted := false
  for c in s.toList do
    if quoted then
      if c == '»' then quoted := false else cur := cur ++ [c]
    else if c == '«' then quoted := true
    else if c == '.' then
      if cur.isEmpty then throw s!"namespace {s.quote}: empty component"
      n := .str n (String.ofList cur); cur := []
    else cur := cur ++ [c]
  if quoted || cur.isEmpty then throw s!"namespace {s.quote}: malformed"
  return .str n (String.ofList cur)

/-- The bytes of lowercase hex, two digits each. -/
def bytesOfHex (s : String) : Except String ByteArray := do
  let cs := s.toList.toArray
  unless cs.size % 2 == 0 do throw "bytecode: odd hex length"
  let digit (c : Char) : Except String Nat :=
    if c.isDigit then .ok (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then .ok (c.toNat - 'a'.toNat + 10)
    else .error s!"bytecode: {c} is not lowercase hex"
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (UInt8.ofNat (16 * (← digit cs[2 * i]!) + (← digit cs[2 * i + 1]!)))
  return out

/-- The artifact a stage module's last name component names. -/
inductive Artifact where
  | stage (file : String)
  | bytecode
  | manifest

def numbered (pre s : String) : Bool :=
  s.startsWith pre && s.length > pre.length && (s.drop pre.length).toString.all Char.isDigit

def artifactOf (module : Name) : Except String Artifact := do
  let .str _ last := module | throw s!"module {module}: no artifact name"
  match last with
  | "Bytecode" => return .bytecode
  | "Manifest" => return .manifest
  | s =>
    if s == "Stage0" || s == "Sched" || numbered "Mir" s || numbered "Evm" s then return .stage s
    throw s!"module {module}: {last} is no artifact of -Zemit-lean-stages (Stage0, Mir<N>, Sched, Evm<N>, Bytecode, Manifest)"

/-- The definition, kind and index the exporter gives the stage file `file`. -/
def expectedOf (file : String) : String × String × Option Nat :=
  if file == "Stage0" then ("stage0", "mir", some 0)
  else if file == "Sched" then ("sched", "sched", some 0)
  else if file.startsWith "Mir" then ("mir" ++ (file.drop 3).toString, "mir", (file.drop 3).toString.toNat?)
  else ("evm" ++ (file.drop 3).toString, "evm", (file.drop 3).toString.toNat?)

/-! ## The part -/

/-- The stage `e` of the stage manifest `m`, whose stage files are relative to `mdir`, read once:
after its digest checks against the manifest's row (`readChecked`), decoded strictly into the stage
and the names beside its program (`StageRead`), and refused unless it is that stage of that
contract: the manifest's contract (which the request certifies:
`Schema.CertifyRequest.bindDocument`), the row's kind, index and pass. Every reader of a stage the
manifest lists reads it here, so a stage document about another contract, or another stage, is
refused before any route, declaration or witness is taken from it. -/
def readStage (m : StageManifest) (mdir : System.FilePath) (e : StageEntry) : IO StageRead := do
  let j ← readChecked (mdir / e.file) "stage" e.sha256
  let r ← IO.ofExcept ((fromJson? j : Except String StageRead).mapError (s!"{e.file}: " ++ ·))
  let s := r.stage
  unless s.contract == m.contract && s.program.kind == e.kind && s.index == e.index && s.pass == e.pass do
    throw <| IO.userError (s!"{e.file} is {s.program.kind} {s.index} after {s.pass} of {s.contract}; " ++
      s!"the manifest lists {e.kind} {e.index} after {e.pass} of {m.contract}")
  return r

/-- The `stage_manifest` the request names (its digest checked), and its directory. -/
def readStageManifest : PartM (StageManifest × System.FilePath) := do
  let c ← read
  let some m ← PartM.document? StageManifest "stage_manifest"
    | throwError "#certify stage: the request names no stage_manifest document"
  let some d := c.req.documents.find? (·.kind == "stage_manifest") | throwError "#certify stage: no stage_manifest"
  return (m, (c.dir / d.path).parent.getD c.dir)

/-- What the part adds: names, types, values and docstrings, computed before anything is added. -/
structure DataDecl where
  name : Name
  type : Expr
  value : Expr
  doc : String := ""

def nsOf (m : StageManifest) : PartM Name :=
  match parseDotted m.ns with
  | .ok n => pure n
  | .error e => throwError "#certify stage: {e}"

def stageDecls (m : StageManifest) (mdir : System.FilePath) (file : String) : PartM (Array DataDecl) := do
  let c ← read
  let ns ← nsOf m
  let some e := m.stages.find? (·.file == file ++ ".json")
    | throwError "#certify stage: the stage manifest lists no {file}.json"
  let (defn, kind, index) := expectedOf file
  unless e.definition == defn && e.kind == kind && some e.index == index do
    throwError "#certify stage: {file}.json is listed as {e.definition} ({e.kind} {e.index}), not {defn}"
  -- A stage the request names itself must be this one, with this digest.
  for d in c.req.documents.filter (·.kind == "stage") do
    if (System.FilePath.mk d.path).fileName == some e.file && d.sha256 != e.sha256 then
      throwError "#certify stage: the request names {d.path} with SHA-256 {d.sha256}, the stage manifest {e.sha256}"
  let s ← match ← (readStage m mdir e).toBaseIO with
    | .ok r => pure r.stage
    | .error err => throwError "#certify stage: {toString err}"
  let (type, value, doc) := match s.program with
    | .mir p => (mkConst ``SolarTV.MIR.Lowered.Module, toExpr p,
        if e.index == 0 then s!"The first lowered MIR module, after `{e.pass}` advanced the phase."
        else s!"The lowered MIR module after `{e.pass}`.")
    | .sched p => (mkConst ``SolarTV.EVM.Program.Program, toExpr p,
        "The runtime EVM IR as stack scheduling emits it.")
    | .evm p => (mkConst ``SolarTV.EVM.Program.Program, toExpr p, s!"The runtime EVM IR after `{e.pass}`.")
  PartM.probe "stage" (Json.mkObj [("file", e.file), ("sha256", e.sha256), ("definition", e.definition)])
  return #[{ name := ns ++ e.definition.toName, type, value, doc }]

def bytecodeDecls (m : StageManifest) : PartM (Array DataDecl) := do
  let ns ← nsOf m
  let bytes ← match bytesOfHex m.bytecode.hex with | .ok b => pure b | .error e => throwError "#certify stage: {e}"
  let got := Sha256.hexDigest bytes
  unless got == m.bytecode.sha256 do
    throwError "#certify stage: the bytecode's SHA-256 is {got}, the stage manifest names {m.bytecode.sha256}"
  unless m.bytecode.codeEnd ≤ bytes.size do
    throwError "#certify stage: code_end {m.bytecode.codeEnd} is past the bytecode's {bytes.size} bytes"
  let all := bytes.toList.map (·.toNat)
  let mut ds : Array DataDecl := #[
    { name := ns ++ `bytecode, type := toTypeExpr (List Nat), value := toExpr (all.take m.bytecode.codeEnd),
      doc := "The runtime bytecode, byte by byte." },
    { name := ns ++ `bytecodeHex, type := mkConst ``String, value := toExpr m.bytecode.hex,
      doc := "The runtime bytecode in hex, as `--emit=bin-runtime` prints it." }]
  if m.bytecode.codeEnd < bytes.size then
    ds := ds ++ #[
      { name := ns ++ `dataStart, type := mkConst ``Nat, value := toExpr m.bytecode.codeEnd,
        doc := "The program data after the code, such as the creation code of a contract it creates,\nwhich `bytecode` leaves out: its offset in the runtime code and its bytes." },
      { name := ns ++ `data, type := toTypeExpr (List Nat), value := toExpr (all.drop m.bytecode.codeEnd) }]
  return ds

def immLt (a b : ImmutablePlaceholder) : Bool :=
  a.start < b.start || (a.start == b.start && (a.id < b.id || (a.id == b.id && a.bytes < b.bytes)))

def immDoc : String := "The immutable placeholders, which a deployment links the bytecode at: each one's\nimmutable, the offset of its bytes and their count."

def dataDoc : String := "The program data after the code, as assembly placed it: each entry's key, its offset in the\nruntime code and its size, in the order of their offsets."

def manifestDecls (m : StageManifest) : PartM (Array DataDecl) := do
  let ns := (← nsOf m) ++ `Manifest
  let stem (f : String) : String := if f.endsWith ".json" then (f.dropEnd 5).toString else f
  let stages : List (String × String × String × String) :=
    m.stages.map (fun e => (stem e.file, e.definition, e.pass, e.sha256)) ++
      [("Bytecode", "bytecode", "assemble", m.bytecode.sha256)]
  let mut ds : Array DataDecl := #[
    { name := ns ++ `sources, type := toTypeExpr (List (String × String)),
      value := toExpr (m.sources.map fun s => (s.path, s.sha256)) },
    { name := ns ++ `compiler, type := mkConst ``String, value := toExpr m.compiler.version },
    { name := ns ++ `arguments, type := toTypeExpr (List String), value := toExpr m.arguments },
    { name := ns ++ `evmVersion, type := mkConst ``String, value := toExpr m.evmVersion },
    { name := ns ++ `optimization, type := mkConst ``String, value := toExpr m.optimization },
    { name := ns ++ `stages, type := toTypeExpr (List (String × String × String × String)), value := toExpr stages },
    { name := ns ++ `bytecodeHex, type := mkConst ``String, value := toExpr m.bytecode.hex },
    { name := ns ++ `bytecodeSha256, type := mkConst ``String, value := toExpr m.bytecode.sha256 }]
  unless m.immutables.isEmpty do
    let sorted := (m.immutables.toArray.qsort immLt).toList
    let v : List (Nat × Nat × Nat) := sorted.map fun i => (i.id, i.start, i.bytes)
    let d : DataDecl := { name := ns ++ `immutables, type := toTypeExpr (List (Nat × Nat × Nat)), value := toExpr v, doc := immDoc }
    ds := ds.push d
  unless m.data.isEmpty do
    let sorted := (m.data.toArray.qsort fun a b => a.offset < b.offset).toList
    let v : List (String × Nat × Nat) := sorted.map fun d => (d.key, d.offset, d.size)
    let d : DataDecl := { name := ns ++ `data, type := toTypeExpr (List (String × Nat × Nat)), value := toExpr v, doc := dataDoc }
    ds := ds.push d
  return ds

/-- Adds the declarations and records each as checked. -/
def addDataDecls (ds : Array DataDecl) : PartM Unit := do
  for d in ds do
    liftTermElabM <| addDataDef d.name d.type d.value (if d.doc.isEmpty then none else some d.doc)
    let ty ← liftTermElabM (ppExpr d.type)
    PartM.record { name := s!"{d.name}", status := .checked, statement := some s!"{ty}" }

/-- `certify_stage "<request>"`, and for tests `certify_stage "<request>" for "<artifact>"`, naming the
artifact instead of reading it from the module's name. -/
syntax (name := certifyStageCmd) "certify_stage " str (" for " str)? : command

@[command_elab certifyStageCmd]
def elabCertifyStage : CommandElab := fun stx => do
  let some path := stx[1].isStrLit? | throwError "certify_stage: expected the request's path"
  runPart "stage" path do
    let main := (← getEnv).mainModule
    let module := if stx[2].getNumArgs == 2 then Name.mkSimple ((stx[2][1].isStrLit?).getD "") else main
    let art ← match artifactOf module with | .ok a => pure a | .error e => throwError "#certify stage: {e}"
    let (m, mdir) ← readStageManifest
    let ds ← match art with
      | .stage file => stageDecls m mdir file
      | .bytecode => bytecodeDecls m
      | .manifest => manifestDecls m
    addDataDecls ds

macro_rules | `(#certify stage $r) => `(certify_stage $r)

end Certify.Data
