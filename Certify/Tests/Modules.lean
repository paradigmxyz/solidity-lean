import Certify.Modules
import Certify.Data.Stage

/-! Tests of `lake exe certify modules` (Certify/Modules.lean) on the schema fixtures
(Certify/Tests/Data/fixtures: `stage_manifest.json`, `interface.json`, `spec_export.json`, the
schema crate's fixtures; the requests and edited manifests are written as the schema's writer
writes them, `documentText`, each manifest beside a loop-free stage document for every stage it
lists, which the plan reads): the plan of a generic run, of the cut-point route, of the loop route
and of refused requests, and the command's files and its report (probe `modules` a list of module
names, probe `plan` each module's part and path, exactly those fields) in a scratch project (a
`lakefile.lean` and `Certified/<name>/` under `.lake/certify-tests`): with the request in
`Certified/<name>/`, with it under the package's `.lake` (as the driver keeps it,
`.lake/certify-runs/<name>`; also with a `.lake` that resolves outside the package), and refused
outside the package. -/

open Lean Certify.Schema Certify.Modules Certify.Data

namespace Certify.Tests.Modules

def fixtures : System.FilePath := "Certify/Tests/Data/fixtures"

/-- A request body for the run `entry_f4f02513` (contract `Entry`) with `extra` fields. -/
def reqBody (docs : Array Json) (extra : List (String × Json) := []) : Json :=
  let base : List (String × Json) := [("name", "entry_f4f02513"), ("contract", "Entry"),
    ("module", "Certified.entry_f4f02513"), ("tier", "certified"),
    ("source", Json.mkObj [("path", "entry_f4f02513.sol"), ("sha256", String.ofList (List.replicate 64 'f'))]),
    ("documents", Json.arr docs), ("constructor_args", Json.arr #[]),
    ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (2000000 : Nat)), ("max_rec_depth", Json.null)]),
    ("report", "lean_report.json"),
    ("routes", Json.arr #[Json.mkObj [("function", "Entry.echo"), ("selector", (2404511224 : Nat)), ("route", "generic")]]),
    ("any_caller", true), ("succeeds_witness", Json.null), ("constructor_widths", Json.arr #[]),
    ("negative", Json.null), ("source_closure_sha256", Json.null)]
  Json.mkObj (base.filter (fun (k, _) => !extra.any (·.1 == k)) ++ extra)

def reqOf (j : Json) : CertifyRequest :=
  match (fromJson? j : Except String CertifyRequest) with
  | .ok r => r
  | .error e => panic! e

def inputs0 : Inputs :=
  { genDir := ["gen", "Entry"], stages := #["Stage0", "Mir1", "Sched", "Evm1", "Evm2"],
    specExport := true, specFns := #["Entry.echo"] }

/-- A loop route request (one `while` function), for the checks before the loop route's own. -/
def loopReq0 : CertifyRequest := reqOf (reqBody #[] [("contract", "Horn"), ("any_caller", false),
  ("routes", Json.arr #[
    Json.mkObj [("function", "Horn.ok_transfer"), ("selector", (1 : Nat)), ("route", Json.mkObj [("while", Json.mkObj [("loop", (0 : Nat))])])]])])

def showPlan (r : Except String (Array Planned)) : IO Unit :=
  match r with
  | .ok ps => for p in ps do IO.println s!"{p.module} {p.part}"
  | .error e => IO.println s!"refused: {e}"

/-- info: entry_f4f02513.Source source
entry_f4f02513.gen.Entry.Stage0 stage
entry_f4f02513.gen.Entry.Mir1 stage
entry_f4f02513.gen.Entry.Sched stage
entry_f4f02513.gen.Entry.Evm1 stage
entry_f4f02513.gen.Entry.Evm2 stage
entry_f4f02513.gen.Entry.Bytecode stage
entry_f4f02513.gen.Entry.Manifest stage
entry_f4f02513.gen.Entry.Spec spec
entry_f4f02513.Lowering lowering
entry_f4f02513.Proofs.Runs.Stage0 run_stage0
entry_f4f02513.Proofs.Runs.Mir1 run_mir1
entry_f4f02513.Proofs.Runs.Sched run_sched
entry_f4f02513.Proofs.Runs.Evm1 run_evm1
entry_f4f02513.Proofs.Runs.Evm2 run_evm2
entry_f4f02513.Proofs.Stages stages
entry_f4f02513.Proofs.Assembly assembly
entry_f4f02513.SpecConnect spec_connect
entry_f4f02513.CtxGas ctxgas
entry_f4f02513.Shape shape
entry_f4f02513.AnyCaller any_caller
entry_f4f02513.Statement statement
entry_f4f02513.Satisfiable satisfiable
entry_f4f02513.Companion companion
entry_f4f02513.Final final
-/
#guard_msgs in #eval showPlan (plan (reqOf (reqBody #[])) { inputs0 with mayBeAny := true, anyCaller := true })

-- The caller route is the decision's, not the request's: a request with `any_caller` plans no
-- `CtxGas` or `AnyCaller` when the decision is the fixed caller; a run that may be every caller
-- gives its Lowering the final EVM IR and the bytecode, and its Statement the final EVM IR.
#guard match plan (reqOf (reqBody #[])) { inputs0 with mayBeAny := true } with
  | .ok ps => !ps.any (·.part == "any_caller") && !ps.any (·.part == "ctxgas") &&
      (ps.find? (·.part == "lowering")).map (·.imports) == some #["Certify.Data.Lowering", "entry_f4f02513.Source",
        "entry_f4f02513.gen.Entry.Stage0", "entry_f4f02513.gen.Entry.Evm2", "entry_f4f02513.gen.Entry.Bytecode"] &&
      ((ps.find? (·.part == "statement")).map (·.imports.contains "entry_f4f02513.gen.Entry.Evm2")) == some true &&
      (ps.find? (·.part == "final")).map (·.imports) == some #["Certify.Statement.Command",
        "entry_f4f02513.Statement", "entry_f4f02513.Shape", "entry_f4f02513.Companion"]
  | .error _ => false

-- A run that cannot be every caller: no route is evaluated; a request that asks for every caller
-- is refused, one that does not takes the fixed caller.
#guard (mayBeAny (reqOf (reqBody #[] [("tier", "compiled")])) none none) == false
#guard (mayBeAny (reqOf (reqBody #[] [("constructor_widths", Json.arr #[(8 : Nat)])])) none none) == false
#guard mayBeAny (reqOf (reqBody #[])) none none
/-- info: error: the request asks for every caller (any_caller), which a run that cannot be every caller does not give
ok: false
-/
#guard_msgs in #eval show IO Unit from do
  let rs : List CertifyRequest := [reqOf (reqBody #[] [("tier", "compiled")]),
    reqOf (reqBody #[] [("tier", "compiled"), ("any_caller", false)])]
  for r in rs do
    match ← decideRoute r inputs0 "unused" with
    | .ok b => IO.println s!"ok: {b}"
    | .error e => IO.println s!"error: {e}"

-- The compiled tier: no spec connection, the shape without the spec, no spec in the statement.
#guard match plan (reqOf (reqBody #[] [("tier", "compiled"), ("any_caller", false)])) { inputs0 with specExport := false } with
  | .ok ps => !ps.any (·.part == "spec_connect") && !ps.any (·.part == "any_caller") &&
      (ps.find? (·.part == "shape")).map (·.imports) == some #["Certify.Shape", "entry_f4f02513.Lowering",
        "entry_f4f02513.Proofs.Stages", "entry_f4f02513.gen.Entry.Manifest", "entry_f4f02513.gen.Entry.Bytecode"] &&
      (ps.find? (·.part == "final")).map (·.imports) == some #["Certify.Statement.Command",
        "entry_f4f02513.Statement", "entry_f4f02513.Shape", "entry_f4f02513.Companion"]
  | .error _ => false

-- Constructor widths: the shape and the spec connection of the constructor's arguments, which
-- import `Verify.Generic.CtorWords`; without widths the default parts, which reach the call route
-- (`Certify.Shape`) and never `CtorWords` (`lake exe certifyTest plan` checks the oleans).
#guard match plan (reqOf (reqBody #[] [("constructor_widths", Json.arr #[(1 : Nat)]), ("any_caller", false)])) inputs0 with
  | .ok ps => (ps.find? (·.part == "shape")).bind (·.imports[0]?) == some "Certify.Shape.Ctor" &&
      (ps.find? (·.part == "spec_connect")).bind (·.imports[0]?) == some "Certify.SpecConnect.Ctor" &&
      ((ps.find? (·.part == "lowering")).map (·.imports.contains "Verify.Generic.CtorWords")) == some true
  | .error _ => false
#guard match plan (reqOf (reqBody #[] [("any_caller", false)])) inputs0 with
  | .ok ps => (ps.find? (·.part == "shape")).bind (·.imports[0]?) == some "Certify.Shape" &&
      (ps.find? (·.part == "spec_connect")).bind (·.imports[0]?) == some "Certify.SpecConnect.Part" &&
      ((ps.find? (·.part == "lowering")).map (·.imports.contains "Verify.Generic.CtorWords")) == some false
  | .error _ => false
-- Every caller with constructor widths is refused: the every-caller shape reads the call route.
#guard match plan (reqOf (reqBody #[] [("constructor_widths", Json.arr #[(1 : Nat)])])) { inputs0 with anyCaller := true } with
  | .ok _ => false
  | .error e => e == "every caller with constructor arguments has no module plan: the constructor's arguments are stated for the fixed caller only"

-- The cut-point route (a stage's program loops, `Inputs.cutRoute`, which `readInputs` decides on the
-- stage documents): no run proof of the first lowered MIR, a run proof of every later stage, the final
-- EVM IR's fixed fuel in `Proofs.Ends`, and `Proofs.Stages` importing exactly those.
/-- info: entry_f4f02513.Proofs.Runs.Mir1 run_mir1
entry_f4f02513.Proofs.Runs.Sched run_sched
entry_f4f02513.Proofs.Runs.Evm1 run_evm1
entry_f4f02513.Proofs.Runs.Evm2 run_evm2
entry_f4f02513.Proofs.Ends ends
entry_f4f02513.Proofs.Stages stages
entry_f4f02513.Proofs.Assembly assembly
-/
#guard_msgs in #eval showPlan ((plan (reqOf (reqBody #[])) { inputs0 with cutRoute := true }).map
  fun ps => ps.filter (·.module.startsWith "entry_f4f02513.Proofs."))
#guard match plan (reqOf (reqBody #[])) { inputs0 with cutRoute := true } with
  | .ok ps =>
    let stageMods := #["Stage0", "Mir1", "Sched", "Evm1", "Evm2"].map ("entry_f4f02513.gen.Entry." ++ ·)
    let base := #["Certify.Stages.Part", "entry_f4f02513.gen.Entry.Manifest"] ++ stageMods
    (ps.find? (·.part == "ends")).map (·.imports) == some base &&
    (ps.find? (·.part == "stages")).map (·.imports) == some (base ++
      #["Mir1", "Sched", "Evm1", "Evm2"].map ("entry_f4f02513.Proofs.Runs." ++ ·) ++ #["entry_f4f02513.Proofs.Ends"]) &&
    !ps.any (·.part == "run_stage0")
  | .error _ => false
-- Every other module is the straight-line route's, the loop route's and the execution route's too.
#guard
  let other (ps : Array Planned) := ps.filter fun p => !p.part.startsWith "run_" && !["ends", "stages"].contains p.part
  let same (r : CertifyRequest) (inp : Inputs) : Bool := match plan r inp, plan r { inp with cutRoute := true } with
    | .ok a, .ok b => other a == other b
    | _, _ => false
  same (reqOf (reqBody #[])) { inputs0 with mayBeAny := true, anyCaller := true } &&
    same (reqOf (reqBody #[] [("any_caller", false)])) { inputs0 with asmRoutes := #["knownContexts"] } &&
    same loopReq0 { inputs0 with genDir := ["gen", "Horn"], specFns := #["Horn.ok_transfer"] }
-- The stage the cut-point route leaves without a run proof is the first lowered MIR, Stage0, first.
/-- info: refused: the stage manifest lists Mir1.json first: on the cut-point route every stage after the first lowered MIR, Stage0, is proved from the one before it
-/
#guard_msgs in #eval showPlan (plan (reqOf (reqBody #[])) { inputs0 with cutRoute := true, stages := #["Mir1", "Stage0", "Sched", "Evm1"] })

-- Bases: the C3 linearization, after the source.
#guard match plan (reqOf (reqBody #[])) { inputs0 with bases := true } with
  | .ok ps => (ps.map (·.module))[1]? == some "entry_f4f02513.Linearization" && ps[1]!.part == "c3"
  | .error _ => false

/-- The loop route, two `while` functions, one with a spec (horn's layout). -/
def loopReq : CertifyRequest := reqOf (reqBody #[] [("contract", "Horn"), ("any_caller", false),
  ("routes", Json.arr #[
    Json.mkObj [("function", "Horn.ok_transfer"), ("selector", (1 : Nat)), ("route", Json.mkObj [("while", Json.mkObj [("loop", (0 : Nat))])])],
    Json.mkObj [("function", "Horn.bad_transfer"), ("selector", (2 : Nat)), ("route", Json.mkObj [("while", Json.mkObj [("loop", (1 : Nat))])])]])])

/-- info: entry_f4f02513.Loops.ok_transfer.Cut loop_cut
entry_f4f02513.Loops.ok_transfer.Data loop_obligations
entry_f4f02513.Loops.ok_transfer.Obl loop_obligations
entry_f4f02513.Loops.bad_transfer.Cut loop_cut
entry_f4f02513.Loops.bad_transfer.Data loop_obligations
entry_f4f02513.Loops.bad_transfer.Obl loop_obligations
entry_f4f02513.LoopCore loop_core
entry_f4f02513.LoopSpec spec_connect
entry_f4f02513.Loop.ok_transfer.Valid loop_valid
entry_f4f02513.Loop.ok_transfer.Resources loop_resources
entry_f4f02513.Loop.ok_transfer.NonVac loop_nonvac
entry_f4f02513.Loop.ok_transfer.Join loop_join
entry_f4f02513.Loop.bad_transfer.Valid loop_valid
entry_f4f02513.Loop.bad_transfer.Resources loop_resources
entry_f4f02513.Loop.bad_transfer.Join loop_join
entry_f4f02513.LoopJoin loop_parts
entry_f4f02513.LoopSpecInventory loop_inventory
entry_f4f02513.Statement statement
entry_f4f02513.Final final
-/
#guard_msgs in #eval showPlan ((plan loopReq { inputs0 with genDir := ["gen", "Horn"], specFns := #["Horn.ok_transfer"] }).map
  fun ps => ps.filter fun p => p.part.startsWith "loop" && !(let l := (p.module.splitOn ".").getLast!; l.length == 2 && l.startsWith "V") ||
    ["spec_connect", "statement", "final"].contains p.part)

-- No Lowering, Shape or Assembly on the loop route; eight obligation chunks per function.
#guard match plan loopReq { inputs0 with genDir := ["gen", "Horn"], specFns := #["Horn.ok_transfer"] } with
  | .ok ps => !ps.any (fun p => ["lowering", "shape", "assembly"].contains p.part) &&
      (ps.filter (·.module.startsWith "entry_f4f02513.Loops.ok_transfer.V")).size == 8
  | .error _ => false

/-- info: refused: the call route (tier open_functional) has no module plan: no part writes its CallSpec and Ctx modules
refused: the recursive route has no module plan: no part composes its cut-point stages
refused: the stage manifest names no EVM IR stage
refused: the request's module Certified.other is not Certified.entry_f4f02513 (a run's modules are named for the run)
refused: the run's name "Entry" is not lowercase letters, digits and _ (a name the driver gives a run)
-/
#guard_msgs in #eval do
  showPlan (plan (reqOf (reqBody #[] [("tier", "open_functional")])) inputs0)
  showPlan (plan (reqOf (reqBody #[])) { inputs0 with asmRoutes := #["recursive"] })
  showPlan (plan (reqOf (reqBody #[])) { inputs0 with stages := #["Stage0", "Mir1", "Sched"] })
  showPlan (plan (reqOf (reqBody #[] [("module", "Certified.other")])) inputs0)
  showPlan (plan (reqOf (reqBody #[] [("name", "Entry"), ("module", "Certified.Entry")])) inputs0)

-- The non-vacuity companion: `Satisfiable` imports only the statement and the walk and is its
-- definition, no part; `Companion` proves it from the proof modules; the final imports it.
#guard match plan (reqOf (reqBody #[])) { inputs0 with mayBeAny := true, anyCaller := true } with
  | .ok ps =>
    (ps.find? (·.part == "satisfiable")).map (·.text "unused") == some
      "import entry_f4f02513.Statement\nimport Certify.Audit.NonVacuity\n\ndef Certified.entry_f4f02513.Final.Satisfiable : Prop := certify_sat% Certified.entry_f4f02513.Final.Statement\n" &&
    (ps.find? (·.part == "companion")).map (·.imports) == some #["Certify.Statement.Companion",
      "entry_f4f02513.Satisfiable", "entry_f4f02513.Shape", "entry_f4f02513.AnyCaller"] &&
    (ps.find? (·.part == "final")).map (·.imports) == some #["Certify.Statement.Command",
      "entry_f4f02513.Statement", "entry_f4f02513.Shape", "entry_f4f02513.AnyCaller", "entry_f4f02513.Companion"] &&
    ((ps.map (·.part)).toList.dropWhile (· != "statement")) == ["statement", "satisfiable", "companion", "final"]
  | .error _ => false
-- A negative control's modules are under its own module root, importing only each other; its
-- companion names the run's declarations.
#guard match plan (reqOf (reqBody #[] [("negative", Json.mkObj [("id", "evm-add-sub"), ("expected_class", "stage_check")])])) inputs0 with
  | .ok ps => (ps.find? (·.part == "final")).map (fun p => (p.module, p.imports)) == some
      ("entry_f4f02513.Negative.evm_add_sub.Final", #["Certify.Statement.Command",
        "entry_f4f02513.Negative.evm_add_sub.Statement", "entry_f4f02513.Negative.evm_add_sub.Shape",
        "entry_f4f02513.Negative.evm_add_sub.Companion"]) &&
    (ps.find? (·.part == "satisfiable")).map (fun p => (p.module, p.imports, p.body)) == some
      ("entry_f4f02513.Negative.evm_add_sub.Satisfiable", #["entry_f4f02513.Negative.evm_add_sub.Statement",
        "Certify.Audit.NonVacuity"],
        some "def Certified.entry_f4f02513.Final.Satisfiable : Prop := certify_sat% Certified.entry_f4f02513.Final.Statement\n")
  | .error _ => false

-- A module's text is its imports and one #certify line.
#guard ({ module := "x_00000000.Shape", rel := "Shape.lean", part := "shape",
          imports := #["Certify.Shape", "x_00000000.Lowering"] } : Planned).text "Certified/x_00000000/certify_request.json" ==
  "import Certify.Shape\nimport x_00000000.Lowering\n\n#certify shape \"Certified/x_00000000/certify_request.json\"\n"

/-! ## The command in a scratch project -/

/-- Writes a document into the request's directory and returns its document reference. -/
def put (run : System.FilePath) (kind file : String) (text : String) : IO Json := do
  if let some d := (run / file).parent then IO.FS.createDirAll d
  IO.FS.writeFile (run / file) text
  return Json.mkObj [("kind", kind), ("path", file), ("sha256", Sha256.hexDigest text.toUTF8)]

/-- One theorem of a `lean_report`, as the tests read it. -/
structure TheoremDoc where
  status : String
  «class» : Option String := none
  deriving FromJson

/-- The probes of the `modules` report. -/
structure ProbesDoc where
  modules : Option (Array String) := none
  plan : Option (Array PlanEntry) := none
  request : Option String := none
  deriving FromJson

/-- A `lean_report` body, as the tests read it. -/
structure ReportDoc where
  theorems : Array TheoremDoc
  probes : ProbesDoc
  deriving FromJson

/-- The `lean_report` at `path`, decoded. -/
def readReport (path : System.FilePath) : IO ReportDoc := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  IO.ofExcept (fromJson? (← IO.ofExcept (openEnvelope "lean_report" j)))

/-- The `plan` probe's entries as written, for the check that each has exactly its fields. -/
structure RawProbes where
  plan : Array Json
  deriving FromJson

structure RawReport where
  probes : RawProbes
  deriving FromJson

def readRawPlan (path : System.FilePath) : IO (Array Json) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let r : RawReport ← IO.ofExcept (fromJson? (← IO.ofExcept (openEnvelope "lean_report" j)))
  return r.probes.plan

/-- The driver's header contract: a planned module's text starts with plain `import M` lines (no
`public import`, no comment before or between them), then a blank line, and has no import after. -/
def headerPlain (text : String) : Bool :=
  let ls := text.splitOn "\n"
  let hdr := ls.takeWhile (·.startsWith "import ")
  !hdr.isEmpty && hdr.all (fun l => (l.drop 7).toString.toList.all fun ch => ch.isAlphanum || ".«»_'".toList.contains ch) &&
    ls[hdr.length]? == some "" &&
    !((ls.drop hdr.length).any fun l => l.startsWith "import " || l.startsWith "public import ")

#guard headerPlain "import A.B\nimport C\n\n#certify x \"r\"\n"
#guard !headerPlain "-- a comment first\nimport A\n\n#certify x \"r\"\n"
#guard !headerPlain "public import A\n\n#certify x \"r\"\n"
#guard !headerPlain "import A\n-- between\nimport B\n\n#certify x \"r\"\n"

/-- The fixture manifest `m0`, decoded once. -/
def manifestOf (m0 : String) : IO StageManifest := do
  let j ← IO.ofExcept (Json.parse m0)
  let body ← IO.ofExcept (openEnvelope "stage_manifest" j)
  IO.ofExcept (fromJson? body)

/-- The fixture manifest `m0` with two EVM IR stages added (the fixture names none). -/
def manifestWithEvm (m0 : String) : IO StageManifest := do
  let m ← manifestOf m0
  let evm (n : Nat) : StageEntry := { m.stages[2]! with file := s!"Evm{n}.json" }
  return { m with stages := m.stages ++ [evm 1, evm 2] }

/-- Writes a loop-free stage document for each stage the manifest `m` lists into `d`, the manifest's
directory, and returns `m` with each row's SHA-256 its document's: the plan reads every stage
document (whether a stage's program loops), each checked against its row. -/
def withStages (d : System.FilePath) (m : StageManifest) : IO StageManifest := do
  IO.FS.createDirAll d
  let stages ← m.stages.mapM fun e => do
    let p : StageProgram := match e.kind with
      | "mir" => .mir { entry := 0, functions := [{ blocks := [⟨[], [], .stop⟩] }] }
      | "sched" => .sched { blocks := [[.stop]] }
      | _ => .evm { blocks := [[.stop]] }
    let text := documentText "stage"
      (toJson ({ contract := m.contract, index := e.index, pass := e.pass, program := p } : Stage))
    IO.FS.writeFile (d / e.file) text
    return { e with sha256 := Sha256.hexDigest text.toUTF8 }
  return { m with stages }

/-- The text of the manifest `m` of the run in `run` (at `gen/Entry/stages.json`), its stage documents
written beside it (`withStages`). -/
def manifestText (run : System.FilePath) (m : StageManifest) : IO String := do
  return documentText "stage_manifest" (toJson (← withStages (run / "gen" / "Entry") m))

def runTest : IO String := do
  let home ← IO.currentDir
  let root := home / ".lake" / "certify-tests" / s!"modules-{← IO.monoNanosNow}"
  let run := root / "Certified" / "entry_f4f02513"
  IO.FS.createDirAll (run / "gen" / "Entry")
  IO.FS.writeFile (root / "lakefile.lean") "import Lake\nopen Lake DSL\n\npackage scratch\n"
  -- The fixture manifest names no EVM IR stage: the plan is refused, and the report says why.
  let m0 ← IO.FS.readFile (fixtures / "stage_manifest.json")
  let d0 ← put run "stage_manifest" "gen/Entry/stages.json" (← manifestText run (← manifestOf m0))
  let iface ← put run "interface" "interface.json" (← IO.FS.readFile (fixtures / "interface.json"))
  let spec ← put run "spec_export" "spec.json" (← IO.FS.readFile (fixtures / "spec_export.json"))
  let req := run / "certify_request.json"
  -- The compiled tier: no caller route to evaluate (that needs the run's documents and the built
  -- `Certify.Data.CallerRoute`).
  let reqBody (docs : Array Json) := reqBody docs [("tier", "compiled"), ("any_caller", false)]
  writeDocument req "certify_request" (reqBody #[d0, iface, spec])
  let mut log := #[]
  try
    IO.Process.setCurrentDir root
    let c0 ← Certify.Modules.main ["Certified/entry_f4f02513/certify_request.json"]
    let b0 ← readReport (run / "lean_report.json")
    log := log.push s!"refused exit {c0}, theorem status {(b0.theorems[0]?.map (toJson ·.status)).getD Json.null |>.compress}, modules probe {(toJson b0.probes.modules).compress}, files {← (run / "Source.lean").pathExists}"
    -- The manifest with two EVM IR stages: the plan, the files, the lakefile stanza, the report.
    let d1 ← put run "stage_manifest" "gen/Entry/stages.json" (← manifestText run (← manifestWithEvm m0))
    writeDocument req "certify_request" (reqBody #[d1, iface, spec])
    let c1 ← Certify.Modules.main ["Certified/entry_f4f02513/certify_request.json"]
    let b1 ← readReport (run / "lean_report.json")
    let mods := b1.probes.modules.getD #[]
    let planJ := b1.probes.plan.getD #[]
    let shape ← IO.FS.readFile (run / "Shape.lean")
    let lake ← IO.FS.readFile (root / "lakefile.lean")
    log := log.push s!"ok exit {c1}, {mods.size} modules, first {(toJson mods[0]!).compress}, last {(toJson mods.back!).compress}, plan[0] {(toJson planJ[0]!).compress}"
    -- The driver's contracts (its reader of the plan and of each planned file): every entry of the
    -- plan probe is exactly {module, path, part}; every planned file's header is plain imports.
    let exact := (← readRawPlan (run / "lean_report.json")).all fun e => (PlanEntry.decode e).isOk
    let mut plain := true
    for e in planJ do
      unless headerPlain (← IO.FS.readFile e.path) do plain := false
    log := log.push s!"plan entries exactly module, path, part {exact}, every header plain imports {plain}, Satisfiable.lean the companion's definition {(← IO.FS.readFile (run / "Satisfiable.lean")).endsWith "\n\ndef Certified.entry_f4f02513.Final.Satisfiable : Prop := certify_sat% Certified.entry_f4f02513.Final.Statement\n"}"
    log := log.push s!"Shape.lean:\n{shape}"
    log := log.push s!"lakefile declares the run: {libDeclared lake "entry_f4f02513"}"
    -- Again: the same files are kept, the stanza not appended twice.
    let c2 ← Certify.Modules.main ["Certified/entry_f4f02513/certify_request.json"]
    let lake2 ← IO.FS.readFile (root / "lakefile.lean")
    log := log.push s!"again exit {c2}, lakefile unchanged {lake2 == lake}"
    -- A different file at a module's path is refused, and kept.
    IO.FS.writeFile (run / "Shape.lean") "-- edited\n"
    let c3 ← Certify.Modules.main ["Certified/entry_f4f02513/certify_request.json"]
    let b3 ← readReport (run / "lean_report.json")
    log := log.push s!"edited exit {c3}, kept {(← IO.FS.readFile (run / "Shape.lean")) == "-- edited\n"}, class {(toJson (b3.theorems[0]?.bind (·.«class»))).compress}"
  finally
    IO.Process.setCurrentDir home
  IO.FS.removeDirAll root
  return "\n".intercalate log.toList

/-- What `certify modules` prints: whether it planned, and why not. -/
structure Emitted where
  ok : Bool
  error : Option String := none
  message : Option String := none
  report : Option String := none
  deriving FromJson

/-- Runs `certify modules` on `args` with its output captured: its exit code and its line. -/
def modules (args : List String) : IO (UInt32 × Emitted) := do
  let (out, c) ← IO.FS.withIsolatedStreams (Certify.Modules.main args)
  let e ← IO.ofExcept ((Json.parse out.trimAscii.toString) >>= fromJson?)
  return (c, e)

/-- Runs `certify modules` on `args` with the run mount `mount`, its output captured. -/
def modulesAt (mount : Option System.FilePath) (args : List String) : IO (UInt32 × Emitted) := do
  let (out, c) ← IO.FS.withIsolatedStreams (Certify.Modules.runAt mount args)
  let e ← IO.ofExcept ((Json.parse out.trimAscii.toString) >>= fromJson?)
  return (c, e)

/-- The fixtures a run's documents are made of: the manifest with two EVM IR stages, the
interface and the spec export. -/
structure RunFixtures where
  manifest : StageManifest
  iface : String
  spec : String

/-- The fixtures, read from the checkout (before a test changes directory). -/
def runFixtures : IO RunFixtures := do
  return { manifest := ← manifestWithEvm (← IO.FS.readFile (fixtures / "stage_manifest.json")),
           iface := ← IO.FS.readFile (fixtures / "interface.json"),
           spec := ← IO.FS.readFile (fixtures / "spec_export.json") }

/-- Writes a run's request and documents into `run` (the request's directory) and returns the
request's path. -/
def putRun (fx : RunFixtures) (run : System.FilePath) : IO System.FilePath := do
  let d ← put run "stage_manifest" "gen/Entry/stages.json" (← manifestText run fx.manifest)
  let iface ← put run "interface" "interface.json" fx.iface
  let spec ← put run "spec_export" "spec.json" fx.spec
  let req := run / "certify_request.json"
  writeDocument req "certify_request" (reqBody #[d, iface, spec] [("tier", "compiled"), ("any_caller", false)])
  return req

/-- The request where the driver keeps it, `<package>/.lake/certify-runs/<name>`: the modules go to
`Certified/<name>` (created), name the request relative to the package root, and the report goes
beside the request. A `.lake` that resolves outside the package: the modules name the request by its
absolute path. A request outside the package (and its `.lake`): refused, nothing written. The request
at exactly the run mount's `certify_request.json` (`CERTIFY_RUN_MOUNT`, here a scratch directory):
named absolutely; one beside, under, through `..` to or through a link to the run mount: refused. -/
def runLakeTest : IO String := do
  let home ← IO.currentDir
  let scratch := home / ".lake" / "certify-tests" / s!"modules-lake-{← IO.monoNanosNow}"
  let root := scratch / "pkg"
  IO.FS.createDirAll root
  IO.FS.writeFile (root / "lakefile.lean") "import Lake\nopen Lake DSL\n\npackage scratch\n"
  let run := root / ".lake" / "certify-runs" / "entry_f4f02513"
  let mods := root / "Certified" / "entry_f4f02513"
  let fx ← runFixtures
  let mut log := #[]
  try
    IO.Process.setCurrentDir root
    discard <| putRun fx run
    let (c, e) ← modules [".lake/certify-runs/entry_f4f02513/certify_request.json"]
    let b ← readReport (run / "lean_report.json")
    let shape ← IO.FS.readFile (mods / "Shape.lean")
    log := log.push s!"lake exit {c}, report {(toJson e.report).compress}, {(b.probes.modules.getD #[]).size} modules, request probe {(toJson b.probes.request).compress}, plan[0] {(toJson (b.probes.plan.getD #[])[0]!).compress}, stage module {← (mods / "gen" / "Entry" / "Evm2.lean").pathExists}, none beside the request {!(← (run / "Shape.lean").pathExists)}"
    log := log.push s!"Shape.lean:\n{shape}"
    -- The same request named by its absolute path: the same files (kept, none written).
    let (c', _) ← modules [(run / "certify_request.json").toString]
    log := log.push s!"absolute exit {c'}, Shape.lean unchanged {(← IO.FS.readFile (mods / "Shape.lean")) == shape}"
    -- A request outside the package and its .lake: refused before any file is written.
    let out := scratch / "outside" / "entry_f4f02513"
    discard <| putRun fx out
    IO.FS.removeDirAll mods
    let (co, eo) ← modules ["../outside/entry_f4f02513/certify_request.json"]
    let bo ← readReport (out / "lean_report.json")
    let why := (eo.message.getD "")
    log := log.push s!"outside exit {co}, error {(toJson eo.error).compress}, report {(toJson eo.report).compress}, status {(toJson (bo.theorems[0]?.map (·.status))).compress}, says outside the package and its .lake {(why.splitOn "is outside the package").length == 2 && why.endsWith "and its .lake"}, modules written {← mods.pathExists}"
    -- The package's .lake resolving outside the package: the request under it is named absolutely.
    let root2 := scratch / "pkg2"
    IO.FS.createDirAll root2
    IO.FS.writeFile (root2 / "lakefile.lean") "import Lake\nopen Lake DSL\n\npackage scratch\n"
    let elsewhere := scratch / "lake2"
    IO.FS.createDirAll elsewhere
    let ln ← IO.Process.output { cmd := "ln", args := #["-s", elsewhere.toString, (root2 / ".lake").toString] }
    IO.Process.setCurrentDir root2
    let req2 ← putRun fx (root2 / ".lake" / "certify-runs" / "entry_f4f02513")
    let (c2, _) ← modules [".lake/certify-runs/entry_f4f02513/certify_request.json"]
    let real ← IO.FS.realPath req2
    let shape2 ← IO.FS.readFile (root2 / "Certified" / "entry_f4f02513" / "Shape.lean")
    log := log.push s!"symlinked .lake: ln exit {ln.exitCode}, exit {c2}, names the resolved path {(shape2.splitOn "\n").contains s!"#certify shape {real.toString.quote}"}, resolved outside the package {!(real.toString.startsWith ((← IO.FS.realPath root2).toString ++ "/"))}"
    -- The run mount: the CERTIFY_RUN_MOUNT values, then a request at exactly `<mount>/certify_request.json`
    -- (accepted, named absolutely) and the requests beside, under, through `..` to or through a link
    -- to it (refused, nothing written).
    IO.Process.setCurrentDir root
    IO.FS.createDirAll (scratch / "mount")
    let mount ← IO.FS.realPath (scratch / "mount")
    let showMount (v : Option String) : String := ((Certify.Modules.runMountOf v).map (·.toString)).getD "none"
    log := log.push s!"run mount values: unset {showMount none}, empty {showMount (some "")}, scratch {Certify.Modules.runMountOf (some mount.toString) == some mount}, relative {showMount (some "certify-run")}, dot-dot {showMount (some "/tmp/x/../certify-run")}, trailing slash {showMount (some "/tmp/certify-run/")}"
    let m := Certify.Modules.runMountOf (some mount.toString)
    let reqM := mount / "certify_request.json"
    discard <| putRun fx mount
    let (cm, _) ← modulesAt m [reqM.toString]
    let shapeM ← IO.FS.readFile (mods / "Shape.lean")
    log := log.push s!"run mount: exit {cm}, names the request absolutely {(shapeM.splitOn "\n").contains s!"#certify shape {reqM.toString.quote}"}, report beside it {← (mount / "lean_report.json").pathExists}"
    IO.FS.removeDirAll mods
    let sib := scratch / "certify-run"
    discard <| putRun fx sib
    let (cs, es) ← modulesAt m [(← IO.FS.realPath (sib / "certify_request.json")).toString]
    let whyS := es.message.getD ""
    log := log.push s!"sibling of the run mount: exit {cs}, says outside the package and its .lake {(whyS.splitOn "is outside the package").length == 2 && whyS.endsWith "and its .lake"}, modules written {← mods.pathExists}"
    discard <| putRun fx (mount / "deeper")
    let (cd, _) ← modulesAt m [(mount / "deeper" / "certify_request.json").toString]
    log := log.push s!"deeper under the run mount: exit {cd}, modules written {← mods.pathExists}"
    let (ct, _) ← modulesAt m [s!"{mount}/../mount/certify_request.json"]
    log := log.push s!"dot-dot to the run mount: exit {ct}, modules written {← mods.pathExists}"
    let link := scratch / "mount-link"
    let lnM ← IO.Process.output { cmd := "ln", args := #["-s", mount.toString, link.toString] }
    let (cl, _) ← modulesAt (Certify.Modules.runMountOf (some link.toString)) [(link / "certify_request.json").toString]
    log := log.push s!"linked run mount: ln exit {lnM.exitCode}, exit {cl}, modules written {← mods.pathExists}"
  finally
    IO.Process.setCurrentDir home
  IO.FS.removeDirAll scratch
  return "\n".intercalate log.toList

/-- A negative control's request beside the run's (as the driver writes it,
`<run>/negatives/<id>/`): the same documents, `negative = {id, expected_class}`. -/
def putMutant (fx : RunFixtures) (dir : System.FilePath) (id : String) : IO System.FilePath := do
  let d ← put dir "stage_manifest" "gen/Entry/stages.json" (← manifestText dir fx.manifest)
  let iface ← put dir "interface" "interface.json" fx.iface
  let spec ← put dir "spec_export" "spec.json" fx.spec
  let req := dir / "certify_request.json"
  writeDocument req "certify_request" (reqBody #[d, iface, spec] [("tier", "compiled"), ("any_caller", false),
    ("negative", Json.mkObj [("id", id), ("expected_class", "stage_check")])])
  return req

/-- A run, then a negative control of it, planned in the same package: both write, the mutant
under `Certified/<name>/Negative/<id'>/` with its modules named `<name>.Negative.<id'>.<Module>` and
importing only each other (never the run's), the run's files untouched; the plan is kept on a
second call; another id that maps to the same `id'` is refused; a leading digit gets `n`. -/
def runNegativeTest : IO String := do
  let home ← IO.currentDir
  let scratch := home / ".lake" / "certify-tests" / s!"modules-neg-{← IO.monoNanosNow}"
  let root := scratch / "pkg"
  IO.FS.createDirAll root
  IO.FS.writeFile (root / "lakefile.lean") "import Lake\nopen Lake DSL\n\npackage scratch\n"
  let run := root / ".lake" / "certify-runs" / "entry_f4f02513"
  let mods := root / "Certified" / "entry_f4f02513"
  let fx ← runFixtures
  let mut log := #[]
  try
    IO.Process.setCurrentDir root
    discard <| putRun fx run
    let (c, _) ← modules [".lake/certify-runs/entry_f4f02513/certify_request.json"]
    let runShape ← IO.FS.readFile (mods / "Shape.lean")
    log := log.push s!"run exit {c}"
    discard <| putMutant fx (run / "negatives" / "evm-add-sub") "evm-add-sub"
    let (cm, em) ← modules [".lake/certify-runs/entry_f4f02513/negatives/evm-add-sub/certify_request.json"]
    let b ← readReport (run / "negatives" / "evm-add-sub" / "lean_report.json")
    let planned := b.probes.modules.getD #[]
    let plan := b.probes.plan.getD #[]
    let pre := "entry_f4f02513.Negative.evm_add_sub."
    let mdir := mods / "Negative" / "evm_add_sub"
    let mutShape ← IO.FS.readFile (mdir / "Shape.lean")
    let imports := (mutShape.splitOn "\n").filterMap fun l => if l.startsWith "import " then some (l.drop 7).toString else none
    let mut own := true
    for e in plan do
      let text ← IO.FS.readFile e.path
      for l in text.splitOn "\n" do
        if l.startsWith "import entry_f4f02513." && !l.startsWith s!"import {pre}" then own := false
    log := log.push s!"mutant exit {cm}, report {(toJson em.report).compress}, {planned.size} modules, all named under the root {planned.all (·.startsWith pre)}, plan[0] {(toJson plan[0]!).compress}"
    log := log.push s!"every mutant module imports only the mutant's {own}, run's Shape.lean unchanged {(← IO.FS.readFile (mods / "Shape.lean")) == runShape}, id file {(← IO.FS.readFile (mdir / "negative.id")).quote}"
    log := log.push s!"mutant Shape.lean imports: {", ".intercalate imports}"
    let (cm2, em2) ← modules [".lake/certify-runs/entry_f4f02513/negatives/evm-add-sub/certify_request.json"]
    log := log.push s!"again exit {cm2}, report {(toJson em2.report).compress}"
    discard <| putMutant fx (run / "negatives" / "evm_add_sub") "evm_add_sub"
    let (cc, ec) ← modules [".lake/certify-runs/entry_f4f02513/negatives/evm_add_sub/certify_request.json"]
    log := log.push s!"colliding id exit {cc}, {(toJson ec.message).compress}, mutant Shape.lean unchanged {(← IO.FS.readFile (mdir / "Shape.lean")) == mutShape}"
    discard <| putMutant fx (run / "negatives" / "1x") "1x"
    let (cd, _) ← modules [".lake/certify-runs/entry_f4f02513/negatives/1x/certify_request.json"]
    log := log.push s!"leading digit exit {cd}, wrote Negative/n1x {← (mods / "Negative" / "n1x" / "Shape.lean").pathExists}"
  finally
    IO.Process.setCurrentDir home
  IO.FS.removeDirAll scratch
  return "\n".intercalate log.toList

end Certify.Tests.Modules

/-- info: {"command":"modules","error":"refused","message":"the stage manifest names no EVM IR stage","ok":false,"report":"Certified/entry_f4f02513/lean_report.json"}
{"command":"modules","lakefile":"appended","modules":22,"ok":true,"report":"Certified/entry_f4f02513/lean_report.json","written":22}
{"command":"modules","lakefile":"declared","modules":22,"ok":true,"report":"Certified/entry_f4f02513/lean_report.json","written":0}
{"command":"modules","error":"refused","message":"Certified/entry_f4f02513/Shape.lean exists with other content; refusing to overwrite it","ok":false,"report":"Certified/entry_f4f02513/lean_report.json"}
refused exit 1, theorem status "refused", modules probe null, files false
ok exit 0, 22 modules, first "entry_f4f02513.Source", last "entry_f4f02513.Final", plan[0] {"module":"entry_f4f02513.Source","part":"source","path":"Certified/entry_f4f02513/Source.lean"}
plan entries exactly module, path, part true, every header plain imports true, Satisfiable.lean the companion's definition true
Shape.lean:
import Certify.Shape
import entry_f4f02513.Lowering
import entry_f4f02513.Proofs.Stages
import entry_f4f02513.gen.Entry.Manifest
import entry_f4f02513.gen.Entry.Bytecode

#certify shape "Certified/entry_f4f02513/certify_request.json"

lakefile declares the run: true
again exit 0, lakefile unchanged true
edited exit 1, kept true, class "input"
-/
#guard_msgs in #eval do IO.println (← Certify.Tests.Modules.runTest)

-- The request where the driver keeps it, `.lake/certify-runs/<name>`; outside the package; the run mount.
/-- info: lake exit 0, report ".lake/certify-runs/entry_f4f02513/lean_report.json", 22 modules, request probe ".lake/certify-runs/entry_f4f02513/certify_request.json", plan[0] {"module":"entry_f4f02513.Source","part":"source","path":"Certified/entry_f4f02513/Source.lean"}, stage module true, none beside the request true
Shape.lean:
import Certify.Shape
import entry_f4f02513.Lowering
import entry_f4f02513.Proofs.Stages
import entry_f4f02513.gen.Entry.Manifest
import entry_f4f02513.gen.Entry.Bytecode

#certify shape ".lake/certify-runs/entry_f4f02513/certify_request.json"

absolute exit 0, Shape.lean unchanged true
outside exit 1, error "refused", report "../outside/entry_f4f02513/lean_report.json", status "refused", says outside the package and its .lake true, modules written false
symlinked .lake: ln exit 0, exit 0, names the resolved path true, resolved outside the package true
run mount values: unset /tmp/certify-run, empty /tmp/certify-run, scratch true, relative none, dot-dot none, trailing slash none
run mount: exit 0, names the request absolutely true, report beside it true
sibling of the run mount: exit 1, says outside the package and its .lake true, modules written false
deeper under the run mount: exit 1, modules written false
dot-dot to the run mount: exit 1, modules written false
linked run mount: ln exit 0, exit 1, modules written false
-/
#guard_msgs in #eval show IO Unit from do
  let out ← Certify.Tests.Modules.runLakeTest
  IO.println out

-- A run and a negative control of it in the same package (`CertifyRequest.moduleRoot`).
/-- info: run exit 0
mutant exit 0, report ".lake/certify-runs/entry_f4f02513/negatives/evm-add-sub/lean_report.json", 22 modules, all named under the root true, plan[0] {"module":"entry_f4f02513.Negative.evm_add_sub.Source","part":"source","path":"Certified/entry_f4f02513/Negative/evm_add_sub/Source.lean"}
every mutant module imports only the mutant's true, run's Shape.lean unchanged true, id file "evm-add-sub\n"
mutant Shape.lean imports: Certify.Shape, entry_f4f02513.Negative.evm_add_sub.Lowering, entry_f4f02513.Negative.evm_add_sub.Proofs.Stages, entry_f4f02513.Negative.evm_add_sub.gen.Entry.Manifest, entry_f4f02513.Negative.evm_add_sub.gen.Entry.Bytecode
again exit 0, report ".lake/certify-runs/entry_f4f02513/negatives/evm-add-sub/lean_report.json"
colliding id exit 1, "the negative control ids \"evm-add-sub\" and \"evm_add_sub\" both map to evm_add_sub", mutant Shape.lean unchanged true
leading digit exit 0, wrote Negative/n1x true
-/
#guard_msgs in #eval show IO Unit from do
  let out ← Certify.Tests.Modules.runNegativeTest
  IO.println out
