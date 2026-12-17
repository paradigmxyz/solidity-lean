import Certify.Modules
import Certify.Stages.Part
import Certify.Data.Stage

/-! # The module plan of a program that loops, end to end

A program whose stages loop is on the cut-point route (`Certify.Stages.Cut.cutRouteOf`): each stage
after the first lowered MIR is proved from the one before it through cut points, the final EVM IR's
fixed fuel by `#certify ends`, and `#certify stages` composes them; the first lowered MIR has no run
proof (`#certify run_stage0` is refused there). The module plan decides the route from the stage
documents, by the same predicate, and lays out exactly those modules. Nothing here is solar's
output: the programs, their stages and every document are Lean values of this module, written under
`.lake/build` (never committed) before the commands read them.

* The program (`stage0`, `sched`, `evm1`): a loop that counts a word from 0 while it is below 3, then
  stores it at offset 0 and returns that word. The first lowered MIR has the loop header `bb1` (its
  phi takes 0 from the entry and the increment from `bb2`); the scheduled EVM IR keeps the counter on
  the stack (the `schedule` document records it at the header's block); `evm1` is the scheduled
  program unchanged. The loop runs a number of iterations the code fixes, so the final EVM IR has a
  fixed fuel (`fuelOf 4 0 4`).
* The run: `certify modules` on its request in a scratch package, then every planned module of the
  stage proofs (`stage`, `run_<stage>`, `ends`, `stages`) run as its plan entry's part, in the plan's
  order, on the same request: the cut-point certificates composed both ways and the fixed fuel's end
  proof, under the axiom audit.
* The plan of a loop-free program with the same stages is unchanged (a run proof of every stage, no
  `Ends`), and a stage document whose bytes are not the ones its manifest row's SHA-256 names refuses
  the plan, which reads every stage document. -/

namespace Certify.Tests.ModulesCut

open Lean SolarTV

/-- The first lowered MIR: `i := 0; while i < 3 { i := i + 1 }; return i`. -/
def stage0 : MIR.Lowered.Module :=
  { entry := 0,
    functions := [
    { blocks := [
      ⟨[], [], .jump 1⟩,
      ⟨[(1, [(0, .const 0), (2, .value 2)])], [.pure 3 .lt [.value 1, .const 3]], .branch (.value 3) 2 3⟩,
      ⟨[], [.pure 2 .add [.value 1, .const 1]], .jump 1⟩,
      ⟨[], [.effect none .mstore [.const 0, .value 1]], .ret (.const 0) (.const 32)⟩] }] }

/-- The scheduled EVM IR: the counter on the stack, compared below 3 at the header's block. -/
def sched : EVM.Program.Program :=
  { blocks := [
    [.op (.stack (.push 0)), .jump 1],
    [.op (.stack (.push 3)), .op (.stack (.dup 1)), .op (.stack .lt), .jumpi 2, .jump 3],
    [.op (.stack (.push 1)), .op (.stack .add), .jump 1],
    [.op (.stack (.push 0)), .op .store, .op (.stack (.push 32)), .op (.stack (.push 0)), .ret]] }

/-- The final EVM IR: the scheduled program, unchanged by its pass. -/
def evm1 : EVM.Program.Program := sched

/-- `evm1` assembled: PUSH0 PUSH1 4 JUMP; at 4 JUMPDEST PUSH1 3 DUP2 LT PUSH1 15 JUMPI PUSH1 22 JUMP;
at 15 JUMPDEST PUSH1 1 ADD PUSH1 4 JUMP; at 22 JUMPDEST PUSH0 MSTORE PUSH1 32 PUSH0 RETURN. -/
def bytecode : List Nat :=
  [0x5f, 0x60, 0x04, 0x56,
   0x5b, 0x60, 0x03, 0x81, 0x10, 0x60, 0x0f, 0x57, 0x60, 0x16, 0x56,
   0x5b, 0x60, 0x01, 0x01, 0x60, 0x04, 0x56,
   0x5b, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]

/-- A loop-free program with the same stages: store 42 at offset 0 and return it. -/
def freeStage0 : MIR.Lowered.Module :=
  { entry := 0,
    functions := [{ blocks := [⟨[], [.effect none .mstore [.const 0, .const 42]], .ret (.const 0) (.const 32)⟩] }] }

/-- The loop-free program's EVM IR (scheduled and final). -/
def freeEvm : EVM.Program.Program :=
  { blocks := [[.op (.stack (.push 42)), .op (.stack (.push 0)), .op .store, .op (.stack (.push 32)),
     .op (.stack (.push 0)), .ret]] }

/-- Where every document is written: the build directory, never a committed path. -/
def dir : System.FilePath := ".lake/build/certify-tests/modules_cut"

/-- The scratch package `certify modules` lays the run out in. -/
def pkg : System.FilePath := dir / "pkg"

/-- The run's directory, where the driver keeps it: under the package's `.lake`. -/
def runDir : System.FilePath := pkg / ".lake" / "certify-runs" / "cut_loop"

/-- The request as `certify modules` is given it, relative to the scratch package. -/
def requestRef : String := ".lake/certify-runs/cut_loop/certify_request.json"

/-- The export's namespace, which the stage manifest names. -/
def genNs : String := "Certify.Tests.ModulesCut.Gen"

def hexOf (xs : List Nat) : String :=
  String.join (xs.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b)
    if s.length == 1 then "0" ++ s else s)

/-- A stage's document text, as the schema's writer writes it. -/
def stageText (index : Nat) (pass : String) (p : Certify.Data.StageProgram) : String :=
  Certify.Schema.documentText "stage"
    (toJson ({ contract := "CutLoop", index, pass, program := p } : Certify.Data.Stage))

/-- The stage manifest, with each stage document's SHA-256. -/
def manifest (s0 ss s1 : String) : Certify.Data.StageManifest :=
  let bytes : ByteArray := ⟨(bytecode.map UInt8.ofNat).toArray⟩
  { contract := "CutLoop", ns := genNs, sources := [],
    compiler := { version := "lean", commit := none, treeClean := false,
                  binarySha256 := String.ofList (List.replicate 64 '0'), profile := "release" },
    arguments := [], evmVersion := "osaka", optimization := "Gas",
    stages := [
      { file := "Stage0.json", sha256 := s0, definition := "stage0", kind := "mir", index := 0,
        pass := "lower-evm-shaped", passRun := 0, previous := none },
      { file := "Sched.json", sha256 := ss, definition := "sched", kind := "sched", index := 0,
        pass := "stack-schedule", passRun := 0, previous := some "Stage0.json" },
      { file := "Evm1.json", sha256 := s1, definition := "evm1", kind := "evm", index := 1,
        pass := "cfg-simplify-early", passRun := 0, previous := some "Sched.json" }],
    bytecode := { hex := hexOf bytecode, sha256 := Certify.Sha256.hexDigest bytes, codeEnd := bytecode.length },
    data := [], immutables := [], remappings := [], sourceClosureSha256 := none }

/-- The schedule map of `sched`: every MIR block starts the scheduled block of its number, the
counter (value 1) on the stack from the header on. -/
def scheduleBody : Json :=
  let block (b : Nat) : Json := Json.mkObj [("block", b), ("continues", Json.null), ("floating", false),
    ("layout", Json.arr (if b == 0 then #[] else #[Json.mkObj [("value", (1 : Nat))]])), ("start", toJson [b, 0])]
  Json.mkObj [("contract", "CutLoop"), ("functions", Json.arr #[Json.mkObj [
    ("blocks", Json.arr ((List.range 4).toArray.map block)), ("calls", Json.arr #[]), ("entry", Json.null),
    ("function", (0 : Nat)), ("rebuilt", false), ("returns", false), ("unsupported", Json.null)]])]

/-- A `certify_request` body for the run `name`, naming `docs` (kind, path, SHA-256), its source the
stage manifest. The tier `compiled`: no caller route to evaluate. -/
def request (name : String) (docs : List (String × String × String)) (manifestSha : String) : Json :=
  Json.mkObj [("any_caller", false), ("constructor_args", Json.arr #[]),
    ("constructor_widths", Json.arr #[]), ("contract", "CutLoop"),
    ("documents", Json.arr (docs.toArray.map fun (k, p, s) =>
      Json.mkObj [("kind", k), ("path", p), ("sha256", s)])),
    ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (2000000 : Nat)), ("max_rec_depth", Json.null)]),
    ("module", s!"Certified.{name}"), ("name", name), ("negative", Json.null),
    ("report", "lean_report.json"), ("routes", Json.arr #[]),
    ("source", Json.mkObj [("path", "gen/CutLoop/stages.json"), ("sha256", manifestSha)]),
    ("source_closure_sha256", Json.null), ("succeeds_witness", Json.null), ("tier", "compiled")]

/-- Writes `text` to `d / file` and returns its SHA-256. -/
def put (d : System.FilePath) (file text : String) : IO String := do
  if let some p := (d / file).parent then IO.FS.createDirAll p
  IO.FS.writeFile (d / file) text
  return Certify.Sha256.hexDigest text.toUTF8

/-- Writes a run's documents into `d`: its three stages, the stage manifest (the row of `Evm1.json`
with `evm1Sha` when given), the schedule map when `schedule`, and the request of the run `name`. -/
def putRun (d : System.FilePath) (name : String) (s0 ss s1 : Certify.Data.StageProgram) (schedule : Bool)
    (evm1Sha : Option String := none) : IO Unit := do
  let g := "gen/CutLoop/"
  let h0 ← put d (g ++ "Stage0.json") (stageText 0 "lower-evm-shaped" s0)
  let hs ← put d (g ++ "Sched.json") (stageText 0 "stack-schedule" ss)
  let h1 ← put d (g ++ "Evm1.json") (stageText 1 "cfg-simplify-early" s1)
  let m ← put d (g ++ "stages.json")
    (Certify.Schema.documentText "stage_manifest" (toJson (manifest h0 hs (evm1Sha.getD h1))))
  let sch ← if schedule then do
      let h ← put d (g ++ "schedule.json") (Certify.Schema.documentText "schedule" scheduleBody)
      pure [("schedule", g ++ "schedule.json", h)]
    else pure []
  discard <| put d "certify_request.json"
    (Certify.Schema.documentText "certify_request" (request name ([("stage_manifest", g ++ "stages.json", m)] ++ sch) m))

/-- Writes every document: the looping run in the scratch package (with its lakefile), the
loop-free run, and the looping run whose manifest row of `Evm1.json` has another document's digest. -/
def writeDocs : IO Unit := do
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll pkg
  IO.FS.writeFile (pkg / "lakefile.lean") "import Lake\nopen Lake DSL\n\npackage scratch\n"
  putRun runDir "cut_loop" (.mir stage0) (.sched sched) (.evm evm1) true
  putRun (dir / "free") "cut_free" (.mir freeStage0) (.sched freeEvm) (.evm freeEvm) false
  putRun (dir / "digest") "cut_digest" (.mir stage0) (.sched sched) (.evm evm1) true
    (some (Certify.Sha256.hexDigest (stageText 1 "cfg-simplify-early" (.evm freeEvm)).toUTF8))

#eval writeDocs

/-! ## The plan from the documents -/

/-- The stage proofs of the plan of the request at `path`, read as `certify modules` reads it: each
module, its part and its imports; or why the plan is refused. -/
def stagePlan (path : System.FilePath) : IO Unit := do
  try
    let (req, d) ← Certify.Schema.readRequest path
    let inp ← Certify.Modules.readInputs req d
    match Certify.Modules.plan req inp with
    | .error e => IO.println s!"refused: {e}"
    | .ok ps =>
      for p in ps.filter fun p => p.part.startsWith "run_" || ["ends", "stages"].contains p.part do
        IO.println s!"{p.module} {p.part} <- {", ".intercalate p.imports.toList}"
  catch e => IO.println s!"refused: {e}"

-- The looping program: no run proof of the first lowered MIR, the later stages' cut-point proofs,
-- the final EVM IR's fixed fuel, and the composition importing exactly those.
/-- info: cut_loop.Proofs.Runs.Sched run_sched <- Certify.Stages.Part, cut_loop.gen.CutLoop.Manifest, cut_loop.gen.CutLoop.Stage0, cut_loop.gen.CutLoop.Sched, cut_loop.gen.CutLoop.Evm1
cut_loop.Proofs.Runs.Evm1 run_evm1 <- Certify.Stages.Part, cut_loop.gen.CutLoop.Manifest, cut_loop.gen.CutLoop.Stage0, cut_loop.gen.CutLoop.Sched, cut_loop.gen.CutLoop.Evm1
cut_loop.Proofs.Ends ends <- Certify.Stages.Part, cut_loop.gen.CutLoop.Manifest, cut_loop.gen.CutLoop.Stage0, cut_loop.gen.CutLoop.Sched, cut_loop.gen.CutLoop.Evm1
cut_loop.Proofs.Stages stages <- Certify.Stages.Part, cut_loop.gen.CutLoop.Manifest, cut_loop.gen.CutLoop.Stage0, cut_loop.gen.CutLoop.Sched, cut_loop.gen.CutLoop.Evm1, cut_loop.Proofs.Runs.Sched, cut_loop.Proofs.Runs.Evm1, cut_loop.Proofs.Ends
-/
#guard_msgs in #eval stagePlan (runDir / "certify_request.json")

-- The loop-free program: the plan is unchanged, a run proof of every stage and no `Ends`.
/-- info: cut_free.Proofs.Runs.Stage0 run_stage0 <- Certify.Stages.Part, cut_free.gen.CutLoop.Manifest, cut_free.gen.CutLoop.Stage0, cut_free.gen.CutLoop.Sched, cut_free.gen.CutLoop.Evm1
cut_free.Proofs.Runs.Sched run_sched <- Certify.Stages.Part, cut_free.gen.CutLoop.Manifest, cut_free.gen.CutLoop.Stage0, cut_free.gen.CutLoop.Sched, cut_free.gen.CutLoop.Evm1
cut_free.Proofs.Runs.Evm1 run_evm1 <- Certify.Stages.Part, cut_free.gen.CutLoop.Manifest, cut_free.gen.CutLoop.Stage0, cut_free.gen.CutLoop.Sched, cut_free.gen.CutLoop.Evm1
cut_free.Proofs.Stages stages <- Certify.Stages.Part, cut_free.gen.CutLoop.Manifest, cut_free.gen.CutLoop.Stage0, cut_free.gen.CutLoop.Sched, cut_free.gen.CutLoop.Evm1, cut_free.Proofs.Runs.Stage0, cut_free.Proofs.Runs.Sched, cut_free.Proofs.Runs.Evm1
-/
#guard_msgs in #eval stagePlan (dir / "free" / "certify_request.json")

-- A stage document that is not the one its manifest row names: the plan reads every stage
-- document, so it is refused before any module is planned.
/-- info: refused, naming Evm1.json: true -/
#guard_msgs in #eval show IO Unit from do
  let (req, d) ← Certify.Schema.readRequest (dir / "digest" / "certify_request.json")
  match ← (Certify.Modules.readInputs req d).toBaseIO with
  | .ok _ => IO.println "planned"
  | .error e => IO.println s!"refused, naming Evm1.json: {decide (((toString e).splitOn "Evm1.json").length > 1)}"

/-! ## The run: `certify modules`, then the stage proofs' plan entries -/

/-- What the `modules` report's probes give: the plan entries. -/
structure Probes where
  plan : Array Certify.Modules.PlanEntry
  deriving FromJson

/-- A `lean_report` body, as this test reads it. -/
structure Report where
  probes : Probes
  deriving FromJson

/-- A theorem of a part's `lean_report`: its name and status. -/
structure PartTheorem where
  name : String
  status : String
  deriving FromJson

/-- A part's `lean_report` body: its tool and theorems. -/
structure PartReport where
  tool : String
  theorems : Array PartTheorem
  deriving FromJson

/-- The report the part last run on the looping run's request wrote, in one line: a stage part's
tool and whether it checked every theorem it added (at least one), a proof part's tool and each
theorem with its status. -/
def lastPart : IO String := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (runDir / "Certify.Tests.ModulesCut.report.json")))
  let r : PartReport ← IO.ofExcept (Certify.Schema.openEnvelope "lean_report" j >>= fromJson?)
  if r.tool == "stage" then
    return s!"stage, every theorem checked: {!r.theorems.isEmpty && r.theorems.all (·.status == "checked")}"
  return s!"{r.tool} {r.theorems.toList.map fun t => (t.name, t.status)}"

/-- Runs `certify modules` on the looping run's request in the scratch package and returns the plan
probe's entries (each path relative to the scratch package). -/
def planEntries : IO (Array Certify.Modules.PlanEntry) := do
  let home ← IO.currentDir
  let code ← try
      IO.Process.setCurrentDir pkg
      let (_, c) ← IO.FS.withIsolatedStreams (Certify.Modules.main [requestRef])
      pure c
    finally
      IO.Process.setCurrentDir home
  unless code == 0 do throw (IO.userError s!"certify modules exited {code}")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (runDir / "lean_report.json")))
  let r : Report ← IO.ofExcept (Certify.Schema.openEnvelope "lean_report" j >>= fromJson?)
  return r.probes.plan

/-- Whether a plan entry is one of the stage proofs' modules this test runs. -/
def stageProof (e : Certify.Modules.PlanEntry) : Bool :=
  ["stage", "ends", "stages"].contains e.part || e.part.startsWith "run_"

-- The plan probe's stage proofs, in build order, each module's file one `#certify` line on the
-- request as the plan names it.
/-- info: cut_loop.gen.CutLoop.Stage0 stage
cut_loop.gen.CutLoop.Sched stage
cut_loop.gen.CutLoop.Evm1 stage
cut_loop.gen.CutLoop.Bytecode stage
cut_loop.gen.CutLoop.Manifest stage
cut_loop.Proofs.Runs.Sched run_sched
cut_loop.Proofs.Runs.Evm1 run_evm1
cut_loop.Proofs.Ends ends
cut_loop.Proofs.Stages stages
every file's part line names the request: true
-/
#guard_msgs in #eval show IO Unit from do
  let es := (← planEntries).filter stageProof
  let mut lines := true
  for e in es do
    IO.println s!"{e.module} {e.part}"
    let text ← IO.FS.readFile (pkg / e.path)
    unless text.endsWith s!"\n#certify {e.part} {requestRef.quote}\n" do lines := false
  IO.println s!"every file's part line names the request: {lines}"

open Elab Command in
/-- Runs each stage proof's plan entry of the looping run as the planned module's one command
does, in the plan's order, on the request as the working directory reaches it: `#certify <part>`
(a stage module's artifact named for the test, which is not that module); logs each part's report
(its tool, and each theorem with its status). -/
elab "run_planned_stage_proofs" : command => do
  let es ← (planEntries : IO _)
  let req := Syntax.mkStrLit (pkg / requestRef).toString
  let mut lines := #[]
  for e in es.filter stageProof do
    if e.part == "stage" then
      let art := Syntax.mkStrLit ((e.module.splitOn ".").getLast?.getD "")
      elabCommand (← `(command| certify_stage $req for $art))
    else
      elabCommand (← `(command| #certify $(mkIdent e.part.toName) $req))
    lines := lines.push s!"{e.module}: {← (lastPart : IO _)}"
  logInfo ("
".intercalate lines.toList)

end Certify.Tests.ModulesCut

-- Each planned part checks every theorem it adds.
/-- info: cut_loop.gen.CutLoop.Stage0: stage, every theorem checked: true
cut_loop.gen.CutLoop.Sched: stage, every theorem checked: true
cut_loop.gen.CutLoop.Evm1: stage, every theorem checked: true
cut_loop.gen.CutLoop.Bytecode: stage, every theorem checked: true
cut_loop.gen.CutLoop.Manifest: stage, every theorem checked: true
cut_loop.Proofs.Runs.Sched: stages [(SolarTV.Milestone.CutLoop.sched_segments, checked), (SolarTV.Milestone.CutLoop.sched_sim, checked), (SolarTV.Milestone.CutLoop.sched_bounded, checked), (SolarTV.Milestone.CutLoop.sched_certified, checked), (SolarTV.Milestone.CutLoop.sched_certified_back, checked)]
cut_loop.Proofs.Runs.Evm1: stages [(SolarTV.Milestone.CutLoop.evm1_segments, checked), (SolarTV.Milestone.CutLoop.evm1_sim, checked), (SolarTV.Milestone.CutLoop.evm1_bounded, checked), (SolarTV.Milestone.CutLoop.evm1_certified, checked), (SolarTV.Milestone.CutLoop.evm1_certified_back, checked)]
cut_loop.Proofs.Ends: stages [(SolarTV.Milestone.CutLoop.evm1_ends, checked)]
cut_loop.Proofs.Stages: stages [(SolarTV.Milestone.CutLoop.cut_loop_mir_to_evmir, checked), (SolarTV.Milestone.CutLoop.cut_loop_certified, checked), (SolarTV.Milestone.CutLoop.cut_loop_certified_back, checked), (SolarTV.Milestone.CutLoop.evm1_ends_within, checked)]
-/
#guard_msgs in
run_planned_stage_proofs

-- The stages are the programs' documents, defined by the stage parts.
example : Certify.Tests.ModulesCut.Gen.stage0 = Certify.Tests.ModulesCut.stage0 := rfl
example : Certify.Tests.ModulesCut.Gen.evm1 = Certify.Tests.ModulesCut.evm1 := rfl

-- Each later stage through cut points, the fixed fuel, and the composition both ways, each
-- declared and on no axiom but propext, Classical.choice and Quot.sound.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  for n in [`SolarTV.Milestone.CutLoop.sched_certified, `SolarTV.Milestone.CutLoop.sched_certified_back,
      `SolarTV.Milestone.CutLoop.evm1_certified, `SolarTV.Milestone.CutLoop.evm1_certified_back,
      `SolarTV.Milestone.CutLoop.evm1_ends, `SolarTV.Milestone.CutLoop.cut_loop_mir_to_evmir,
      `SolarTV.Milestone.CutLoop.cut_loop_certified, `SolarTV.Milestone.CutLoop.cut_loop_certified_back,
      `SolarTV.Milestone.CutLoop.evm1_ends_within] do
    unless (← getEnv).contains n do throwError "{n} is not declared"
    Certify.Stages.checkAxioms n

/-- info: SolarTV.Milestone.CutLoop.evm1_ends_within (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) :
  SolarTV.Milestone.W1.anyCall call →
    (SolarTV.EVM.Program.run o Certify.Tests.ModulesCut.Gen.evm1 call 20).isSome = true -/
#guard_msgs (whitespace := lax) in
#check SolarTV.Milestone.CutLoop.evm1_ends_within

/-- info: SolarTV.Milestone.CutLoop.cut_loop_certified_back (o : SolarTV.Machine.Oracle) :
  SolarTV.Machine.Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o
    Certify.Tests.ModulesCut.Gen.evm1 Certify.Tests.ModulesCut.Gen.stage0 SolarTV.Milestone.W1.anyCall -/
#guard_msgs (whitespace := lax) in
#check SolarTV.Milestone.CutLoop.cut_loop_certified_back

-- No run proof of the first lowered MIR was added: the plan has no module for it.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  for n in [`SolarTV.Milestone.CutLoop.stage0_ends, `SolarTV.Milestone.CutLoop.stage0_certified] do
    if (← getEnv).contains n then throwError "{n}: a run proof of the first lowered MIR"
