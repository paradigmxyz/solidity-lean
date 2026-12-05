import Certify.Stages.Part
import verify_counter.gen.Counter.Manifest
import verify_counter.gen.Counter.Stage0
import verify_counter.gen.Counter.Mir1
import verify_counter.gen.Counter.Sched
import verify_counter.gen.Counter.Evm1
import verify_counter.gen.Counter.Evm2
import verify_counter.gen.Counter.Evm3
import verify_counter.gen.Counter.Evm4
import verify_counter.gen.Counter.Evm5
import verify_counter.gen.Counter.Evm6
import verify_counter.gen.Counter.Evm7
import verify_counter.gen.Counter.Evm8
import verify_counter.gen.Counter.Evm9
import verify_counter.gen.Counter.Evm10
import verify_counter.gen.Counter.Evm11
import verify_counter.gen.Counter.Bytecode

/-! Tests of the cut-point stage proofs (`Certify.Stages.Cut`) on verify_counter's committed export,
whose programs loop: the documents `certify negatives export` writes for it (the stage documents with
their block labels, the stage manifest and the schedule map) under fixtures/verify_counter. -/

open Lean

/-- The functions of a `schedule` body, decoded once to edit them. -/
structure ScheduleFunctions where
  functions : Array Json
  deriving FromJson

/-- A scheduled function's fields but its `calls`. -/
structure FunctionWithoutCalls where
  function : Json
  entry : Json
  returns : Json
  rebuilt : Json
  unsupported : Json
  blocks : Json
  deriving FromJson, ToJson

/-- A theorem of a `lean_report`, as these tests read it. -/
structure ReportTheorem where
  name : String
  status : String
  deriving FromJson

/-- A `lean_report` body's theorems. -/
structure ReportTheorems where
  theorems : Array ReportTheorem
  deriving FromJson

-- The schedule map is read as the schema's readers read it, by its form (in `readChecked`) and by
-- `Schedule.ofJson`: the fixture reads, with the block of @bump that was not emitted (`start` null);
-- a slot written as the drafts' symbol (`"v3"` for `{"value": 3}`), a function without its `calls`
-- and a `start` that is not a pair are refused by both.
/-- info: [true, true, true, true, true] -/
#guard_msgs in #eval show IO Unit from do
  let p : System.FilePath := "Certify/Tests/Stages/fixtures/verify_counter/stages/schedule.json"
  let b ← Certify.Schema.readChecked p "schedule" (Certify.Sha256.hexDigest (← IO.FS.readBinFile p))
  let fs := (← IO.ofExcept (fromJson? b : Except String ScheduleFunctions)).functions
  let some f0 := fs[0]? | throw (IO.userError "no functions")
  let withF (f : Json) : Json := b.setObjVal! "functions" (.arr (#[f] ++ fs.extract 1 fs.size))
  let block (start layout : Json) : Json := withF (f0.setObjVal! "blocks" (.arr #[Json.mkObj [("block", (0 : Nat)),
    ("start", start), ("layout", layout), ("floating", true), ("continues", Json.null)]]))
  let sym := block (toJson [(0 : Nat), 0]) (toJson ["v3"])
  let short := block (toJson [(0 : Nat)]) (Json.arr #[])
  let noCalls := withF (toJson (← IO.ofExcept (fromJson? f0 : Except String FunctionWithoutCalls)))
  let refused (j : Json) : Bool :=
    (Certify.Schema.checkForm "schedule" Certify.Schema.Form.schedule j).toBool == false &&
      (Certify.Stages.Cut.Schedule.ofJson j).toBool == false
  let s ← IO.ofExcept (Certify.Stages.Cut.Schedule.ofJson b)
  IO.println [true, s.functions.any (·.blocks.any (·.start.isNone)), refused sym, refused noCalls, refused short]

-- A run equation at a fixed fuel is no stage proof of a program with a back edge.
/-- error: {"kind":"stage_check","message":"evm10: its program has a back edge: a run equation at a fixed fuel holds of programs that differ past the fuel, so the stage is proved through cut points (certify_stage_cut), not by a run at fixed fuel","ok":false} -/
#guard_msgs in
certify_stage_run SolarTV.Export.Counter evm11 in Certify.Tests.Cut.Run

-- The lowered MIR pass through cut points: its headers, related with the facts the code checks
-- there (a storage word, memory words).
certify_stage_cut SolarTV.Export.Counter mir1 in Certify.Tests.Cut from "Certify/Tests/Stages/fixtures/verify_counter/certify_request.json"

/-- info: 'Certify.Tests.Cut.mir1_certified_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Certify.Tests.Cut.mir1_certified_back

-- On the cut-point route the stage part is the cut-point proof.
#certify run_evm11 "Certify/Tests/Stages/fixtures/verify_counter/certify_request.json"

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let p : System.FilePath := "Certify/Tests/Stages/fixtures/verify_counter/Certify.Tests.Stages.Cut.report.json"
  let s ← IO.FS.readFile p
  IO.FS.removeFile p
  let r : ReportTheorems ← IO.ofExcept (Json.parse s >>= Certify.Schema.openEnvelope "lean_report" >>= fromJson?)
  IO.println (r.theorems.any fun t => t.name == "SolarTV.Milestone.VerifyCounter.evm11_certified" &&
    t.status == "checked")

/-- info: SolarTV.Milestone.VerifyCounter.evm11_certified (o : SolarTV.Machine.Oracle) :
  SolarTV.Machine.Certified SolarTV.EVM.Program.layer SolarTV.EVM.Program.layer o SolarTV.Export.Counter.evm10
    SolarTV.Export.Counter.evm11 SolarTV.Milestone.W1.anyCall -/
#guard_msgs (whitespace := lax) in #check SolarTV.Milestone.VerifyCounter.evm11_certified
