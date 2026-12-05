import Certify.Tests.Stages.Support
import Certify.Tests.Stages.KnownMemSupport
import Certify.Stages.ExecPart
import Certify.Data.Stage

/-! # The route `knownContexts` composed with cut-point stages, at the fixed fuel

A successful production run of the execution route with known contexts, end to end: a request
whose `asm_cert` has the route `knownContexts`, a gas bound and a final EVM IR with a fixed fuel, its
stages proved through cut points and read backwards. Nothing here is solar's output: the program,
its stages and every document are Lean values of this module, written by `writeDocs` (under
`.lake/build`, never committed) before the commands read them.

* The program (`stage0`, `sched`, `evm1`, `bytecode`): a call with value reverts, any other stores
  42 at offset 0 and returns that word. The first lowered MIR branches on `callvalue ≠ 0`; the
  scheduled EVM IR jumps to the revert block; `evm1` inverts the branch (`iszero`) and merges the
  revert into the entry block, so the call that succeeds runs two blocks. No stage loops, so the
  final EVM IR's fixed fuel is `fuelOf 2 0 0 = 2` (`fixedFuel`).
* The documents: each stage's `stage` document (`Certify.Data.Stage`'s encoder, with the block labels
  and function names the cut-point proofs read), the `stage_manifest`, the `knownContexts` certificate
  (the Lean context inference `inferCtx` with `inferKnown`'s memory bound and known constants, on
  `evm1` and `bytecode`) whose `gas_bound` is the checker's gas at the fuel 2, and the
  `certify_request` naming them.
* The run: `certify_stage` defines the stages from their documents (each equal to its Lean value),
  `certify_stage_cut` proves `sched` and `evm1` through cut points, `#certify ends` the fixed fuel,
  `certify_stages_cut` composes `known_composed_certified_back`, and `#certify execution` runs the
  route on the request: `known_composed_bytecode_run_gas` and its companion at the fuel 2, the gas
  bound `gas_le`, `assembly_gas` and the companions, each recorded as checked in the execution
  report. With the fixed fuel's end proof, `every_call` drops the run's termination hypothesis:
  every call runs the bytecode within `gas_bound` to the MIR's result. The stage part picks the
  forward route for a program without loops, so the cut-point commands are called directly here;
  the execution part is the production one.

Refused: the same request with `gas_bound` one below the checker's gas (`gas`), the execution part
on a run whose stages have no composition read backwards (`stage_check`), and the route's assembly
half at a fuel the successful call does not end within, 1 (no companion, `vacuity`). -/

namespace Certify.Tests.Stages.KnownComposed

open Lean SolarTV

/-- The first lowered MIR: a call with value reverts, any other returns the word 42. -/
def stage0 : MIR.Lowered.Module :=
  { entry := 0,
    functions := [
    { blocks := [
      ⟨[], [.effect (some 0) .callvalue [], .ne 1 (.value 0) (.const 0)], .branch (.value 1) 1 2⟩,
      ⟨[], [], .revert (.const 0) (.const 0)⟩,
      ⟨[], [.effect none .mstore [.const 0, .const 42]], .ret (.const 0) (.const 32)⟩] }] }

/-- The scheduled EVM IR: the branch to the revert block, then a jump to the return block. -/
def sched : EVM.Program.Program :=
  { blocks := [
    [.effect .callvalue 0, .jumpi 1, .jump 2],
    [.op (.stack (.push 0)), .op (.stack (.push 0)), .revert],
    [.op (.stack (.push 42)), .op (.stack (.push 0)), .op .store, .op (.stack (.push 32)),
     .op (.stack (.push 0)), .ret]] }

/-- The final EVM IR: the branch inverted to the return block, the revert merged into the entry. -/
def evm1 : EVM.Program.Program :=
  { blocks := [
    [.effect .callvalue 0, .op (.stack .iszero), .jumpi 1, .op (.stack (.push 0)),
     .op (.stack (.push 0)), .revert],
    [.op (.stack (.push 42)), .op (.stack (.push 0)), .op .store, .op (.stack (.push 32)),
     .op (.stack (.push 0)), .ret]] }

/-- `evm1` assembled: CALLVALUE ISZERO PUSH1 8 JUMPI PUSH0 PUSH0 REVERT, then at 8 JUMPDEST PUSH1 42
PUSH0 MSTORE PUSH1 32 PUSH0 RETURN. -/
def bytecode : List Nat :=
  [0x34, 0x15, 0x60, 0x08, 0x57, 0x5f, 0x5f, 0xfd,
   0x5b, 0x60, 0x2a, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]

/-- The final EVM IR's fixed fuel: two blocks, no call and no loop. -/
def fuel : Nat := Certify.Stages.fuelOf evm1.blocks.length 0 0

/-- Where the documents are written: the build directory, never a committed path. -/
def dir : System.FilePath := ".lake/build/certify-tests/known_composed"

/-- The export's namespace, which the stage manifest names. -/
def genNs : String := "Certify.Tests.Stages.KnownComposed.Gen"

def bytes : ByteArray := ⟨(bytecode.map UInt8.ofNat).toArray⟩

def hexOf (xs : List Nat) : String :=
  String.join (xs.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b)
    if s.length == 1 then "0" ++ s else s)

/-- A stage's document text, as the schema's writer writes it. -/
def stageText (index : Nat) (pass : String) (p : Certify.Data.StageProgram) : String :=
  Certify.Schema.documentText "stage"
    (toJson ({ contract := "KnownComposed", index, pass, program := p } : Certify.Data.Stage))

/-- A document's text at version 2.5, which an `asm_cert` of a route 2.5 adds needs. -/
def text25 (kind : String) (body : Json) : String :=
  "{\n  \"schema\": " ++ Certify.Schema.quoteJson Certify.Schema.schemaId ++
    ",\n  \"version\": \"2.5\",\n  \"kind\": " ++ Certify.Schema.quoteJson kind ++ ",\n  \"body\": " ++
    Certify.Schema.canonical body 1 ++ "\n}\n"

/-- The stage manifest, with each stage document's SHA-256. -/
def manifest (s0 ss s1 : String) : Certify.Data.StageManifest :=
  { contract := "KnownComposed", ns := genNs, sources := [],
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
    bytecode := { hex := hexOf bytecode, sha256 := Certify.Sha256.hexDigest bytes,
                  codeEnd := bytecode.length },
    data := [], immutables := [], remappings := [], sourceClosureSha256 := none }

/-- The context inference's certificate for `evm1` and `bytecode`, and `inferKnown`'s memory bound
and known constants. -/
def inferred : Except String (Certify.Stages.CtxCertData × Certify.Stages.CertData) := do
  let c ← (Certify.Stages.inferCtx evm1 bytecode.toArray).mapError (·.message)
  let k ← (Certify.Stages.inferKnown evm1 bytecode.toArray).mapError (·.message)
  return (c, k)

/-- The checker's gas at the fixed fuel: `gasBoundL` of the certificate's base. -/
def gasNeed : Except String Nat := do
  let (c, k) ← inferred
  let base : SolidCore.Refinement.Solar.Assemble.Cert :=
    { offsets := c.offsets, needs := [], top := k.top.getD Certify.Stages.dynTop, turned := c.turned,
      costs := c.costs, rets := c.rets, env := c.env, reads := c.reads }
  return SolidCore.Refinement.Solar.AssembleLoop.gasBoundL base fuel

/-- The `knownContexts` certificate's body with the gas bound `gas`, every field written. -/
def asmCert (gas : Nat) (stageSha : String) : Except String Json := do
  let (c, k) ← inferred
  let n := c.ctxs.length
  let body : Certify.Stages.AsmCertJ :=
    { stage := "Evm1.json", stage_sha256 := stageSha, bytecode_sha256 := Certify.Sha256.hexDigest bytes,
      route := "knownContexts",
      cert := { offsets := c.offsets, needs := List.replicate n 0,
                top := toString (k.top.getD Certify.Stages.dynTop), turned := c.turned, costs := c.costs,
                types := List.replicate n [], rets := c.rets, env := c.env, reads := c.reads,
                calls := c.calls, creates := false },
      maxs := Certify.Stages.ctxMaxs c.ctxs,
      knowns := k.knowns.map (·.map (·.map (·.map toString))),
      ctxs := some (c.ctxs.map (·.map fun x =>
        { need := x.need, max := x.max, types := x.types, labs := x.labs, succ := x.succ, rets := x.rets })),
      frames := none, skipped := [], gas_bound := some (toString gas), mem := none }
  return toJson body

/-- A `certify_request` body named `name`, naming `docs` (kind, path, SHA-256), its source the stage
manifest. -/
def request (name : String) (docs : List (String × String × String)) (manifestSha : String) : Json :=
  Json.mkObj [("any_caller", false), ("constructor_args", Json.arr #[]),
    ("constructor_widths", Json.arr #[]), ("contract", "KnownComposed"),
    ("documents", Json.arr (docs.toArray.map fun (k, p, s) =>
      Json.mkObj [("kind", k), ("path", p), ("sha256", s)])),
    ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (2000000 : Nat)), ("max_rec_depth", Json.null)]),
    ("module", "Certify.Tests.Stages.KnownComposed"), ("name", name), ("negative", Json.null),
    ("report", "report.json"), ("routes", Json.arr #[]),
    ("source", Json.mkObj [("path", "stages.json"), ("sha256", manifestSha)]),
    ("source_closure_sha256", Json.null), ("succeeds_witness", Json.null), ("tier", "certified")]

/-- Writes `text` to `dir / file` and returns its SHA-256. -/
def put (file text : String) : IO String := do
  IO.FS.writeFile (dir / file) text
  return Certify.Sha256.hexDigest text.toUTF8

/-- Writes every document of the run: the stages, the stage manifest, the certificate at the
checker's gas and one below it, and the two requests. -/
def writeDocs : IO Unit := do
  IO.FS.createDirAll dir
  let s0 ← put "Stage0.json" (stageText 0 "lower-evm-shaped" (.mir stage0))
  let ss ← put "Sched.json" (stageText 0 "stack-schedule" (.sched sched))
  let s1 ← put "Evm1.json" (stageText 1 "cfg-simplify-early" (.evm evm1))
  let m ← put "stages.json" (Certify.Schema.documentText "stage_manifest" (toJson (manifest s0 ss s1)))
  let need ← IO.ofExcept gasNeed
  let a ← put "asm_cert.json" (text25 "asm_cert" (← IO.ofExcept (asmCert need s1)))
  let low ← put "asm_cert_low.json" (text25 "asm_cert" (← IO.ofExcept (asmCert (need - 1) s1)))
  let req (name asm sha : String) : String :=
    Certify.Schema.documentText "certify_request"
      (request name [("stage_manifest", "stages.json", m), ("asm_cert", asm, sha)] m)
  discard <| put "request.json" (req "known_composed" "asm_cert.json" a)
  discard <| put "request_low.json" (req "known_composed_low" "asm_cert_low.json" low)

#eval writeDocs

end Certify.Tests.Stages.KnownComposed

/-! ## The stages, from their documents -/

certify_stage ".lake/build/certify-tests/known_composed/request.json" for "Stage0"
certify_stage ".lake/build/certify-tests/known_composed/request.json" for "Sched"
certify_stage ".lake/build/certify-tests/known_composed/request.json" for "Evm1"
certify_stage ".lake/build/certify-tests/known_composed/request.json" for "Bytecode"
certify_stage ".lake/build/certify-tests/known_composed/request.json" for "Manifest"

-- The documents carry exactly the Lean values.
example : Certify.Tests.Stages.KnownComposed.Gen.stage0 = Certify.Tests.Stages.KnownComposed.stage0 := rfl
example : Certify.Tests.Stages.KnownComposed.Gen.sched = Certify.Tests.Stages.KnownComposed.sched := rfl
example : Certify.Tests.Stages.KnownComposed.Gen.evm1 = Certify.Tests.Stages.KnownComposed.evm1 := rfl
example : Certify.Tests.Stages.KnownComposed.Gen.bytecode = Certify.Tests.Stages.KnownComposed.bytecode := rfl

/-! ## The stages through cut points, the fixed fuel, and their composition read backwards -/

certify_stage_cut Certify.Tests.Stages.KnownComposed.Gen sched in SolarTV.Milestone.KnownComposed
  from ".lake/build/certify-tests/known_composed/request.json"

certify_stage_cut Certify.Tests.Stages.KnownComposed.Gen evm1 in SolarTV.Milestone.KnownComposed
  from ".lake/build/certify-tests/known_composed/request.json"

#certify ends ".lake/build/certify-tests/known_composed/request.json"

certify_stages_cut Certify.Tests.Stages.KnownComposed.Gen as known_composed in SolarTV.Milestone.KnownComposed

/-! ## The execution part on the request -/

#certify execution ".lake/build/certify-tests/known_composed/request.json"

namespace Certify.Tests.Stages.KnownComposed

open Lean

/-- A theorem of a `lean_report`, as this test reads it. -/
structure ReportTheorem where
  name : String
  status : String
  «class» : Option String
  deriving FromJson

/-- A `lean_report` body's tool and theorems. -/
structure Report where
  tool : String
  theorems : Array ReportTheorem
  deriving FromJson

-- The execution report records every theorem of the route, each checked: the gas bound `gas_le`,
-- `assembly_gas` and `<L>_bytecode_run_gas` at the fixed fuel, and every companion.
/-- info: execution [(SolarTV.Milestone.KnownComposed.check_ok, checked),
 (SolarTV.Milestone.KnownComposed.assembly, checked),
 (SolarTV.Milestone.KnownComposed.assembly_nonvacuous, checked),
 (SolarTV.Milestone.KnownComposed.gas_le, checked),
 (SolarTV.Milestone.KnownComposed.assembly_gas, checked),
 (SolarTV.Milestone.KnownComposed.assembly_gas_nonvacuous, checked),
 (SolarTV.Milestone.KnownComposed.known_composed_bytecode_run, checked),
 (SolarTV.Milestone.KnownComposed.known_composed_bytecode_run_nonvacuous, checked),
 (SolarTV.Milestone.KnownComposed.known_composed_bytecode_run_gas, checked),
 (SolarTV.Milestone.KnownComposed.known_composed_bytecode_run_gas_nonvacuous, checked)] -/
#guard_msgs (whitespace := lax) in #eval show IO Unit from do
  let p := dir / "Certify.Tests.Stages.KnownComposed.report.json"
  let s ← IO.FS.readFile p
  let r : Report ← IO.ofExcept (Json.parse s >>= Certify.Schema.openEnvelope "lean_report" >>= fromJson?)
  IO.println s!"{r.tool} {r.theorems.toList.map fun t => (t.name, t.status)}"

end Certify.Tests.Stages.KnownComposed

certify_axioms SolarTV.Milestone.KnownComposed.known_composed_certified_back
certify_axioms SolarTV.Milestone.KnownComposed.evm1_ends_within
certify_axioms SolarTV.Milestone.KnownComposed.check_ok
certify_axioms SolarTV.Milestone.KnownComposed.gas_le
certify_axioms SolarTV.Milestone.KnownComposed.assembly_gas
certify_axioms SolarTV.Milestone.KnownComposed.assembly_gas_nonvacuous
certify_axioms SolarTV.Milestone.KnownComposed.known_composed_bytecode_run
certify_axioms SolarTV.Milestone.KnownComposed.known_composed_bytecode_run_nonvacuous
certify_axioms SolarTV.Milestone.KnownComposed.known_composed_bytecode_run_gas
certify_axioms SolarTV.Milestone.KnownComposed.known_composed_bytecode_run_gas_nonvacuous

-- The gas run is stated at the fixed fuel, 2, and its companion's call is found at that fuel.
#guard SolarTV.Milestone.KnownComposed.fuel == 2 &&
  SolarTV.Milestone.KnownComposed.fuel == Certify.Tests.Stages.KnownComposed.fuel
example : SolarTV.Milestone.KnownComposed.nv_n = SolarTV.Milestone.KnownComposed.fuel := rfl

-- The certificate's gas bound is the checker's gas at that fuel, exactly.
#guard SolarTV.Milestone.KnownComposed.gas_need == SolarTV.Milestone.KnownComposed.gas_bound &&
  Certify.Tests.Stages.KnownComposed.gasNeed == .ok SolarTV.Milestone.KnownComposed.gas_bound

-- The companion's call is the call without value or data, which returns.
#guard SolarTV.Milestone.KnownComposed.nv_call.callvalue == 0 &&
  SolarTV.Milestone.KnownComposed.nv_call.calldata.size == 0 &&
  (SolarTV.Machine.observe SolarTV.Milestone.KnownComposed.nv_call
    SolarTV.Milestone.KnownComposed.nv_result.2 SolarTV.Milestone.KnownComposed.nv_result.1).success

-- The checker's gas at the fuel 2: 22100 gas per block of the costliest block's 7 items, twice,
-- and 3 for the 32 bytes of memory.
#guard Certify.Tests.Stages.KnownComposed.gasNeed == .ok 309403

-- The composed gas headline at the fixed fuel, as published.
/-- info: SolarTV.Milestone.KnownComposed.known_composed_bytecode_run_gas (o✝ : SolarTV.Machine.Oracle) :
  (SolarTV.Milestone.KnownComposed.cx.base.env = true → SolidCore.Refinement.Solar.Assemble.OracleOk o✝) →
    (SolarTV.Milestone.KnownComposed.cx.base.reads = true → SolidCore.Refinement.Solar.Assemble.EnvOk o✝) →
      ∀ (call : SolarTV.Call),
        (∃ r,
            SolarTV.Machine.iterate (SolarTV.EVM.Program.block o✝ call Certify.Tests.Stages.KnownComposed.Gen.evm1)
                SolarTV.Milestone.KnownComposed.fuel (0, [], SolarTV.Machine.State.initial call) =
              some r) →
          ∀ {gas : ℕ},
            SolarTV.Milestone.KnownComposed.gas_bound ≤ gas →
              ∃ obs,
                (SolarTV.mirSem o✝).run Certify.Tests.Stages.KnownComposed.Gen.stage0 call = some obs ∧
                  SolidCore.Refinement.Final.Target.runWith gas SolarTV.Milestone.KnownComposed.code call = some obs -/
#guard_msgs (whitespace := lax) in
#check SolarTV.Milestone.KnownComposed.known_composed_bytecode_run_gas

/-- **Every call, under every oracle**, runs the exact bytecode from `gas_bound` gas on to the first
lowered MIR's result: the end proof at the fixed fuel (`evm1_ends_within`) discharges the headline's
termination hypothesis, and the certificate reads neither the oracle nor the environment. -/
theorem Certify.Tests.Stages.KnownComposed.every_call (o : SolarTV.Machine.Oracle) (call : SolarTV.Call)
    {gas : Nat} (hg : SolarTV.Milestone.KnownComposed.gas_bound ≤ gas) :
    ∃ obs, (SolarTV.mirSem o).run Certify.Tests.Stages.KnownComposed.Gen.stage0 call = some obs ∧
      SolidCore.Refinement.Final.Target.runWith gas SolarTV.Milestone.KnownComposed.code call = some obs :=
  SolarTV.Milestone.KnownComposed.known_composed_bytecode_run_gas o
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) call
    (Option.isSome_iff_exists.mp (SolarTV.Milestone.KnownComposed.evm1_ends_within o call trivial)) hg

certify_axioms Certify.Tests.Stages.KnownComposed.every_call

/-! ## Refused -/

-- The same request with `gas_bound` one below the checker's gas at the fixed fuel.
certify_expect_failure "gas_bound 309402 is below the checker's gas 309403 at the fuel 2" in
certify_execution Certify.Tests.Stages.KnownComposed.Gen as known_composed in KCLow.SolarTV.Milestone.X
  stages SolarTV.Milestone.KnownComposed from ".lake/build/certify-tests/known_composed/request_low.json"

-- The execution part composes the cut-point stages read backwards: a run whose stages have no
-- such composition (the second request's name, `known_composed_low`, has none) is refused before
-- the route runs.
certify_expect_failure "known_composed_low_certified_back, which the run's Proofs.Stages does not declare" in
set_option certify.reportDir ".lake/build/certify-tests/known_composed/low" in
#certify execution ".lake/build/certify-tests/known_composed/request_low.json"

-- Its report records the refusal with its class, and the run's own report is left as it was.
/-- info: execution [(Certify.Tests.Stages.KnownComposed, (refused, stage_check))] -/
#guard_msgs in #eval show IO Unit from do
  let p := Certify.Tests.Stages.KnownComposed.dir / "low" / "Certify.Tests.Stages.KnownComposed.report.json"
  let r : Certify.Tests.Stages.KnownComposed.Report ← IO.ofExcept
    (Lean.Json.parse (← IO.FS.readFile p) >>= Certify.Schema.openEnvelope "lean_report" >>= Lean.fromJson?)
  IO.println s!"{r.tool} {r.theorems.toList.map fun t => (t.name, t.status, t.«class».getD "")}"

-- A fuel the call that succeeds does not end within: its run takes two blocks, so at the fuel 1 no
-- candidate ends with success and the route has no companion.
#guard
  !Certify.Stages.endsWithSuccess Certify.Tests.Stages.KnownComposed.evm1 (Certify.Stages.candCall 0 []) 1 &&
    Certify.Stages.endsWithSuccess Certify.Tests.Stages.KnownComposed.evm1 (Certify.Stages.candCall 0 []) 2

certify_expect_failure "asm_cert: the route knownContexts: no candidate call" in
certify_known_assembly Certify.Tests.Stages.KnownComposed.Gen evm1 in KCFuel.X
  from ".lake/build/certify-tests/known_composed/request.json" fuel 1

-- The run's execution report still records its ten theorems, each checked.
#guard_msgs in #eval show IO Unit from do
  let p := Certify.Tests.Stages.KnownComposed.dir / "Certify.Tests.Stages.KnownComposed.report.json"
  let r : Certify.Tests.Stages.KnownComposed.Report ← IO.ofExcept
    (Lean.Json.parse (← IO.FS.readFile p) >>= Certify.Schema.openEnvelope "lean_report" >>= Lean.fromJson?)
  unless r.tool == "execution" && r.theorems.size == 10 && r.theorems.all (·.status == "checked") do
    throw (IO.userError "the run's execution report changed")
