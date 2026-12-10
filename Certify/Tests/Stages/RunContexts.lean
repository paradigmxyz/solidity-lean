import Certify.Tests.Stages.Support
import Verify.LoopSource.Equiv.Counter.gen.Counter.Manifest
import Verify.LoopSource.Equiv.Counter.Proofs.Stages
import Verify.LoopSource.Equiv.Counter.gen.Counter.Bytecode
import SolidCore.Refinement.Solar.AssembleCtxExample

/-! # The execution route with contexts (`runContexts`)

`certify_execution` on an `asm_cert` document of the route `runContexts` (the checker with contexts,
`AssembleCtx.checkX`, on the certificate solar's context inference gives for Counter's final EVM IR)
states the exact bytecode against the first lowered MIR, through the committed stages read
backwards: `check_ok` by the kernel's evaluation of `checkX`, and `counterLoop_bytecode_run` by
`withinRun_mir_of_checkX`. The certificate comes through a request that also names Counter's
`interface`. Each per-run statement has its non-vacuity companion (`assembly_nonvacuous`,
`counterLoop_bytecode_run_nonvacuous`): a call on which the exact bytecode's run ends with a
success, and the program's own run of it, which gives the same result. The call is the ABI's first,
the getter `count()` without value. Refused: the certificate without the request's ABI, on which
every call the companion tries reverts in Counter's dispatcher (kind `vacuity`); a context that
enters a block one word lower than the words it reads (the kernel's evaluation of `checkX` is
`false`); and a certificate with calls (the route is `checkX`, without calls).

The checker on an internal function called at two stack heights, which no certificate with one entry
height per block covers, is `AssembleCtxExample`: below, the Lean port of the loop checker's
inference refuses its program (the heights do not settle) while the port of the context inference
gives the certificate `AssembleCtxExample.check_ok` accepts, one context per call site. -/

certify_execution SolarTV.Export.Counter as counterLoop in RC.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_request_run_contexts.json"

/-- info: 'RC.SolarTV.Milestone.X.counterLoop_bytecode_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RC.SolarTV.Milestone.X.counterLoop_bytecode_run

/-- info: 'RC.SolarTV.Milestone.X.counterLoop_bytecode_run_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RC.SolarTV.Milestone.X.counterLoop_bytecode_run_nonvacuous

/-- info: 'RC.SolarTV.Milestone.X.assembly_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RC.SolarTV.Milestone.X.assembly_nonvacuous

-- The companion's call is `count()` (selector 0x06661abd) without value, which returns: the
-- dispatcher's blocks and the getter's are checked with gas, and the rest skipped.
#guard RC.SolarTV.Milestone.X.nv_call.callvalue == 0 &&
  RC.SolarTV.Milestone.X.nv_call.calldata.data.toList.map (·.toNat) == [0x06, 0x66, 0x1a, 0xbd] &&
  (SolarTV.Machine.observe RC.SolarTV.Milestone.X.nv_call RC.SolarTV.Milestone.X.nv_result.2
    RC.SolarTV.Milestone.X.nv_result.1).success &&
  RC.SolarTV.Milestone.X.nv_F.length < SolarTV.Export.Counter.evm7.blocks.length

-- Without the request's ABI the companion tries a call with value, one without data and a zero
-- selector, and Counter's dispatcher reverts each: no companion, so the route is refused.
certify_expect_failure "asm_cert: the route runContexts: no candidate call" in
certify_execution SolarTV.Export.Counter as counterLoop in RCNeg0.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_asm_cert_run_contexts.json"

certify_expect_failure "decide (SolidCore.Refinement.Solar.AssembleCtx.checkX evm7 code cx = true) = true →" in
certify_execution SolarTV.Export.Counter as counterLoop in RCNeg1.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_request_run_contexts_low.json"

certify_expect_failure "the route runContexts is for code without calls" in
certify_execution SolarTV.Export.Counter as counterLoop in RCNeg2.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_asm_cert_run_contexts_calls.json"

namespace Certify.Tests.Stages.RunContexts

open SolidCore.Refinement.Solar

/-- The two-call example's bytecode, as the inference reads it. -/
def exampleCode : Array Nat := AssembleCtxExample.code.data.map (·.toNat)

-- The loop checker's inference finds no entry heights for the two-call example: the heights gain
-- along the callee's return to the first call's return site.
#guard match Certify.Stages.inferRoute AssembleCtxExample.prog exampleCode with
  | .error e => e.kind == "unbounded" && e.message == "the stack heights of the final EVM IR have no bound the assembly checker accepts: the cycle bb1 -> bb3 -> bb1 gains stack words on every round; bb3 returns by a dynamic jump, which the checker sends to every return label, so a return re-enters an earlier call's return site higher"
  | .ok _ => false

/-- A certificate's contexts, every field of each, and the labels of its layout. -/
def ctxRows (rets : List Nat) (rows : List (List (Nat × Nat × List (Option Bool) ×
    List (Option (List Nat)) × List (Nat × Nat) × List Nat))) := (rets, rows)

/-- The example's certificate as `ctxRows` reads it. -/
def exampleRows (cx : AssembleCtx.CtxCert) :=
  ctxRows cx.base.rets (cx.ctxs.map (·.map fun x => (x.need, x.max, x.types, x.labs, x.succ, x.rets)))

-- The context inference's certificate is the one the kernel accepts: the example's contexts, each
-- with the labels its returns may name.
#guard match Certify.Stages.inferCtx AssembleCtxExample.prog exampleCode with
  | .ok d => ctxRows d.rets (d.ctxs.map (·.map fun x => (x.need, x.max, x.types, x.labs, x.succ, x.rets))) ==
      exampleRows AssembleCtxExample.cx
  | .error _ => false

/-- The example's certificate with the callee's second context returning to both labels. -/
def joinedRets : AssembleCtx.CtxCert :=
  { AssembleCtxExample.cx with
    ctxs := AssembleCtxExample.cx.ctxs.set 3 [AssembleCtxExample.cx.at 3 0,
      { AssembleCtxExample.calleeTwo with rets := [1, 2] }] }

-- The comparison bites on the labels: the inferred certificate is not one whose callee returns to
-- both labels, which a comparison without them would not tell apart.
#guard match Certify.Stages.inferCtx AssembleCtxExample.prog exampleCode with
  | .ok d => ctxRows d.rets (d.ctxs.map (·.map fun x => (x.need, x.max, x.types, x.labs, x.succ, x.rets))) !=
      exampleRows joinedRets &&
    d.ctxs.map (·.map fun x => (x.need, x.max, x.types, x.labs, x.succ)) ==
      joinedRets.ctxs.map (·.map fun x => (x.need, x.max, x.types, x.labs, x.succ))
  | .error _ => false

end Certify.Tests.Stages.RunContexts
