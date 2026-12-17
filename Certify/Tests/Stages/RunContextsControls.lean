import Certify.Tests.Stages.Support
import Verify.LoopSource.Equiv.Counter.gen.Counter.Manifest
import Verify.LoopSource.Equiv.Counter.Proofs.Stages
import Verify.LoopSource.Equiv.Counter.gen.Counter.Bytecode
import SolidCore.Refinement.Solar.AssembleCtxRunControls

/-! # Refusing controls of the execution route with contexts (`runContexts`)

Each control is Counter's accepted `runContexts` certificate (`RunContexts.lean`) with one field
changed, and must be refused by that field's own check:

* a certificate that states a gas bound, known constants or frames, which the route never reads
  (it checks every gas below `2 ^ 256` with the contexts alone);
* a certificate without contexts, and one that skips a block (the route checks every block);
* a certificate whose `maxs` is not each block's largest context `max` (block 2's is one higher),
  which the route would otherwise read and ignore.

The Lean port of the context inference refuses the twins of the two-call example whose callee
returns to a computed word or a loaded one (`AssembleCtxRunControls.progC`, `progL`), with its named
reason, and still infers the accepted twin. -/

certify_expect_failure "asm_cert: the route runContexts states no gas bound" in
certify_execution SolarTV.Export.Counter as counterLoop in RCC1.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_asm_cert_run_contexts_gas.json"

certify_expect_failure "asm_cert: the route runContexts takes no knowns" in
certify_execution SolarTV.Export.Counter as counterLoop in RCC2.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_asm_cert_run_contexts_knowns.json"

certify_expect_failure "asm_cert: the route runContexts takes no frames" in
certify_execution SolarTV.Export.Counter as counterLoop in RCC3.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_asm_cert_run_contexts_frames.json"

certify_expect_failure "asm_cert: the route runContexts without ctxs" in
certify_execution SolarTV.Export.Counter as counterLoop in RCC4.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_asm_cert_run_contexts_noctxs.json"

certify_expect_failure "asm_cert: the route runContexts checks every block, so it skips none" in
certify_execution SolarTV.Export.Counter as counterLoop in RCC5.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_asm_cert_run_contexts_skipped.json"

certify_expect_failure "asm_cert: the route runContexts: maxs" in
certify_execution SolarTV.Export.Counter as counterLoop in RCC6.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_asm_cert_run_contexts_maxs.json"

namespace Certify.Tests.Stages.RunContextsControls

open SolidCore.Refinement.Solar

/-- A bytecode as the inference reads it. -/
def codeNats (c : ByteArray) : Array Nat := c.data.map (·.toNat)

-- The inference refuses a callee that returns to a computed word, and one that returns to a word
-- it loads from memory, with its named reason.
#guard match Certify.Stages.inferCtx AssembleCtxRunControls.progC (codeNats AssembleCtxRunControls.codeC) with
  | .error e => e.kind == "context" && e.block == some 3 && e.message == "block 3: a dynamic jump to an unknown word"
  | .ok _ => false

#guard match Certify.Stages.inferCtx AssembleCtxRunControls.progL (codeNats AssembleCtxRunControls.codeL) with
  | .error e => e.kind == "context" && e.block == some 3 && e.message == "block 3: a dynamic jump to an unknown word"
  | .ok _ => false

-- The gate bites: the accepted twin is inferred, with a block in two contexts.
#guard match Certify.Stages.inferCtx AssembleCtxExample.prog (codeNats AssembleCtxExample.code) with
  | .ok d => d.ctxs.any fun row => 2 ≤ row.length
  | .error _ => false

end Certify.Tests.Stages.RunContextsControls

/-! ## A program that always reverts

A companion needs a call on which the bytecode's run succeeds. `RCRevert.prog` (PUSH0 PUSH0 REVERT)
reverts on every call, so no call the companion tries succeeds, Counter's ABI calls included, and
the route is refused with kind `vacuity` before it declares anything. Its twin `RCReturn.prog`
(PUSH0 PUSH0 RETURN) returns on every call and gets its companion on the same calls, so the
refusal is the reverting run's. Both certificates are the context inference's. -/

namespace Certify.Tests.Stages.RunContextsControls

open Lean Elab Command

/-- `certify_ctx_assembly_inferred G p in N abi req`: the execution route with contexts on the EVM IR
`G.p` and the bytecode `G.bytecode`, on the context inference's certificate, with the calls of the
request `req`'s ABI. -/
syntax (name := certifyCtxAssemblyInferred)
  "certify_ctx_assembly_inferred " ident ident " in " ident " abi " str : command

@[command_elab certifyCtxAssemblyInferred] def elabCtxAssemblyInferred : CommandElab := fun stx => do
  let `(certify_ctx_assembly_inferred $gen $p in $ns abi $req) := stx | throwUnsupportedSyntax
  let prog ← Certify.Stages.evalIn SolarTV.EVM.Program.Program (gen.getId ++ p.getId)
  let bytes ← Certify.Stages.evalIn (List Nat) (gen.getId ++ `bytecode)
  let c ← Certify.Stages.liftFailure (Certify.Stages.inferCtx prog bytes.toArray)
  let maxs := c.ctxs.map fun row => row.foldl (fun m x => Nat.max m x.max) 0
  let cert : Certify.Stages.CertData :=
    { offsets := c.offsets, needs := [], top := c.top, turned := c.turned, costs := c.costs,
      types := [], rets := c.rets, env := c.env, reads := c.reads, maxs }
  let d : Certify.Stages.AsmCertDoc :=
    { route := .runContexts, calls := c.calls, creates := false, ctxs := some c.ctxs, cert }
  Certify.Stages.ctxAssembly gen.getId ns.getId (gen.getId ++ p.getId) d
    (← Certify.Stages.requestCalls req.getString)

end Certify.Tests.Stages.RunContextsControls

namespace RCRevert

/-- PUSH0 PUSH0 REVERT. -/
def bytecode : List Nat := [0x5f, 0x5f, 0xfd]

def prog : SolarTV.EVM.Program.Program :=
  { blocks := [[.op (.stack (.push 0)), .op (.stack (.push 0)), .revert]] }

end RCRevert

namespace RCReturn

/-- PUSH0 PUSH0 RETURN. -/
def bytecode : List Nat := [0x5f, 0x5f, 0xf3]

def prog : SolarTV.EVM.Program.Program :=
  { blocks := [[.op (.stack (.push 0)), .op (.stack (.push 0)), .ret]] }

end RCReturn

certify_expect_failure "asm_cert: the route runContexts: no candidate call" in
certify_ctx_assembly_inferred RCRevert prog in RCR.X
  abi "Certify/Tests/Stages/fixtures/counter_request_run_contexts.json"

certify_ctx_assembly_inferred RCReturn prog in RCT.X
  abi "Certify/Tests/Stages/fixtures/counter_request_run_contexts.json"

/-- info: 'RCT.X.assembly_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RCT.X.assembly_nonvacuous

-- The twin's companion is on the ABI's first call, the view `count()` (0x06661abd) without value,
-- which returns.
#guard RCT.X.nv_call.callvalue == 0 &&
  RCT.X.nv_call.calldata.data.toList.map (·.toNat) == [0x06, 0x66, 0x1a, 0xbd] &&
  (SolarTV.Machine.observe RCT.X.nv_call RCT.X.nv_result.2 RCT.X.nv_result.1).success

/-! ## Two stack heights and a dynamic jump on the execution route

`AssembleCtxExample.prog` calls its internal function (block 3, `x ↦ x + 1`, which returns by a
dynamic jump to the label under its argument) at two stack heights, and the context inference gives
it a `runContexts` certificate with block 3 in two contexts. The route's assembly half
(`ctxAssembly`, what `certify_execution` runs on the final EVM IR before it composes the stages read
backwards) runs on that certificate, with Counter's ABI calls as the candidates: `check_ok`,
`assembly` and its non-vacuity companion, on the first candidate, which the program returns on
whatever its calldata: its run enters every block, the callee's dynamic jump included, and the
checker with contexts and gas covers them all. -/

namespace RCTwo

/-- `AssembleCtxExample.prog`, as the final EVM IR. -/
def prog : SolarTV.EVM.Program.Program := SolidCore.Refinement.Solar.AssembleCtxExample.prog

/-- Its bytecode, `AssembleCtxExample.code`. -/
def bytecode : List Nat := SolidCore.Refinement.Solar.AssembleCtxExample.code.data.toList.map (·.toNat)

end RCTwo

certify_ctx_assembly_inferred RCTwo prog in RCE.X
  abi "Certify/Tests/Stages/fixtures/counter_request_run_contexts.json"

-- The test has something to test: a dynamic jump, and a block in two contexts.
#guard SolidCore.Refinement.Solar.AssembleCtxRunControls.hasJumpDyn RCTwo.prog
#guard SolidCore.Refinement.Solar.AssembleCtxRunControls.twoCtxs RCE.X.cx

/-- info: 'RCE.X.assembly_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RCE.X.assembly_nonvacuous

-- The companion's call is the ABI's first, `count()` (0x06661abd) without value; it succeeds, and
-- the blocks it enters include block 3, which returns by a dynamic jump.
#guard RCE.X.nv_call.callvalue == 0 &&
  RCE.X.nv_call.calldata.data.toList.map (·.toNat) == [0x06, 0x66, 0x1a, 0xbd] &&
  (SolarTV.Machine.observe RCE.X.nv_call RCE.X.nv_result.2 RCE.X.nv_result.1).success &&
  !RCE.X.nv_F.contains 3 &&
  (RCTwo.prog.blocks.getD 3 []).any (· matches .jumpDyn)
