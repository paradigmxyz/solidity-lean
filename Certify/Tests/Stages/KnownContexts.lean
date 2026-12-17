import Certify.Tests.Stages.Support
import Certify.Tests.Stages.KnownMemSupport
import Certify.Stages.ExecPart
import Verify.LoopSource.Equiv.Counter.gen.Counter.Manifest
import Verify.LoopSource.Equiv.Counter.Proofs.Stages
import Verify.LoopSource.Equiv.Counter.gen.Counter.Bytecode

/-! # The execution route with known contexts (`knownContexts`)

`certify_execution` on an `asm_cert` of the route `knownContexts` (`AssembleCtxKnown.checkXK`, on solar's
contexts for Counter's final EVM IR with the loop checker's memory bound and known constants) reads the
certificate's gas bound at the final EVM IR's fixed fuel, the fuel the inference states it at, and
refuses a run without either: a certificate without a gas bound, and Counter's request, whose loop has
no fixed fuel. The route's assembly half (`knownAssembly` and `knownGas`, what `certify_execution`
runs on the final EVM IR at the fixed fuel) runs on Counter's certificate at the fuel 256: `check_ok`
by the kernel's evaluation of `checkXK`, `assembly` (every call whose run ends within `n` blocks runs
the bytecode to the same result from `gasBoundL cx.base n` gas on), its non-vacuity companion on a
call that succeeds, and `gas_le` (`gasBoundL cx.base 256 ≤ gas_bound`, by the kernel's evaluation),
with the certificate's `gas_bound` exactly that bound, and `assembly_gas` (the run at the fuel 256
within `gas_bound`) with its companion `assembly_gas_nonvacuous`, every hypothesis held jointly at
that fuel on a call whose run ends there with success. Refused there: the bound one below it (`gas`)
and no bound; and every path binds the bound (`knownAssembly` ends with `knownGas`), so the assembly
half without a fuel to bind it at is refused too. The certificate comes through a request that also names Counter's `interface`, and the
companion's call is the first of the candidates `runContexts` also searches (`nvCandidates`: the
ABI's calls, then `nvCalls`) that succeeds: the getter `count()`. Refused as well: the certificate
without the request's ABI (Counter's dispatcher reverts every other candidate), a certificate with
calls, one that skips a block, one whose memory bound is too low (the kernel's evaluation of `checkXK`
is `false`), and a program that reverts every call, on the same ABI (`vacuity`), while a program that
stops passes that gate.

No request here composes the route with the stages read backwards (`MemRoute.known_runs_mir`), which
needs a final EVM IR with a fixed fuel and its stage proofs; `KnownComposed.lean` runs that
composition end to end on a program and documents built in Lean. -/

-- Counter's loop has no fixed fuel: there is no fuel the inference states the gas bound at.
certify_expect_failure "no fixed fuel for the final EVM IR" in
certify_execution SolarTV.Export.Counter as counterLoop in KCE.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_request_known_contexts.json"

-- A certificate without a gas bound is refused before that.
certify_expect_failure "gas_bound is null" in
certify_execution SolarTV.Export.Counter as counterLoop in KCE0.SolarTV.Milestone.X
  stages SolarTV.Milestone.X from "Certify/Tests/Stages/fixtures/counter_request_known_contexts_gas_null.json"

certify_known_assembly SolarTV.Export.Counter evm7 in KC.X
  from "Certify/Tests/Stages/fixtures/counter_request_known_contexts.json" fuel 256

certify_axioms KC.X.check_ok

certify_axioms KC.X.assembly

certify_axioms KC.X.assembly_nonvacuous

certify_axioms KC.X.gas_le

certify_axioms KC.X.assembly_gas

certify_axioms KC.X.assembly_gas_nonvacuous

-- The gas headline's companion holds its hypotheses at the exact fuel the bound is stated at: the
-- companion's call is found at that fuel, and its run ends there with success.
example : KC.X.nv_n = KC.X.fuel := rfl

-- The execution part records the gas bound, the runs within it and their companions.
#guard (Certify.Stages.executionNames .knownContexts `N `counterLoop).map toString ==
  ["N.check_ok", "N.assembly", "N.assembly_nonvacuous", "N.gas_le", "N.assembly_gas",
   "N.assembly_gas_nonvacuous", "N.counterLoop_bytecode_run", "N.counterLoop_bytecode_run_nonvacuous",
   "N.counterLoop_bytecode_run_gas", "N.counterLoop_bytecode_run_gas_nonvacuous"]

-- The certificate's gas bound is the checker's gas at the fuel 256, exactly.
#guard KC.X.fuel == 256 && KC.X.gas_bound == 192358412 && KC.X.gas_need == KC.X.gas_bound

-- The companion's call is the ABI's first, `count()` (selector 0x06661abd) without value, whose run
-- succeeds: the call runContexts' companion takes on the same request.
#guard KC.X.nv_call.callvalue == 0 &&
  KC.X.nv_call.calldata.data.toList.map (·.toNat) == [0x06, 0x66, 0x1a, 0xbd] &&
  (SolarTV.Machine.observe KC.X.nv_call KC.X.nv_result.2 KC.X.nv_result.1).success

-- The gas bound one below the checker's gas, and none.
certify_expect_failure "gas_bound 192358411 is below the checker's gas 192358412 at the fuel 256" in
certify_known_assembly SolarTV.Export.Counter evm7 in KCG1.X
  from "Certify/Tests/Stages/fixtures/counter_request_known_contexts_gas_low.json" fuel 256

certify_expect_failure "gas_bound is null" in
certify_known_assembly SolarTV.Export.Counter evm7 in KCG2.X
  from "Certify/Tests/Stages/fixtures/counter_request_known_contexts_gas_null.json" fuel 256

-- No path runs the route without binding the gas bound: without a fuel to bind it at, the bound one
-- below the checker's gas is refused rather than left unchecked.
certify_expect_failure "binds its gas bound at a fuel, and certify_known_assembly has no fuel n" in
certify_known_assembly SolarTV.Export.Counter evm7 in KCG3.X
  from "Certify/Tests/Stages/fixtures/counter_request_known_contexts_gas_low.json"

-- Without the request's ABI the candidates are a call with value, one without data and a zero
-- selector, and Counter's dispatcher reverts each: no companion, so the route is refused.
certify_expect_failure "asm_cert: the route knownContexts: no candidate call" in
certify_known_assembly SolarTV.Export.Counter evm7 in KCNeg0.X
  from "Certify/Tests/Stages/fixtures/counter_asm_cert_known_contexts.json" fuel 256

certify_expect_failure "the route knownContexts is for code without calls" in
certify_known_assembly SolarTV.Export.Counter evm7 in KCNeg1.X
  from "Certify/Tests/Stages/fixtures/counter_asm_cert_known_contexts_calls.json" fuel 256

certify_expect_failure "the route knownContexts checks every block, so it skips none" in
certify_known_assembly SolarTV.Export.Counter evm7 in KCNeg2.X
  from "Certify/Tests/Stages/fixtures/counter_asm_cert_known_contexts_skipped.json" fuel 256

certify_expect_failure "checkXK" in
certify_known_assembly SolarTV.Export.Counter evm7 in KCNeg3.X
  from "Certify/Tests/Stages/fixtures/counter_request_known_contexts_low.json" fuel 256

-- A program that reverts every call (evm1), and one that stops (evm1s), with solar's
-- knownContexts example as their certificate and Counter's ABI calls as the candidates: no
-- companion exists for the first.
namespace Certify.Tests.Stages.KnownContexts.Tiny

def bytecode : List Nat := [0x5f, 0x5f, 0xfd]

def evm1 : SolarTV.EVM.Program.Program :=
  { blocks := [[.op (.stack (.push 0)), .op (.stack (.push 0)), .revert]] }

def evm1s : SolarTV.EVM.Program.Program := { blocks := [[.stop]] }

-- The programs' manifest: the stages and the bytecode a certificate for them names.
namespace Manifest

def stages : List (String × String × String × String) :=
  [("Evm1", "evm1", "test", String.ofList (List.replicate 64 '1')),
   ("Evm1s", "evm1s", "test", String.ofList (List.replicate 64 '2'))]

def bytecodeHex : String := "5f5ffd"

def bytecodeSha256 : String := Certify.Sha256.hexDigest ⟨#[0x5f, 0x5f, 0xfd]⟩

end Manifest

-- Solar's knownContexts example, restated for each program's stage and the bytecode.
#eval show IO Unit from do
  let src := "Certify/Tests/fixtures/v2.5/asm_cert_known_contexts.json"
  Certify.Tests.Stages.KnownMem.retarget src ".lake/build/certify-tests/known-contexts-tiny/evm1.json"
    "Evm1.json" (String.ofList (List.replicate 64 '1')) bytecode
  Certify.Tests.Stages.KnownMem.retarget src ".lake/build/certify-tests/known-contexts-tiny/evm1s.json"
    "Evm1s.json" (String.ofList (List.replicate 64 '2')) bytecode

end Certify.Tests.Stages.KnownContexts.Tiny

certify_expect_failure "asm_cert: the route knownContexts: no candidate call" in
certify_known_assembly Certify.Tests.Stages.KnownContexts.Tiny evm1 in KCV1.X
  from ".lake/build/certify-tests/known-contexts-tiny/evm1.json"
  abi "Certify/Tests/Stages/fixtures/counter_request_known_contexts.json" fuel 256

-- The gate bites on the vacuity alone: the program that stops passes it, and the checker refutes the
-- certificate, which is not this program's.
certify_expect_failure "checkXK" in
certify_known_assembly Certify.Tests.Stages.KnownContexts.Tiny evm1s in KCV2.X
  from ".lake/build/certify-tests/known-contexts-tiny/evm1s.json"
  abi "Certify/Tests/Stages/fixtures/counter_request_known_contexts.json" fuel 256
