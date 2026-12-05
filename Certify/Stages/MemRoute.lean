import SolidCore.Refinement.Solar.AssembleCtxKnown
import SolidCore.Refinement.Solar.AssembleCtxMemSim
import SolidCore.Refinement.Solar.RunOracle
import Verify.Gas.Mem.Bound

/-! # The execution routes with known contexts and with bounded memory

The statements `certify_execution` makes for an `asm_cert` of the routes `knownContexts`
(`AssembleCtxKnown.checkXK`) and `boundedMemory` (`AssembleCtxMem.checkXM`), proved once here for every
program, certificate and call:

* `known_runs`: for a program `checkXK` accepts, every call whose SolarTV run ends within `n` blocks runs
  the exact bytecode, from `gasBoundL cx.base n` gas on, to SolarTV's result (`forward_of_checkXK`);
  `known_runs_mir` the same against the first lowered MIR, through the stages read backwards.
* `MemRuns`, the per-call premise of the bounded route: SolarTV's run of the call ends within the
  bound's block fuel (`Verify.Gas.Mem.blockFuel`) and every memory access it makes ends within the
  bound's `memTop`. The route never assumes it: a contract's own proof module states it, for the calls
  it covers, and `certify_execution` names that theorem (`premise`) or refuses.
* `mem_runs`: for a program `checkXM D` accepts, whose base memory bound is at most the bound's `base`,
  every call that meets `MemRuns` and whose `memTop` is within `2 ^ 32` bytes runs the exact bytecode,
  from its own gas `Verify.Gas.Mem.callGasM cx.base m call` on, to SolarTV's result
  (`forward_of_checkXM` at `T := 32 * words (memTop m call)`, which costs the same gas: `memoryGasCost_round`,
  and `Verify.Gas.Mem.callGasM_eq`); `mem_runs_mir` against the first lowered MIR.
* `known_success` and `mem_success`: the same at a concrete call whose run ends with success, the
  non-vacuity companions' witnesses. -/

namespace Certify.Stages.MemRoute

open SolarTV SolarTV.Machine
open SolidCore.Refinement.Solar SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.AssembleCtx
open Verify.Gas.Mem

/-- The start of a run of `call`. -/
abbrev init (call : Call) : Nat × List Word × State := (0, [], State.initial call)

/-- SolarTV's result of a run that ends within `n` blocks. -/
theorem evmir_run_of_hit {o : Oracle} {call : Call} {p : SolarTV.EVM.Program.Program} {n : Nat}
    {r : Halt × State} (hit : iterate (SolarTV.EVM.Program.block o call p) n (init call) = some r) :
    (SolarTV.evmirSem o).run p call = some (observe call r.2 r.1) := by
  change (SolarTV.EVM.Program.layer.result o p call).map _ = _
  rw [SolarTV.EVM.Program.layer.result_of_ends ⟨n, hit⟩]
  rfl

/-- **The route `knownContexts`**: a call whose run ends within `n` blocks runs the bytecode, from
`gasBoundL cx.base n` gas on, to SolarTV's result. -/
theorem known_runs {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known}
    (hc : AssembleCtxKnown.checkXK p code cx kn = true) (o : Oracle) (ho : cx.base.env = true → OracleOk o)
    (he : cx.base.reads = true → EnvOk o) (call : Call) (n : Nat)
    (ends : ∃ r, iterate (SolarTV.EVM.Program.block o call p) n (init call) = some r)
    {gas : Nat} (hg : gasBoundL cx.base n ≤ gas) :
    ∃ obs, (SolarTV.evmirSem o).run p call = some obs ∧
      SolidCore.Refinement.Final.Target.runWith gas code call = some obs := by
  obtain ⟨r, hit⟩ := ends
  exact ⟨_, evmir_run_of_hit hit, AssembleCtxKnown.forward_of_checkXK hc o ho he call n r hit hg⟩

/-- `known_runs` against the first lowered MIR, through the stages read backwards. -/
theorem known_runs_mir {stage0 : SolarTV.MIR.Lowered.moduleLayer.Prog} {S : Call → Prop}
    {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p stage0 S)
    (hc : AssembleCtxKnown.checkXK p code cx kn = true) (o : Oracle) (ho : cx.base.env = true → OracleOk o)
    (he : cx.base.reads = true → EnvOk o) (call : Call) (hs : S call) (n : Nat)
    (ends : ∃ r, iterate (SolarTV.EVM.Program.block o call p) n (init call) = some r)
    {gas : Nat} (hg : gasBoundL cx.base n ≤ gas) :
    ∃ obs, (SolarTV.mirSem o).run stage0 call = some obs ∧
      SolidCore.Refinement.Final.Target.runWith gas code call = some obs := by
  obtain ⟨obs, hr, hw⟩ := known_runs hc o ho he call n ends hg
  exact ⟨obs, stage_of_certified (back o) call hs obs hr, hw⟩

/-- `known_runs` at a call whose run ends with success. -/
theorem known_success {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known}
    (hc : AssembleCtxKnown.checkXK p code cx kn = true) (o : Oracle) (ho : OracleOk o) (he : EnvOk o)
    (call : Call) (n : Nat) (r : Halt × State)
    (hit : iterate (SolarTV.EVM.Program.block o call p) n (init call) = some r)
    (hs : (observe call r.2 r.1).success = true) :
    ∃ obs, obs.success = true ∧ (SolarTV.evmirSem o).run p call = some obs ∧
      SolidCore.Refinement.Final.Target.runWith (gasBoundL cx.base n) code call = some obs :=
  ⟨_, hs, evmir_run_of_hit hit,
    AssembleCtxKnown.forward_of_checkXK hc o (fun _ => ho) (fun _ => he) call n r hit (Nat.le_refl _)⟩

/-- `known_success` against the first lowered MIR. -/
theorem known_success_mir {stage0 : SolarTV.MIR.Lowered.moduleLayer.Prog} {S : Call → Prop}
    {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p stage0 S)
    (hc : AssembleCtxKnown.checkXK p code cx kn = true) (o : Oracle) (ho : OracleOk o) (he : EnvOk o)
    (call : Call) (hs : S call) (n : Nat) (r : Halt × State)
    (hit : iterate (SolarTV.EVM.Program.block o call p) n (init call) = some r)
    (hsucc : (observe call r.2 r.1).success = true) :
    ∃ obs, obs.success = true ∧ (SolarTV.mirSem o).run stage0 call = some obs ∧
      SolidCore.Refinement.Final.Target.runWith (gasBoundL cx.base n) code call = some obs := by
  obtain ⟨obs, h1, h2, h3⟩ := known_success hc o ho he call n r hit hsucc
  exact ⟨obs, h1, stage_of_certified (back o) call hs obs h2, h3⟩

/-- `known_success` from any gas at least the checker's gas at the run's fuel: a gas bound stated at
that fuel. -/
theorem known_success_gas {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known}
    (hc : AssembleCtxKnown.checkXK p code cx kn = true) (o : Oracle) (ho : OracleOk o) (he : EnvOk o)
    (call : Call) (n : Nat) (r : Halt × State)
    (hit : iterate (SolarTV.EVM.Program.block o call p) n (init call) = some r)
    (hs : (observe call r.2 r.1).success = true) {gas : Nat} (hg : gasBoundL cx.base n ≤ gas) :
    ∃ obs, obs.success = true ∧ (SolarTV.evmirSem o).run p call = some obs ∧
      SolidCore.Refinement.Final.Target.runWith gas code call = some obs :=
  ⟨_, hs, evmir_run_of_hit hit,
    AssembleCtxKnown.forward_of_checkXK hc o (fun _ => ho) (fun _ => he) call n r hit hg⟩

/-- `known_success_gas` against the first lowered MIR. -/
theorem known_success_gas_mir {stage0 : SolarTV.MIR.Lowered.moduleLayer.Prog} {S : Call → Prop}
    {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p stage0 S)
    (hc : AssembleCtxKnown.checkXK p code cx kn = true) (o : Oracle) (ho : OracleOk o) (he : EnvOk o)
    (call : Call) (hs : S call) (n : Nat) (r : Halt × State)
    (hit : iterate (SolarTV.EVM.Program.block o call p) n (init call) = some r)
    (hsucc : (observe call r.2 r.1).success = true) {gas : Nat} (hg : gasBoundL cx.base n ≤ gas) :
    ∃ obs, obs.success = true ∧ (SolarTV.mirSem o).run stage0 call = some obs ∧
      SolidCore.Refinement.Final.Target.runWith gas code call = some obs := by
  obtain ⟨obs, h1, h2, h3⟩ := known_success_gas hc o ho he call n r hit hsucc hg
  exact ⟨obs, h1, stage_of_certified (back o) call hs obs h2, h3⟩

/-! ## Bounded memory -/

/-- **The per-call premise of the route `boundedMemory`**: SolarTV's run of `call` through `p` ends
within the bound's block fuel, and every memory access of it ends within the bound's `memTop`. -/
def MemRuns (o : Oracle) (call : Call) (p : SolarTV.EVM.Program.Program) (m : MemBound) : Prop :=
  (∃ r, iterate (SolarTV.EVM.Program.block o call p) (blockFuel m call) (init call) = some r) ∧
    AssembleCtxMem.reachRun o call p (blockFuel m call) (init call) ≤ memTop m call

theorem le_round (t : Nat) : t ≤ 32 * words t := by unfold words; omega

/-- Memory's price rounds its size up to whole words, so the rounded bound costs the same. -/
theorem memoryGasCost_round (t : Nat) :
    EthLib.Execution.Evm.memoryGasCost (32 * words t) = EthLib.Execution.Evm.memoryGasCost t := by
  have h : EthLib.Execution.Evm.wordCount (32 * words t) = EthLib.Execution.Evm.wordCount t := by
    unfold EthLib.Execution.Evm.wordCount EthLib.Execution.Evm.ceil32 EthLib.Execution.Evm.WORD_BYTES words
    split <;> split <;> omega
  unfold EthLib.Execution.Evm.memoryGasCost
  rw [h]

/-- The bytecode's run at a concrete end of the bounded route: `forward_of_checkXM` at the rounded
`memTop`. -/
theorem mem_forward {D : List Nat} {p : Assemble.Program} {code : ByteArray} {cx : CtxCert}
    {kn : List Known} {m : MemBound}
    (hc : AssembleCtxMem.checkXM D p code cx kn = true) (htop : cx.base.top ≤ m.base) (o : Oracle)
    (ho : cx.base.env = true → OracleOk o) (he : cx.base.reads = true → EnvOk o) (call : Call)
    (hreach : AssembleCtxMem.reachRun o call p (blockFuel m call) (init call) ≤ memTop m call)
    (hT : memTop m call ≤ 2 ^ 32) (r : Halt × State)
    (hit : iterate (SolarTV.EVM.Program.block o call p) (blockFuel m call) (init call) = some r)
    {gas : Nat} (hg : callGasM cx.base m call ≤ gas) :
    SolidCore.Refinement.Final.Target.runWith gas code call = some (observe call r.2 r.1) := by
  have hround := le_round (memTop m call)
  have hbm : m.base ≤ memTop m call := by unfold memTop topAt; omega
  have hw32 : words (memTop m call) ≤ words (2 ^ 32) := words_mono hT
  have h27 : words (2 ^ 32) = 2 ^ 27 := by decide
  refine AssembleCtxMem.forward_of_checkXM hc o ho he call _ r hit (T := 32 * words (memTop m call))
    (by omega) (by omega) (by omega) (Nat.le_trans hreach hround) ?_
  show 22100 * (blockFuel m call * bmax cx.base) +
    EthLib.Execution.Evm.memoryGasCost (32 * words (memTop m call)) ≤ gas
  rw [memoryGasCost_round]
  exact hg

/-- **The route `boundedMemory`**: a call that meets the per-call premise and whose memory bound is
within `2 ^ 32` bytes runs the bytecode, from its own gas `callGasM cx.base m call` on, to SolarTV's
result. -/
theorem mem_runs {D : List Nat} {p : Assemble.Program} {code : ByteArray} {cx : CtxCert}
    {kn : List Known} {m : MemBound}
    (hc : AssembleCtxMem.checkXM D p code cx kn = true) (htop : cx.base.top ≤ m.base) (o : Oracle)
    (ho : cx.base.env = true → OracleOk o) (he : cx.base.reads = true → EnvOk o) (call : Call)
    (hm : MemRuns o call p m) (hT : memTop m call ≤ 2 ^ 32) {gas : Nat} (hg : callGasM cx.base m call ≤ gas) :
    ∃ obs, (SolarTV.evmirSem o).run p call = some obs ∧
      SolidCore.Refinement.Final.Target.runWith gas code call = some obs := by
  obtain ⟨⟨r, hit⟩, hreach⟩ := hm
  exact ⟨_, evmir_run_of_hit hit, mem_forward hc htop o ho he call hreach hT r hit hg⟩

/-- `mem_runs` against the first lowered MIR, through the stages read backwards. -/
theorem mem_runs_mir {stage0 : SolarTV.MIR.Lowered.moduleLayer.Prog} {S : Call → Prop}
    {D : List Nat} {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known} {m : MemBound}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p stage0 S)
    (hc : AssembleCtxMem.checkXM D p code cx kn = true) (htop : cx.base.top ≤ m.base) (o : Oracle)
    (ho : cx.base.env = true → OracleOk o) (he : cx.base.reads = true → EnvOk o) (call : Call) (hs : S call)
    (hm : MemRuns o call p m) (hT : memTop m call ≤ 2 ^ 32) {gas : Nat} (hg : callGasM cx.base m call ≤ gas) :
    ∃ obs, (SolarTV.mirSem o).run stage0 call = some obs ∧
      SolidCore.Refinement.Final.Target.runWith gas code call = some obs := by
  obtain ⟨obs, hr, hw⟩ := mem_runs hc htop o ho he call hm hT hg
  exact ⟨obs, stage_of_certified (back o) call hs obs hr, hw⟩

/-- `mem_runs` at a call whose run, at the bound's block fuel, ends with success. -/
theorem mem_success {D : List Nat} {p : Assemble.Program} {code : ByteArray} {cx : CtxCert}
    {kn : List Known} {m : MemBound}
    (hc : AssembleCtxMem.checkXM D p code cx kn = true) (htop : cx.base.top ≤ m.base) (o : Oracle)
    (ho : OracleOk o) (he : EnvOk o) (call : Call) (hm : MemRuns o call p m) (hT : memTop m call ≤ 2 ^ 32)
    (r : Halt × State)
    (hit : iterate (SolarTV.EVM.Program.block o call p) (blockFuel m call) (init call) = some r)
    (hs : (observe call r.2 r.1).success = true) :
    ∃ obs, obs.success = true ∧ (SolarTV.evmirSem o).run p call = some obs ∧
      SolidCore.Refinement.Final.Target.runWith (callGasM cx.base m call) code call = some obs :=
  ⟨_, hs, evmir_run_of_hit hit,
    mem_forward hc htop o (fun _ => ho) (fun _ => he) call hm.2 hT r hit (Nat.le_refl _)⟩

/-- `mem_success` against the first lowered MIR. -/
theorem mem_success_mir {stage0 : SolarTV.MIR.Lowered.moduleLayer.Prog} {S : Call → Prop}
    {D : List Nat} {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known} {m : MemBound}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p stage0 S)
    (hc : AssembleCtxMem.checkXM D p code cx kn = true) (htop : cx.base.top ≤ m.base) (o : Oracle)
    (ho : OracleOk o) (he : EnvOk o) (call : Call) (hs : S call) (hm : MemRuns o call p m)
    (hT : memTop m call ≤ 2 ^ 32) (r : Halt × State)
    (hit : iterate (SolarTV.EVM.Program.block o call p) (blockFuel m call) (init call) = some r)
    (hsucc : (observe call r.2 r.1).success = true) :
    ∃ obs, obs.success = true ∧ (SolarTV.mirSem o).run stage0 call = some obs ∧
      SolidCore.Refinement.Final.Target.runWith (callGasM cx.base m call) code call = some obs := by
  obtain ⟨obs, h1, h2, h3⟩ := mem_success hc htop o ho he call hm hT r hit hsucc
  exact ⟨obs, h1, stage_of_certified (back o) call hs obs h2, h3⟩

end Certify.Stages.MemRoute
