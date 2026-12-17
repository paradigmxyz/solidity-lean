import Certified.c3_trace.Source.Headline
import Verify.ShapeTrace

/-!
# StrategyVault: slice 1's open trace shape

`open_trace`: SolidCore's checked StrategyVault and its exact bytecode are `Shapes.OpenTrace` on the calls in
scope (the three getters and both CALL functions), in every environment that is well formed and whose
callees, when they succeed, emit no log (`NoCalleeLogsRunIn`, slice 1's named premise, design §11.9), with
the exceptional halts as the aborts. The specification here is the trivial one (`True`): what the bytecode
does is what SolidCore does under some lawful strategy, or an abort that changes nothing.
Every premise on the compiler's side is discharged by the kernel (`Source/Check`, `Slice1`).
-/

namespace SolarTV.Export.c3_trace.StrategyVault.Open

open SolarTV SolidCore.Refinement SolidCore.Refinement.Generic SolidCore.Refinement.Shapes
open SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleTraceCompose
open SolarTV.Export.c3_trace.StrategyVault

set_option maxRecDepth 100000 in
/-- **StrategyVault is OpenTrace** on the calls in scope, under slice 1's callee premise. -/
theorem open_trace {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : SourceCheck.contract? = .ok c)
    (codeL : List SolidCore.Solidity.Byte) (w0 : TargetEnv → Trace.W0) :
    OpenTrace SourceCheck.fuel c Slice1.code codeL
      (fun env => env.WF ∧ ∀ gas, gas < 2 ^ 256 → ∀ call,
        TValid SourceCheck.fns [] call ∧ SolarTV.Milestone.W1.anyCall call →
          AssembleTraceCallee.NoCalleeLogsRunIn env gas Slice1.code call) w0
      (fun env gas call => AssembleTraceRunIn.HaltsExceptionallyIn env gas Slice1.code call)
      (fun call => TValid SourceCheck.fns [] call ∧ SolarTV.Milestone.W1.anyCall call)
      (fun _ _ _ _ => True) (fun _ _ _ _ => True) := by
  obtain ⟨hk, d, hd⟩ := SourceCheck.deployed_of hc
  have hchk1 : checkT1 SourceCheck.fuel SourceCheck.mirFuel c.core stage0 SourceCheck.abi
      SourceCheck.fns .off = true := by
    rw [hk]; exact SourceCheck.check_ok
  have hcE : AssembleTraceSimE.checkCFE Slice1.prog Slice1.code Slice1.cert Slice1.maxs Slice1.code.size = true := by
    rw [AssembleTraceSimE.checkCFE_size]; exact Slice1.check_ok
  obtain ⟨hv, hS, -⟩ := SourceCheck.nonvacuous_call hc codeL
  exact openTrace_of_check_callee hd (by simp) hchk1 hcE Slice1.cert_creates Slice1.back
    (fun _ => SourceAsk.off) codeL w0 ⟨_, hv, hS⟩ (fun _ _ _ _ _ _ _ => trivial)

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.Open.open_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms open_trace


/-! ## On a run that logs nothing (`AssembleTraceCallee.RunLogsNoneIn`)

`open_trace` assumes `NoCalleeLogsRunIn` of every frame EthLib's runner may return at a CALL. Here the
premise is a fact of the run's end instead: the run logged nothing, the vault and the callees it took
back included. The program's CALLs each send the `0` a PUSH put right before them (`pat_ok`) and the
code has no CREATE2 byte (`no_create2`), which the kernel checks. `Witness/Logs.lean` shows the
premise on the reentrant run and applies `source_bytes_run` to it. -/

/-- Every CALL of the program sends the `0` a PUSH put right before it. -/
theorem pat_ok : AssembleTraceValue.patOk Slice1.prog = true := by decide +kernel

/-- The code holds no CREATE2 byte. -/
theorem no_create2 : AssembleTraceCallee.noCreate2B Slice1.code = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **StrategyVault on one run that logs nothing**: every result of the exact bytecode, in a
well-formed environment, on a call of the scope at any gas below `2 ^ 256`, whose run logs nothing,
is SolidCore's result under a lawful strategy, or the run halted exceptionally and failed with nothing
changed. -/
theorem source_bytes_run {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    (hc : SourceCheck.contract? = .ok c) (w : Trace.W0) (codeL : List SolidCore.Solidity.Byte)
    {env : TargetEnv} (hwf : env.WF) (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call)
    (hv : TValid SourceCheck.fns [] call)
    (hl : AssembleTraceCallee.RunLogsNoneIn env gas Slice1.code call) (obs : Observable)
    (hrun : Target.runWithIn env gas Slice1.code call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful codeL σS ∧ Trace.Source.runS w σS SourceCheck.fuel c call = some obs) ∨
      (AssembleTraceRunIn.HaltsExceptionallyIn env gas Slice1.code call ∧ obs.success = false ∧
        obs.storage = slotValue call.storage ∧ obs.logs = []) := by
  obtain ⟨hk, d, hd⟩ := SourceCheck.deployed_of hc
  have hchk1 : checkT1 SourceCheck.fuel SourceCheck.mirFuel c.core stage0 SourceCheck.abi
      SourceCheck.fns .off = true := by
    rw [hk]; exact SourceCheck.check_ok
  have hcE : AssembleTraceSimE.checkCFE Slice1.prog Slice1.code Slice1.cert Slice1.maxs Slice1.code.size = true := by
    rw [AssembleTraceSimE.checkCFE_size]; exact Slice1.check_ok
  exact AssembleTraceCallee.trace_source_bytes_in_logsE hd (by simp) hchk1 hcE pat_ok
    (AssembleTraceCallee.noCreate2Byte_of no_create2) Slice1.cert_creates Slice1.back
    (fun _ => SourceAsk.off) w codeL hwf gas hgas call hv trivial hl obs hrun

set_option maxRecDepth 100000 in
/-- **StrategyVault is OpenTrace in the environments whose runs log nothing**, on the calls in scope:
observable refinement of each run, not an equivalence of call traces. -/
theorem open_trace_logs {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : SourceCheck.contract? = .ok c)
    (codeL : List SolidCore.Solidity.Byte) (w0 : TargetEnv → Trace.W0) :
    OpenTrace SourceCheck.fuel c Slice1.code codeL
      (fun env => env.WF ∧ ∀ gas, gas < 2 ^ 256 → ∀ call,
        TValid SourceCheck.fns [] call ∧ SolarTV.Milestone.W1.anyCall call →
          AssembleTraceCallee.RunLogsNoneIn env gas Slice1.code call) w0
      (fun env gas call => AssembleTraceRunIn.HaltsExceptionallyIn env gas Slice1.code call)
      (fun call => TValid SourceCheck.fns [] call ∧ SolarTV.Milestone.W1.anyCall call)
      (fun _ _ _ _ => True) (fun _ _ _ _ => True) := by
  obtain ⟨hk, d, hd⟩ := SourceCheck.deployed_of hc
  have hchk1 : checkT1 SourceCheck.fuel SourceCheck.mirFuel c.core stage0 SourceCheck.abi
      SourceCheck.fns .off = true := by
    rw [hk]; exact SourceCheck.check_ok
  have hcE : AssembleTraceSimE.checkCFE Slice1.prog Slice1.code Slice1.cert Slice1.maxs Slice1.code.size = true := by
    rw [AssembleTraceSimE.checkCFE_size]; exact Slice1.check_ok
  obtain ⟨hv, hS, -⟩ := SourceCheck.nonvacuous_call hc codeL
  exact openTrace_of_check_logs hd (by simp) hchk1 hcE pat_ok
    (AssembleTraceCallee.noCreate2Byte_of no_create2) Slice1.cert_creates Slice1.back
    (fun _ => SourceAsk.off) codeL w0 ⟨_, hv, hS⟩ (fun _ _ _ _ _ _ _ => trivial)

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.Open.source_bytes_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_bytes_run

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.Open.open_trace_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms open_trace_logs

end SolarTV.Export.c3_trace.StrategyVault.Open
