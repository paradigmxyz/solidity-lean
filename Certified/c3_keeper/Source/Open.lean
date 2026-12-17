import Certified.c3_keeper.Source.Headline
import Verify.ShapeTrace

/-!
# Harvester: slice 1 in an open environment

The closed headline (`Source/Headline.lean`) runs the bytecode alone (`Final.Target.runWith`) under
`SitesRunR`. Here the same contract in an open environment (`Shapes.Target.runWithIn env`: other
accounts with code, the strategy among them), assuming only what `AssembleTraceCallee` names: the
environment is well formed and a callee that succeeds emits no log (`NoCalleeLogsRunIn`, design §11.9):

* `source_bytes_in`: `AssembleTraceCallee.trace_source_bytes_in_callee` for Harvester, with every
  compiler and source premise discharged; what remains is `hwf`, `hl` and the run `hrun`;
* `open_trace`: `Shapes.openTrace_of_check_callee` for Harvester: `OpenTrace` on the scope's calls
  with `EnvOk env := env.WF ∧ NoCalleeLogsRunIn` on every gas and call.
-/

namespace SolarTV.Export.c3_keeper.Harvester.SourceCheck

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleTraceCompose
open SolidCore.Refinement.Solar.AssembleTraceRunIn SolidCore.Refinement.Solar.AssembleTraceCallee
open SolidCore.Refinement.Solar.AssembleCreateRun SolidCore.Refinement.Solar.AssembleLoop

/-- The checker with calls at the end of the code (`checkCFE` at `E = code.size`). -/
theorem check_okE :
    AssembleTraceSimE.checkCFE Slice1.prog Slice1.code Slice1.cert Slice1.maxs Slice1.code.size = true := by
  rw [AssembleTraceSimE.checkCFE_size]; exact Slice1.check_ok

/-- The slice-1 check of the checked contract (`checkT1`). -/
theorem check1_of {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c) :
    checkT1 fuel mirFuel c.core stage0 abi fns .off = true := by
  rw [(deployed_of hc).1]; exact check_ok

/-- **Slice 1 for Harvester in an open environment, on one run**: every result of the exact bytecode in a
well-formed environment whose callees log nothing when they succeed, on a call of the scope at any gas
below `2 ^ 256`, is SolidCore's result under a lawful strategy, or the run halted exceptionally and
failed with nothing changed. -/
theorem source_bytes_in {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c)
    (w : Trace.W0) (codeS : List SolidCore.Solidity.Byte) {env : Shapes.TargetEnv} (hwf : env.WF)
    (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call) (hv : TValid fns [] call)
    (hl : NoCalleeLogsRunIn env gas Slice1.code call) (obs : Observable)
    (hrun : Shapes.Target.runWithIn env gas Slice1.code call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful codeS σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionallyIn env gas Slice1.code call ∧ obs.success = false ∧
        obs.storage = slotValue call.storage ∧ obs.logs = []) := by
  obtain ⟨-, d, hd⟩ := deployed_of hc
  exact trace_source_bytes_in_callee hd (by simp) (check1_of hc) check_okE Slice1.cert_creates Slice1.back
    (fun _ => SourceAsk.off) w codeS hwf gas hgas call hv trivial hl obs hrun

/-- **Harvester's open trace shape**: `Harvester` type checks, and its checked contract is `OpenTrace` on
the scope's calls, from every initial world `w0`, in every environment that is well formed and whose
callees log nothing when they succeed (on every gas and call of the scope), with the exceptional
halts as the aborts. -/
theorem open_trace (codeL : List SolidCore.Solidity.Byte) (w0 : Shapes.TargetEnv → Trace.W0) :
    ∃ c, contract? = .ok c ∧
      Shapes.OpenTrace fuel c Slice1.code codeL
        (fun env => env.WF ∧ ∀ gas, gas < 2 ^ 256 → ∀ call,
          TValid fns [] call ∧ SolarTV.Milestone.W1.anyCall call → NoCalleeLogsRunIn env gas Slice1.code call)
        w0 (fun env gas call => HaltsExceptionallyIn env gas Slice1.code call)
        (fun call => TValid fns [] call ∧ SolarTV.Milestone.W1.anyCall call)
        (fun _ _ _ _ => True) (fun _ _ _ _ => True) := by
  obtain ⟨c, hc⟩ := contract_ok
  obtain ⟨-, d, hd⟩ := deployed_of hc
  exact ⟨c, hc, Shapes.openTrace_of_check_callee hd (by simp) (check1_of hc) check_okE Slice1.cert_creates
    Slice1.back (fun _ => SourceAsk.off) codeL w0 ⟨callHT, (nonvacuous hc codeL).1, trivial⟩
    (fun _ _ _ _ _ _ _ => trivial)⟩

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.source_bytes_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_bytes_in

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.open_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms open_trace


/-! ## On a run that logs nothing (`AssembleTraceCallee.RunLogsNoneIn`)

The same shapes with the premise read off the run's end: the run logged nothing, the contract and the
callees it took back included. The program's CALLs each send the `0` a PUSH put right before them
(`pat_ok`) and the code has no CREATE2 byte (`no_create2`). -/

/-- Every CALL of the program sends the `0` a PUSH put right before it. -/
theorem pat_ok : AssembleTraceValue.patOk Slice1.prog = true := by decide +kernel

/-- The code holds no CREATE2 byte. -/
theorem no_create2 : noCreate2B Slice1.code = true := by decide +kernel

/-- **Harvester on one run that logs nothing**: every result of the exact bytecode in a well-formed
environment, on a call of the scope at any gas below `2 ^ 256`, whose run logs nothing, is SolidCore's
result under a lawful strategy, or the run halted exceptionally and failed with nothing changed. -/
theorem source_bytes_run {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c)
    (w : Trace.W0) (codeS : List SolidCore.Solidity.Byte) {env : Shapes.TargetEnv} (hwf : env.WF)
    (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call) (hv : TValid fns [] call)
    (hl : RunLogsNoneIn env gas Slice1.code call) (obs : Observable)
    (hrun : Shapes.Target.runWithIn env gas Slice1.code call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful codeS σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionallyIn env gas Slice1.code call ∧ obs.success = false ∧
        obs.storage = slotValue call.storage ∧ obs.logs = []) := by
  obtain ⟨-, d, hd⟩ := deployed_of hc
  exact trace_source_bytes_in_logsE hd (by simp) (check1_of hc) check_okE pat_ok
    (noCreate2Byte_of no_create2) Slice1.cert_creates Slice1.back (fun _ => SourceAsk.off) w codeS hwf gas
    hgas call hv trivial hl obs hrun

/-- **Harvester's open trace shape in the environments whose runs log nothing**: observable refinement
of each run, not an equivalence of call traces. -/
theorem open_trace_logs (codeL : List SolidCore.Solidity.Byte) (w0 : Shapes.TargetEnv → Trace.W0) :
    ∃ c, contract? = .ok c ∧
      Shapes.OpenTrace fuel c Slice1.code codeL
        (fun env => env.WF ∧ ∀ gas, gas < 2 ^ 256 → ∀ call,
          TValid fns [] call ∧ SolarTV.Milestone.W1.anyCall call → RunLogsNoneIn env gas Slice1.code call)
        w0 (fun env gas call => HaltsExceptionallyIn env gas Slice1.code call)
        (fun call => TValid fns [] call ∧ SolarTV.Milestone.W1.anyCall call)
        (fun _ _ _ _ => True) (fun _ _ _ _ => True) := by
  obtain ⟨c, hc⟩ := contract_ok
  obtain ⟨-, d, hd⟩ := deployed_of hc
  obtain ⟨hv, hS, -⟩ := nonvacuous hc codeL
  exact ⟨c, hc, Shapes.openTrace_of_check_logs hd (by simp) (check1_of hc) check_okE pat_ok
    (noCreate2Byte_of no_create2) Slice1.cert_creates Slice1.back (fun _ => SourceAsk.off) codeL w0
    ⟨_, hv, hS⟩ (fun _ _ _ _ _ _ _ => trivial)⟩

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.source_bytes_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_bytes_run

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.open_trace_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms open_trace_logs

end SolarTV.Export.c3_keeper.Harvester.SourceCheck
