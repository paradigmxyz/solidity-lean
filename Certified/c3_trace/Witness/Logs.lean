import Certified.c3_trace.Witness.RunEnv
import Certified.c3_trace.Open

/-!
# The reentrant run meets the per-run theorem's premise, and SolidCore explains it

`Open.source_bytes_run` asks of a run only that it log nothing (`AssembleTraceCallee.RunLogsNoneIn`):
the frame of the vault's message, run from `env`'s state, ends with no log at all, its callees' included.
The reentrant run of `RunEnv` (B calls back into the vault's `setStrategy(0x4000)`, then the vault
calls `withdraw(5)` on the new strategy) does: `rest_logs` re-evaluates the last stage of that run (from
the checkpoint `L1`) and checks the frame's logs, as `rest_check` checks its observation.

* `run_logs_none`: the premise, on the witness's environment, gas and call;
* `reentrant_source`: the companion of the headline. The reentrant run's result (success, output 7,
  strategy `0x4000`) is SolidCore's result under a lawful strategy: the per-run theorem applied to a run
  whose callee reenters the contract, every premise discharged by the kernel.
-/

namespace C3Witness

open SolarTV SolidCore.Refinement SolidCore.Refinement.Shapes SolidCore.Refinement.Generic
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State
open SolarTV.Export.c3_trace.StrategyVault

set_option maxRecDepth 100000 in
/-- From the checkpoint `L1`, the vault's frame ends with no error and no log. -/
theorem rest_logs : rfCheck (rfF (childF 3 400) 100 L1 [])
    (fun F => F.error.isNone && F.substate.logs.size == 0) = true := by
  decide +kernel

/-- **The vault's frame, run from `env`'s state, ends with no log.** -/
theorem frame_env_logs : ∃ F : E, runFrame (step .fusaka) (step_decreases .fusaka) msg0.gas
    (runner msg0.gas) (frame0 (Target.preStateIn env code call))
    (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = .ok F ∧ F.substate.logs.size = 0 := by
  obtain ⟨F, ks, hx, hp⟩ := of_rfCheck rest_logs
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  refine ⟨F, ?_, hp.2⟩
  have hst : Target.preStateIn env code call = st0H := preStateIn_env
  rw [hst]
  obtain ⟨w1, hw1⟩ := runFrame_stepsN (runner msg0.gas) 43 _ _ L0_eq
    (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
  obtain ⟨w2, hw2⟩ := stepChild_runFrame L1_eq w1
  have hrf := rfF_sound (runner msg0.gas) (childF 3 400) (childF_sound 3 400) 100 L1 [] _ _ hx
    (fun _ hf => absurd hf List.not_mem_nil) w2
  exact hw1.trans (hw2.trans hrf.1)

/-- **The premise of the per-run theorem holds on the reentrant run**: run from `env`'s state, the
vault's frame ends with no log. -/
theorem run_logs_none : SolidCore.Refinement.Solar.AssembleTraceCallee.RunLogsNoneIn env gas code call := by
  intro st' ss' hs within fr hrun _
  obtain ⟨rfl, rfl⟩ := hs.1 msg0_noTransfer
  obtain ⟨F, hF, hl⟩ := frame_env_logs
  have he : fr = F := by
    have h2 := hrun
    change runFrame (step .fusaka) (step_decreases .fusaka) msg0.gas (runner msg0.gas)
      (frame0 (Target.preStateIn env code call)) within = .ok fr at h2
    rw [hF] at h2
    exact (Except.ok.inj h2).symm
  subst he
  simpa using hl

/-- `harvestAndWithdraw()` with `strategy = B` is a call of the scope. -/
theorem call_valid : TValid SourceCheck.fns [] call :=
  ⟨⟨0xa261541f, 0⟩, by simp [SourceCheck.fns], [], [(0, 0x3000)], rfl, by simp,
    fun _ h => absurd h (List.not_mem_nil), rfl⟩

/-- **The reentrant run is SolidCore's**: the run in `env` (B calls back into the vault's
`setStrategy(0x4000)` during `harvest()`) returns the profit 7 and leaves `strategy = 0x4000`, and that
observation is SolidCore's result of the checked contract under a lawful strategy, from every initial
world. `Open.source_bytes_run` applied to the run, with `run_logs_none` for its premise. -/
theorem reentrant_source {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    (hc : SourceCheck.contract? = .ok c) (w : Trace.W0) (codeL : List SolidCore.Solidity.Byte) :
    ∃ (obs : Observable) (σS : Trace.Strategy), Target.runWithIn env gas code call = some obs ∧
      obs.success = true ∧ obs.output = word 7 ∧ obs.storage 0 = addrC ∧
      Trace.Lawful codeL σS ∧ Trace.Source.runS w σS SourceCheck.fuel c call = some obs := by
  obtain ⟨obs, hrun, hs, ho, -, h0, -, -⟩ := run_env
  rcases Open.source_bytes_run hc w codeL env_wf gas (by decide) call call_valid run_logs_none obs hrun
    with ⟨σS, hL, hsrc⟩ | ⟨-, hf, -⟩
  · exact ⟨obs, σS, hrun, hs, ho, h0, hL, hsrc⟩
  · rw [hs] at hf; cases hf

/-- info: 'C3Witness.run_logs_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_logs_none

/-- info: 'C3Witness.reentrant_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reentrant_source

end C3Witness
