import Certified.c3_trace.Witness.Vault
import Certified.c3_keeper.Source.Open

/-!
# A run of Harvester's exact bytecode that meets the per-run theorem's premises

`Source/Open.source_bytes_run` asks of a run that it log nothing (`AssembleTraceCallee.RunLogsNoneIn`). Here one
run of Harvester's 478 bytes on EthLib's `processMessage`, evaluated by the kernel through the fuel mirror
`C3Witness.pmF` (`pmF_sound`):

* `env`: the strategy at Harvester's constant address `0x3a9C…6f70`, with code written by hand:
  `harvest()` returns 7, `tend()` returns 3, any other selector reverts; no log, no storage.
* `run_check` / `run_env`: `harvestAndTend()` (two CALLs) succeeds with no output and books
  `lastProfit = 7`, `totalProfit = 7`, `totalInvested = 3`; the frame ends with no error and no log.
* `run_logs_none`: the premise, read off that run (`runLogsNone_of_pmF`: the frame `processMessage` runs
  is the run's, and a frame that ends with no error is not rolled back).
* `run_source`: the companion of the headline. The run's result is SolidCore's under a lawful strategy,
  `source_bytes_run` applied to it with every premise discharged by the kernel.

The code hashes come from a table keyed by code size (`Hk`), each checked once against `keccak256`, as in
`Certified/c3_trace/Witness/Env.lean`.
-/

namespace C3KeeperWitness

-- The four kernel evaluations of the run below each take about 6 GB: one at a time.
set_option Elab.async false

open SolarTV SolidCore.Refinement SolidCore.Refinement.Shapes SolidCore.Refinement.Generic
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State
open C3Witness (E pmF runCheck of_runCheck obsOf runWithIn_of_pmF pmF_sound processMessage_frame runner
  preStateInH preStateIn_eq preStateInH_congr hE keccak_empty)
open SolarTV.Export.c3_keeper.Harvester

/-- Harvester's runtime bytecode, defined exactly as `Slice1.code` (478 bytes). -/
def code : ByteArray := ⟨(SolarTV.Export.c3_keeper.Harvester.bytecode.map UInt8.ofNat).toArray⟩

/-- The strategy: `harvest()` (`4641257d`) returns 7, `tend()` (`440368a3`) returns 3. -/
def codeK : ByteArray := ⟨#[
  0x5f, 0x35, 0x60, 0xe0, 0x1c,                                -- 0x00: selector = calldataload(0) >> 224
  0x80, 0x63, 0x46, 0x41, 0x25, 0x7d, 0x14, 0x60, 0x24, 0x57,  -- 0x05: harvest() -> 0x24
  0x63, 0x44, 0x03, 0x68, 0xa3, 0x14, 0x60, 0x1b, 0x57,        -- 0x0f: tend() -> 0x1b
  0x5f, 0x5f, 0xfd,                                            -- 0x18: revert(0, 0)
  0x5b, 0x60, 0x03, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,        -- 0x1b: return word 3
  0x5b, 0x60, 0x07, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]⟩       -- 0x24: return word 7

/-- Harvester's constant strategy address. -/
def strat : Nat := 0x3a9c8b6f1e2d4f5a6b7c8d9e0f1a2b3c4d5e6f70

def env : TargetEnv := [{ addr := strat, code := codeK, storage := [], balance := 0, nonce := 1 }]

/-- `harvestAndTend()` (`65c4f9c4`), no value, empty storage. -/
def call : Call := { calldata := ⟨#[0x65, 0xc4, 0xf9, 0xc4]⟩, callvalue := 0, storage := [] }

def gas : Nat := 200000

theorem env_wf : env.WF := by
  refine ⟨by decide, fun a ha => ?_⟩
  simp only [env, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha; refine ⟨by decide, ?_, ?_⟩ <;> simp [strat, selfAddress, callerAddress]

/-! ## The code hashes, checked once -/

def hH : Hash32 := #v[184, 125, 250, 253, 105, 4, 144, 189, 64, 224, 37, 92, 101, 252, 155, 52, 233, 68,
  236, 156, 213, 159, 124, 90, 172, 163, 60, 148, 132, 78, 141, 171]
def hK : Hash32 := #v[168, 115, 24, 76, 204, 224, 58, 186, 23, 192, 61, 240, 173, 36, 113, 102, 151, 24,
  40, 18, 247, 83, 110, 51, 188, 33, 132, 150, 113, 150, 65, 61]

set_option maxRecDepth 100000 in
theorem keccak_code : (EthLib.Cryptography.Hash.Keccak.keccak256 code : Vector UInt8 32) = hH := by
  have h : (EthLib.Cryptography.Hash.Keccak.keccak256 code).toList = hH.toList := by decide +kernel
  exact Vector.toList_inj.mp h
set_option maxRecDepth 100000 in
theorem keccak_codeK : (EthLib.Cryptography.Hash.Keccak.keccak256 codeK : Vector UInt8 32) = hK := by
  have h : (EthLib.Cryptography.Hash.Keccak.keccak256 codeK).toList = hK.toList := by decide +kernel
  exact Vector.toList_inj.mp h

/-- The code hashes by code size (478, 45 bytes; anything else is taken as empty). -/
def Hk (b : ByteArray) : Hash32 := if b.size = 478 then hH else if b.size = 45 then hK else hE

theorem Hk_code : Hk code = hH := by decide +kernel
theorem Hk_codeK : Hk codeK = hK := by decide +kernel
theorem Hk_empty : Hk .empty = hE := by decide +kernel

theorem preStateIn_env : Target.preStateIn env code call = preStateInH Hk env code call := by
  rw [preStateIn_eq]
  refine preStateInH_congr (by rw [keccak_code, Hk_code]) (by rw [keccak_empty, Hk_empty]) ?_
  intro a ha
  simp only [env, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  exact keccak_codeK.trans Hk_codeK.symm

/-! ## The run -/

/-- The run `pmF` evaluates. -/
def run : Option (Except EvmError E × C3Witness.Frame) :=
  pmF 4 400 (Final.Target.messageWith gas code call) (preStateInH Hk env code call) Substate.empty

/-! Each check runs the whole message again; the kernel's evaluation of all of them at once grows past
12 GB, one at a time fits in about 6 GB. -/

set_option maxRecDepth 100000 in
theorem run_check : runCheck run (fun e => e.error.isNone && e.substate.logs.size == 0 &&
    (obsOf call e).output == []) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem run_check0 : runCheck run (fun e => (obsOf call e).storage 0 == 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem run_check1 : runCheck run (fun e => (obsOf call e).storage 1 == 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem run_check2 : runCheck run (fun e => (obsOf call e).storage 2 == 3) = true := by
  decide +kernel

theorem msg_noTransfer : ¬((Final.Target.messageWith gas code call).shouldTransferValue = true ∧
    (Final.Target.messageWith gas code call).value ≠ 0) := by decide

theorem msg_noPrecompile : precompileAddress .fusaka (Final.Target.messageWith gas code call) = none := by
  decide

/-- **`RunLogsNoneIn` from a run `pmF` evaluated**: a call with no value to a contract that is no precompile,
whose message `processMessage` ends with no error and no log, logs nothing on its run from the
environment's state. -/
theorem runLogsNone_of_pmF {env : TargetEnv} {gas : Nat} {code : ByteArray} {call : Call} {d k : Nat}
    {e : E} {f : C3Witness.Frame}
    (hnt : ¬((Final.Target.messageWith gas code call).shouldTransferValue = true ∧
      (Final.Target.messageWith gas code call).value ≠ 0))
    (hpre : precompileAddress .fusaka (Final.Target.messageWith gas code call) = none)
    (h : pmF d k (Final.Target.messageWith gas code call) (Target.preStateIn env code call)
      Substate.empty = some (.ok e, f))
    (herr : e.error = none) (hl : e.substate.logs.size = 0) :
    SolidCore.Refinement.Solar.AssembleTraceCallee.RunLogsNoneIn env gas code call := by
  obtain ⟨hq, -⟩ := pmF_sound d k _ _ _ _ _ h
  rw [processMessage_frame hnt hpre] at hq
  intro st' ss' hs within fr hrun _
  obtain ⟨rfl, rfl⟩ := hs.1 hnt
  have h2 : runFrame (step .fusaka) (step_decreases .fusaka) (Final.Target.messageWith gas code call).gas
      (runner (Final.Target.messageWith gas code call).gas)
      (startFrame (Final.Target.messageWith gas code call)
        (startState .fusaka (Final.Target.messageWith gas code call) (Target.preStateIn env code call))
        Substate.empty (GasMeter.start (Final.Target.messageWith gas code call).gas
          (Final.Target.messageWith gas code call).reservoir))
      (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = .ok fr := hrun
  rw [h2] at hq
  simp only [Except.map, Except.ok.injEq] at hq
  have hfe : fr = e := by
    unfold rollbackOnError at hq
    split at hq
    · rename_i hsome
      rw [← hq] at herr
      simp only at herr
      rw [herr] at hsome
      cases hsome
    · exact hq
  subst hfe
  simpa using hl

/-- **The run succeeds, logs nothing, and books both answers**: `harvestAndTend()` in `env` returns with
no output and `lastProfit = 7`, `totalProfit = 7`, `totalInvested = 3`, and the run meets
`RunLogsNoneIn`. -/
theorem run_env : (∃ obs, Target.runWithIn env gas code call = some obs ∧ obs.success = true ∧
    obs.output = [] ∧ obs.storage 0 = 7 ∧ obs.storage 1 = 7 ∧ obs.storage 2 = 3) ∧
    SolidCore.Refinement.Solar.AssembleTraceCallee.RunLogsNoneIn env gas code call := by
  obtain ⟨e, f, hx, hp⟩ := of_runCheck run_check
  obtain ⟨e0, f0, hx0, hp0⟩ := of_runCheck run_check0
  obtain ⟨e1, f1, hx1, hp1⟩ := of_runCheck run_check1
  obtain ⟨e2, f2, hx2, hp2⟩ := of_runCheck run_check2
  rw [hx] at hx0 hx1 hx2
  simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at hx0 hx1 hx2
  obtain ⟨rfl, -⟩ := hx0
  obtain ⟨rfl, -⟩ := hx1
  obtain ⟨rfl, -⟩ := hx2
  unfold run at hx
  rw [← preStateIn_env] at hx
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hp hp0 hp1 hp2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  refine ⟨⟨_, runWithIn_of_pmF hx, ?_, h3, hp0, hp1, hp2⟩,
    runLogsNone_of_pmF msg_noTransfer msg_noPrecompile hx h1 h2⟩
  simp [obsOf, h1]

/-- The premise of the per-run theorem on this run. -/
theorem run_logs_none : SolidCore.Refinement.Solar.AssembleTraceCallee.RunLogsNoneIn env gas code call :=
  run_env.2

/-- `harvestAndTend()` with empty storage is a call of the scope. -/
theorem call_valid : TValid SourceCheck.fns [] call :=
  ⟨⟨0x65c4f9c4, 0⟩, by simp [SourceCheck.fns], [], [], rfl, by simp,
    fun _ h => absurd h (List.not_mem_nil), rfl⟩

/-- **The run is SolidCore's**: Harvester's exact bytecode, run in `env` on `harvestAndTend()`, succeeds
and books `lastProfit = 7`, `totalProfit = 7`, `totalInvested = 3`, and that observation is SolidCore's
result of the checked contract under a lawful strategy, from every initial world.
`SourceCheck.source_bytes_run` applied to the run, with `run_logs_none` for its premise. -/
theorem run_source {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : SourceCheck.contract? = .ok c)
    (w : Trace.W0) (codeL : List SolidCore.Solidity.Byte) :
    ∃ (obs : Observable) (σS : Trace.Strategy), Target.runWithIn env gas code call = some obs ∧
      obs.success = true ∧ obs.storage 0 = 7 ∧ obs.storage 1 = 7 ∧ obs.storage 2 = 3 ∧
      Trace.Lawful codeL σS ∧ Trace.Source.runS w σS SourceCheck.fuel c call = some obs := by
  obtain ⟨⟨obs, hrun, hs, -, h0, h1, h2⟩, hl⟩ := run_env
  rcases SourceCheck.source_bytes_run hc w codeL env_wf gas (by decide) call call_valid hl obs hrun
    with ⟨σS, hL, hsrc⟩ | ⟨-, hf, -⟩
  · exact ⟨obs, σS, hrun, hs, h0, h1, h2, hL, hsrc⟩
  · rw [hs] at hf; cases hf

/-- info: 'C3KeeperWitness.run_logs_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_logs_none

/-- info: 'C3KeeperWitness.run_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_source

end C3KeeperWitness
