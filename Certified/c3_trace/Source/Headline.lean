import Certified.c3_trace.Source.Check
import Certified.c3_trace.Slice1

/-!
# StrategyVault: slice 1's headline with the compiler's side discharged

`Slice1.source_bytes` (`AssembleTraceCompose.trace_source_bytes` on StrategyVault's artifacts) took
SolidCore's checked contract `c`, its deployment `hd`, `hsw`, the trace check `hchk` and `SourceAsk`
as premises. Here each is discharged by the kernel: `c` is SolidCore's type checker's output on the
source (`contract?`, `Source/Core.lean`), deployed at the empty storage (no constructor), the trace
check accepts `stage0` on the scope `abi` (`check_ok`, `Source/Check.lean`), and `SourceAsk .off`
holds of every oracle. What remains are the run's premises `hQ` (`SitesRunR`) and `hrun`.

The scope is the three getters and both functions that make CALLs: `withdrawFromStrategy(uint256)`
(one CALL with a word argument) and `harvestAndWithdraw()` (two CALLs on one path, the strategy re-read
from storage after the first). `setStrategy` stays out of scope: the erasure refuses its address-field
write (`check_setStrategy_refused`).
-/

namespace SolarTV.Export.c3_trace.StrategyVault.SourceCheck

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleTraceCompose
open SolidCore.Refinement.Solar.AssembleCreateRun SolidCore.Refinement.Solar.AssembleTraceRunR SolidCore.Refinement.Solar.AssembleLoop

/-- **Slice 1 for StrategyVault, source to bytecode, on one run, with no premise on the compiler's
side**: for SolidCore's checked `StrategyVault`, every result of the exact bytecode on a call in
scope (`TValid fns []`: the getters and both CALL functions), at any gas below `2 ^ 256`, whose run meets `SitesRunR`, is SolidCore's
result under a lawful strategy, or the run halted exceptionally and failed with nothing changed. -/
theorem source_bytes_of {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c)
    (w : Trace.W0) (codeS : List SolidCore.Solidity.Byte) (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call)
    (hv : TValid fns [] call) (hQ : SitesRunR gas Slice1.code call) (obs : Observable)
    (hrun : Final.Target.runWith gas Slice1.code call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful codeS σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionally gas Slice1.code call ∧ obs.success = false ∧
        obs.storage = slotValue call.storage ∧ obs.logs = []) := by
  obtain ⟨hk, d, hd⟩ := deployed_of hc
  have hchk : checkT fuel mirFuel c.core stage0 abi fns .off = true := by
    rw [hk]; exact (checkT1_parts check_ok).1
  exact Slice1.source_bytes hd (by simp) hchk (fun _ => SourceAsk.off) w codeS gas hgas call hv hQ obs hrun

/-- **The headline, closed**: `StrategyVault` type checks, and its checked contract meets
`source_bytes_of`'s conclusion on every getter call whose run meets `SitesRunR`. -/
theorem source_bytes : ∃ c, contract? = .ok c ∧
    ∀ (w : Trace.W0) (codeS : List SolidCore.Solidity.Byte) (gas : Nat), gas < 2 ^ 256 → ∀ call : Call,
      TValid fns [] call → SitesRunR gas Slice1.code call → ∀ obs : Observable,
      Final.Target.runWith gas Slice1.code call = some obs →
      (∃ σS : Trace.Strategy, Trace.Lawful codeS σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
        (HaltsExceptionally gas Slice1.code call ∧ obs.success = false ∧
          obs.storage = slotValue call.storage ∧ obs.logs = []) := by
  obtain ⟨c, hc⟩ := contract_ok
  exact ⟨c, hc, fun w codeS gas hgas call hv hQ obs hrun => source_bytes_of hc w codeS gas hgas call hv hQ obs hrun⟩

/-! ## Non-vacuity -/

/-- The call `totalLoss()` with no value, from the storage with `totalLoss = 5`. -/
def callTL : Call :=
  { calldata := Abi.calldata 0x0d457ee1 [], callvalue := 0, storage := [(1, 5)] }

/-- **Non-vacuity of the scope and the source side**: `callTL` is a call of `TValid fns []` within
the backend's scope (`anyCall`), a lawful strategy exists (`σFail`), and under every lawful
strategy SolidCore's run of `callTL` ends, with an observable that the lowered MIR `stage0` shows
under every oracle answering each CALL by its position as the run's answers. -/
theorem nonvacuous {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c)
    (codeS : List SolidCore.Solidity.Byte) :
    TValid fns [] callTL ∧ SolarTV.Milestone.W1.anyCall callTL ∧ Trace.Lawful codeS Trace.σFail ∧
      ∀ (w : Trace.W0) (σS : Trace.Strategy), Trace.Lawful codeS σS →
        ∃ (rs : List EvmCompiler.Simulation.CallResponse) (obs : Observable),
          Trace.Source.runS w σS fuel c callTL = some obs ∧
          ∀ o : Oracle, TraceAgree o (ansAt rs) → (MIR.Lowered.moduleSem o).run stage0 callTL = some obs := by
  obtain ⟨hk, d, hd⟩ := deployed_of hc
  have hchk : checkT fuel mirFuel c.core stage0 abi fns .off = true := by
    rw [hk]; exact (checkT1_parts check_ok).1
  have hv : TValid fns [] callTL :=
    ⟨⟨0x0d457ee1, 0⟩, by simp [fns], [], [(1, 5)], rfl, by simp, fun _ h => absurd h (List.not_mem_nil), rfl⟩
  refine ⟨hv, trivial, Trace.σFail_lawful codeS, fun w σS hL => ?_⟩
  obtain ⟨rs, obs, hrun, hmir⟩ := stageT hL hd (by simp) hchk w callTL hv
  exact ⟨rs, obs, hrun, fun o hag => hmir o SourceAsk.off hag⟩

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.SourceCheck.source_bytes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_bytes_of

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.SourceCheck.source_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_bytes

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.SourceCheck.nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous

/-- The call `withdrawFromStrategy(5)` with no value, from the storage with the strategy at `0x3000`. -/
def callW : Call :=
  { calldata := Abi.calldata 0x48b19335 [5], callvalue := 0, storage := [(0, 0x3000)] }

/-- **Non-vacuity on a CALL function**: `callW` (one external CALL) is a call of `TValid fns []` within the
backend's scope, and under every lawful strategy SolidCore's run of it ends, with an observable the
lowered MIR shows under every oracle answering each CALL by its position as the run's answers. -/
theorem nonvacuous_call {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c)
    (codeS : List SolidCore.Solidity.Byte) :
    TValid fns [] callW ∧ SolarTV.Milestone.W1.anyCall callW ∧
      ∀ (w : Trace.W0) (σS : Trace.Strategy), Trace.Lawful codeS σS →
        ∃ (rs : List EvmCompiler.Simulation.CallResponse) (obs : Observable),
          Trace.Source.runS w σS fuel c callW = some obs ∧
          ∀ o : Oracle, TraceAgree o (ansAt rs) → (MIR.Lowered.moduleSem o).run stage0 callW = some obs := by
  obtain ⟨hk, d, hd⟩ := deployed_of hc
  have hchk : checkT fuel mirFuel c.core stage0 abi fns .off = true := by
    rw [hk]; exact (checkT1_parts check_ok).1
  have hv : TValid fns [] callW :=
    ⟨⟨0x48b19335, 1⟩, by simp [fns], [5], [(0, 0x3000)], rfl, by simp, fun _ h => absurd h (List.not_mem_nil), rfl⟩
  refine ⟨hv, trivial, fun w σS hL => ?_⟩
  obtain ⟨rs, obs, hrun, hmir⟩ := stageT hL hd (by simp) hchk w callW hv
  exact ⟨rs, obs, hrun, fun o hag => hmir o SourceAsk.off hag⟩

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.SourceCheck.nonvacuous_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_call

end SolarTV.Export.c3_trace.StrategyVault.SourceCheck
