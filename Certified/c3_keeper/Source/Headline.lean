import Certified.c3_keeper.Source.Check
import Certified.c3_keeper.Slice1

/-!
# Harvester: slice 1's headline with the compiler's side discharged, CALLs in scope

`Slice1.source_bytes` (`AssembleTraceCompose.trace_source_bytes` on Harvester's artifacts) took
SolidCore's checked contract `c`, its deployment `hd`, `hsw`, the trace check `hchk` and `SourceAsk`
as premises. Here each is discharged by the kernel: `c` is SolidCore's type checker's output on the
source (`contract?`, `Source/Core.lean`), deployed at the empty storage (no constructor; the strategy
is a constant), the trace check accepts `stage0` on the scope `abi` (`check_ok`, `Source/Check.lean`),
and `SourceAsk .off` holds of every oracle. What remains are the run's premises `hQ` (`SitesRunR`)
and `hrun`.

The scope is every external function: `harvestStrategy()` and `tendStrategy()`, which each make one CALL
(`IStrategy.harvest()`, `IStrategy.tend()` on the constant `STRATEGY`), `harvestAndTend()`, which makes
both on one path, and the four getters. `nonvacuous` runs `harvestAndTend()`: its two CALLs are
answered by the lawful strategy, the source run ends, and the lowered MIR agrees with it
(`nonvacuous_harvest` the same for `harvestStrategy()`).
-/

namespace SolarTV.Export.c3_keeper.Harvester.SourceCheck

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleTraceCompose
open SolidCore.Refinement.Solar.AssembleCreateRun SolidCore.Refinement.Solar.AssembleTraceRunR SolidCore.Refinement.Solar.AssembleLoop

/-- The trace check on the checked contract's own core. -/
theorem check_of {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c) :
    checkT fuel mirFuel c.core stage0 abi fns .off = true := by
  rw [(deployed_of hc).1]; exact (checkT1_parts check_ok).1

/-- **Slice 1 for Harvester, source to bytecode, on one run, with no premise on the compiler's
side**: for SolidCore's checked `Harvester`, every result of the exact bytecode on a call of the scope
(`TValid fns []`: any external function, any storage, no value), at any gas
below `2 ^ 256`, whose run meets `SitesRunR`, is SolidCore's result under a lawful strategy, or the run
halted exceptionally and failed with nothing changed. -/
theorem source_bytes_of {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c)
    (w : Trace.W0) (codeS : List SolidCore.Solidity.Byte) (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call)
    (hv : TValid fns [] call) (hQ : SitesRunR gas Slice1.code call) (obs : Observable)
    (hrun : Final.Target.runWith gas Slice1.code call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful codeS σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionally gas Slice1.code call ∧ obs.success = false ∧
        obs.storage = slotValue call.storage ∧ obs.logs = []) := by
  obtain ⟨-, d, hd⟩ := deployed_of hc
  exact Slice1.source_bytes hd (by simp) (check_of hc) (fun _ => SourceAsk.off) w codeS gas hgas call hv hQ
    obs hrun

/-- **The headline, closed**: `Harvester` type checks, and its checked contract meets
`source_bytes_of`'s conclusion on every call of the scope whose run meets `SitesRunR`. -/
theorem source_bytes : ∃ c, contract? = .ok c ∧
    ∀ (w : Trace.W0) (codeS : List SolidCore.Solidity.Byte) (gas : Nat), gas < 2 ^ 256 → ∀ call : Call,
      TValid fns [] call → SitesRunR gas Slice1.code call → ∀ obs : Observable,
      Final.Target.runWith gas Slice1.code call = some obs →
      (∃ σS : Trace.Strategy, Trace.Lawful codeS σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
        (HaltsExceptionally gas Slice1.code call ∧ obs.success = false ∧
          obs.storage = slotValue call.storage ∧ obs.logs = []) := by
  obtain ⟨c, hc⟩ := contract_ok
  exact ⟨c, hc, fun w codeS gas hgas call hv hQ obs hrun => source_bytes_of hc w codeS gas hgas call hv hQ obs hrun⟩

/-! ## Non-vacuity, on CALLs -/

/-- The call `harvestAndTend()` with no value, from the storage with `totalProfit = 5`. -/
def callHT : Call :=
  { calldata := Abi.calldata 0x65c4f9c4 [], callvalue := 0, storage := [(1, 5)] }

/-- The call `harvestStrategy()` with no value, from the storage with `totalProfit = 5`. -/
def callH : Call :=
  { calldata := Abi.calldata 0xf9b89542 [], callvalue := 0, storage := [(1, 5)] }

/-- A call of no argument word to a function of the scope: the source side's stage on it. -/
theorem nonvacuous_of {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c)
    (codeS : List SolidCore.Solidity.Byte) (sel : Nat) (hsel : (⟨sel, 0⟩ : TFn) ∈ fns) :
    TValid fns [] { calldata := Abi.calldata sel [], callvalue := 0, storage := [(1, 5)] } ∧
      SolarTV.Milestone.W1.anyCall { calldata := Abi.calldata sel [], callvalue := 0, storage := [(1, 5)] } ∧
      Trace.Lawful codeS Trace.σFail ∧
      ∀ (w : Trace.W0) (σS : Trace.Strategy), Trace.Lawful codeS σS →
        ∃ (rs : List EvmCompiler.Simulation.CallResponse) (obs : Observable),
          Trace.Source.runS w σS fuel c { calldata := Abi.calldata sel [], callvalue := 0, storage := [(1, 5)] } =
            some obs ∧
          ∀ o : Oracle, TraceAgree o (ansAt rs) →
            (MIR.Lowered.moduleSem o).run stage0 { calldata := Abi.calldata sel [], callvalue := 0, storage := [(1, 5)] } =
              some obs := by
  obtain ⟨-, d, hd⟩ := deployed_of hc
  have hv : TValid fns [] { calldata := Abi.calldata sel [], callvalue := 0, storage := [(1, 5)] } :=
    ⟨⟨sel, 0⟩, hsel, [], [(1, 5)], rfl, by simp, fun _ h => absurd h (List.not_mem_nil), rfl⟩
  refine ⟨hv, trivial, Trace.σFail_lawful codeS, fun w σS hL => ?_⟩
  obtain ⟨rs, obs, hrun, hmir⟩ := stageT hL hd (by simp) (check_of hc) w _ hv
  exact ⟨rs, obs, hrun, fun o hag => hmir o SourceAsk.off hag⟩

/-- **Non-vacuity of the scope and the source side, on a function that makes two CALLs**: `callHT`
(`harvestAndTend()`, whose erased tree has two CALL nodes on a path, `harvestAndTend_two_calls`) is a
call of `TValid fns []` within the backend's scope (`anyCall`), a lawful strategy exists (`σFail`),
and under every lawful strategy SolidCore's run of `callHT` ends, with an observable that the lowered
MIR `stage0` shows under every oracle answering each CALL by its position as the run's answers. -/
theorem nonvacuous {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c)
    (codeS : List SolidCore.Solidity.Byte) :
    TValid fns [] callHT ∧ SolarTV.Milestone.W1.anyCall callHT ∧ Trace.Lawful codeS Trace.σFail ∧
      ∀ (w : Trace.W0) (σS : Trace.Strategy), Trace.Lawful codeS σS →
        ∃ (rs : List EvmCompiler.Simulation.CallResponse) (obs : Observable),
          Trace.Source.runS w σS fuel c callHT = some obs ∧
          ∀ o : Oracle, TraceAgree o (ansAt rs) → (MIR.Lowered.moduleSem o).run stage0 callHT = some obs :=
  nonvacuous_of hc codeS 0x65c4f9c4 (by simp [fns])

/-- The same for `callH` (`harvestStrategy()`, one CALL, `harvest_calls`). -/
theorem nonvacuous_harvest {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : contract? = .ok c)
    (codeS : List SolidCore.Solidity.Byte) :
    TValid fns [] callH ∧ SolarTV.Milestone.W1.anyCall callH ∧ Trace.Lawful codeS Trace.σFail ∧
      ∀ (w : Trace.W0) (σS : Trace.Strategy), Trace.Lawful codeS σS →
        ∃ (rs : List EvmCompiler.Simulation.CallResponse) (obs : Observable),
          Trace.Source.runS w σS fuel c callH = some obs ∧
          ∀ o : Oracle, TraceAgree o (ansAt rs) → (MIR.Lowered.moduleSem o).run stage0 callH = some obs :=
  nonvacuous_of hc codeS 0xf9b89542 (by simp [fns])

set_option maxRecDepth 100000 in
/-- The function `callH` reaches makes a CALL: SolidCore's erased trace tree of `harvestStrategy` (and
the lowered MIR's) has depth 1, one CALL on its path, a zero-value `CALL`. -/
theorem harvest_calls :
    ((coreLit.findFunctionBySelector? 0xf9b89542).bind (eraseFnT1 (envOf coreLit) fuel)).map
        (fun t => (t.depth, t.valueZero)) = some (1, true) ∧
      (symTreeT stage0 0xf9b89542 0 mirFuel .off).map TTree.depth = some 1 := by
  constructor <;> decide +kernel

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.source_bytes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_bytes_of

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.source_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_bytes

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.nonvacuous_harvest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_harvest

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.harvest_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harvest_calls

end SolarTV.Export.c3_keeper.Harvester.SourceCheck
