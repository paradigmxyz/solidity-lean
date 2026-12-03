import Certified.c3_trace.Source.Core
import SolidCore.Refinement.Solar.AssembleTraceCompose
import Certified.c3_trace.gen.StrategyVault.Stage0

/-!
# The widened trace erasure on StrategyVault (Certified/c3_trace)

`eraseFnT1` (Generic/TraceErase.lean) now erases calls with `uint256` word arguments and stays fresh
across word assignments to locals (the type checker's `amount = uintCleanup256(amount)`) and
storage-field assignments. On StrategyVault's checked core `coreLit` and solar's `stage0`, by
`decide +kernel`:

* `erase_withdraw_some`, `erase_harvest_some`: `withdrawFromStrategy` (one CALL with the word
  `amount`) and `harvestAndWithdraw` (two CALLs, the second after the write of `lastProfit`, with
  the first answer as its argument) erase, within slice 1's limits;
* `agree_withdraw`, `agree_harvest`: each trace tree agrees (`TTree.agreeP`) with the lowered
  MIR's trace run (`symTreeT`);
* `check_all`: `checkT1` accepts the scope of the three getters and both functions with calls;
* `check_setStrategy_still_refused`: `setStrategy(address)` stays refused (an `address` storage
  field write, which `fieldOf?` does not erase).

No sorry, native_decide or bv_decide.
-/

namespace SolarTV.Export.c3_trace.StrategyVault.WidenTest

open SolidCore.Refinement SolidCore.Refinement.Generic SolidCore.Refinement.Solar.AssembleTraceCompose
open SolarTV.Export.c3_trace.StrategyVault.SourceCheck

/-- The interpreter fuel of the symbolic run of the module. -/
def mirFuel : Nat := 64

set_option maxRecDepth 100000 in
/-- `withdrawFromStrategy(uint256)` erases to a slice-1 trace tree. -/
theorem erase_withdraw_some :
    ((coreLit.findFunctionBySelector? 0x48b19335).bind (eraseFnT1 (envOf coreLit) fuel)).isSome = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `harvestAndWithdraw()` erases to a slice-1 trace tree (two calls). -/
theorem erase_harvest_some :
    ((coreLit.findFunctionBySelector? 0xa261541f).bind (eraseFnT1 (envOf coreLit) fuel)).isSome = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The source and MIR trace trees of `withdrawFromStrategy` agree. -/
theorem agree_withdraw :
    (match (coreLit.findFunctionBySelector? 0x48b19335).bind (eraseFnT1 (envOf coreLit) fuel),
        symTreeT stage0 0x48b19335 1 mirFuel .off with
      | some a, some b => TTree.agreeP a b
      | _, _ => false) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The source and MIR trace trees of `harvestAndWithdraw` agree. -/
theorem agree_harvest :
    (match (coreLit.findFunctionBySelector? 0xa261541f).bind (eraseFnT1 (envOf coreLit) fuel),
        symTreeT stage0 0xa261541f 0 mirFuel .off with
      | some a, some b => TTree.agreeP a b
      | _, _ => false) = true := by
  decide +kernel

/-- The scope: the getters `strategy()`, `totalLoss()`, `lastProfit()`, then
`withdrawFromStrategy(uint256)` and `harvestAndWithdraw()`, in selector order of `fnsAll`. -/
def abiAll : List Nat := [0xa8c62e76, 0x0d457ee1, 0xd9f4ecbb, 0x48b19335, 0xa261541f]

def fnsAll : List TFn :=
  [⟨0xa8c62e76, 0⟩, ⟨0x0d457ee1, 0⟩, ⟨0xd9f4ecbb, 0⟩, ⟨0x48b19335, 1⟩, ⟨0xa261541f, 0⟩]

set_option maxRecDepth 100000 in
/-- **Slice 1's check accepts `stage0` on the getters and both functions with calls.** -/
theorem check_all : checkT1 fuel mirFuel coreLit stage0 abiAll fnsAll .off = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `setStrategy(address)` stays refused: it writes an `address` storage field. -/
theorem check_setStrategy_still_refused :
    checkT1 fuel mirFuel coreLit stage0 [0x33a100ca] [⟨0x33a100ca, 1⟩] .off = false := by decide +kernel

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.WidenTest.erase_withdraw_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms erase_withdraw_some

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.WidenTest.erase_harvest_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms erase_harvest_some

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.WidenTest.agree_withdraw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agree_withdraw

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.WidenTest.agree_harvest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agree_harvest

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.WidenTest.check_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_all

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.WidenTest.check_setStrategy_still_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_setStrategy_still_refused

end SolarTV.Export.c3_trace.StrategyVault.WidenTest
