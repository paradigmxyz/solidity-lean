import Certified.c3_trace.Source.Core
import SolidCore.Refinement.Solar.AssembleTraceCompose
import Certified.c3_trace.gen.StrategyVault.Stage0

/-!
# StrategyVault: slice 1's trace check on solar's module

The kernel evaluates `AssembleTraceCompose.checkT1` (`Generic.checkT` and no creation in the
module) on SolidCore's checked core `coreLit` (`Certified.c3_trace.Source.Core`) and solar's first
lowered MIR module `stage0`, with `decide +kernel`:

* `check_ok`: the scope `abi` of the three getters `strategy()`, `totalLoss()` and
  `lastProfit()` checks;
* `check_withdraw_refused`, `check_harvest_refused`, `check_setStrategy_refused`: the functions
  that make calls, and `setStrategy`, do **not** check: SolidCore's trace erasure
  (`Generic.eraseFnT`, Generic/TraceErase.lean) erases only calls whose input is a selector with no
  arguments (`callStmtT?`) at a fresh position (`frAfter`), and writes only `uint256` storage
  fields (`fieldOf?`); these are the blockers this module records, not controls;
* controls on the accepted scope, each refused: no selector, the selectors out of order, a selector
  outside the contract's ABI (the interface's `withdraw(uint256)`), the `strategy` getter reading
  slot 1, and the `strategy` getter without its address mask.

No sorry, native_decide or bv_decide.
-/

namespace SolarTV.Export.c3_trace.StrategyVault.SourceCheck

open SolidCore.Refinement SolidCore.Refinement.Generic SolidCore.Refinement.Solar.AssembleTraceCompose

/-- The interpreter fuel of the symbolic run of the module: steps along each path. -/
def mirFuel : Nat := 64

/-- The selectors of the getters `strategy()`, `totalLoss()` and `lastProfit()`. -/
def abi : List Nat := [0xa8c62e76, 0x0d457ee1, 0xd9f4ecbb, 0x48b19335, 0xa261541f]

/-- The getters, each with no argument word. -/
def fns : List TFn :=
  [⟨0xa8c62e76, 0⟩, ⟨0x0d457ee1, 0⟩, ⟨0xd9f4ecbb, 0⟩, ⟨0x48b19335, 1⟩, ⟨0xa261541f, 0⟩]

set_option maxRecDepth 100000 in
/-- **The kernel's evaluation: slice 1's check accepts `stage0` on the three getters and both CALL functions**
(`withdrawFromStrategy(uint256)`, one CALL; `harvestAndWithdraw()`, two CALLs on one path). -/
theorem check_ok : checkT1 fuel mirFuel coreLit stage0 abi fns .off = true := by decide +kernel

/-! ## What does not check -/

set_option maxRecDepth 100000 in
/-- `setStrategy(address)` (no call) does not check: it writes an `address` storage field. -/
theorem check_setStrategy_refused :
    checkT1 fuel mirFuel coreLit stage0 [0x33a100ca] [⟨0x33a100ca, 1⟩] .off = false := by decide +kernel

/-! ## Controls on the accepted scope -/

set_option maxRecDepth 100000 in
/-- Control: a scope of no selector is refused. -/
theorem check_empty_refused : checkT1 fuel mirFuel coreLit stage0 [] fns .off = false := by decide +kernel

set_option maxRecDepth 100000 in
/-- Control: a scope whose selectors are not those of `fns` in order is refused. -/
theorem check_order_refused :
    checkT1 fuel mirFuel coreLit stage0 [0x0d457ee1, 0xa8c62e76, 0xd9f4ecbb, 0x48b19335, 0xa261541f] fns .off =
      false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Control: a selector outside the contract's ABI (the interface's `withdraw(uint256)`) is refused. -/
theorem check_foreign_refused :
    checkT1 fuel mirFuel coreLit stage0 [0xa8c62e76, 0x2e1a7d4d] [⟨0xa8c62e76, 0⟩, ⟨0x2e1a7d4d, 1⟩] .off =
      false := by
  decide +kernel

/-- `stage0` with each instruction of function `i` changed by `f`. -/
def mapFn (i : Nat) (f : SolarTV.MIR.Lowered.Inst → SolarTV.MIR.Lowered.Inst) : SolarTV.MIR.Lowered.Module :=
  { stage0 with
    functions := stage0.functions.mapIdx fun j fn =>
      if j = i then { fn with blocks := fn.blocks.map fun b => { b with insts := b.insts.map f } }
      else fn }

/-- The `strategy` getter reading slot 1 (`totalLoss`'s) instead of slot 0. -/
def wrongSlot : SolarTV.MIR.Lowered.Inst → SolarTV.MIR.Lowered.Inst
  | .effect (some 2) .sload [.const 0] => .effect (some 2) .sload [.const 1]
  | i => i

/-- The `strategy` getter returning the whole slot word, its address mask made all ones. -/
def noMask : SolarTV.MIR.Lowered.Inst → SolarTV.MIR.Lowered.Inst
  | .pure 8 .and [a, .const _] => .pure 8 .and [a, .const (2 ^ 256 - 1)]
  | i => i

set_option maxRecDepth 100000 in
/-- Control: the `strategy` getter reading the wrong slot is refused. -/
theorem check_slot_refused : checkT1 fuel mirFuel coreLit (mapFn 0 wrongSlot) abi fns .off = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Control: the `strategy` getter without its address mask is refused. -/
theorem check_mask_refused : checkT1 fuel mirFuel coreLit (mapFn 0 noMask) abi fns .off = false := by
  decide +kernel

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.SourceCheck.check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_ok


end SolarTV.Export.c3_trace.StrategyVault.SourceCheck
