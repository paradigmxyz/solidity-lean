import Certified.c3_keeper.Source.Core
import SolidCore.Refinement.Solar.AssembleTraceCompose
import Certified.c3_keeper.gen.Harvester.Stage0

/-!
# Harvester: slice 1's trace check on solar's module

The kernel evaluates `AssembleTraceCompose.checkT1` (`Generic.checkT` and no creation in the module)
on SolidCore's checked core `coreLit` (`Certified.c3_keeper.Source.Core`) and solar's first lowered MIR
module `stage0`, with `decide +kernel`:

* `check_ok`: the scope `abi` of every external function checks: the three functions that make CALLs,
  `harvestStrategy()` and `tendStrategy()` (one each) and `harvestAndTend()` (two on one path), and the
  four getters. Each call passes no argument word, targets the constant `STRATEGY` and sits at a fresh
  position (`frAfter`: `fr_after_call` shows the position after a call statement is fresh);
  `harvestAndTend_two_calls` pins that both erasures of `harvestAndTend` have two CALLs on a path;
* controls on the scope (refused): no selector, the selectors out of order, a selector outside the
  contract's ABI (the interface's `harvest()`);
* controls on the module (refused): copies of `stage0` with the first CALL's value operand nonzero, with
  `harvestAndTend`'s two CALLs swapped, with `tendStrategy`'s storage read of `totalInvested` moved before
  its CALL, and with `harvestAndTend`'s read of `totalProfit` moved between its two CALLs.

Every pin was evaluated by `#eval` first (pipeline/ProbeCheck.lean): `decide +kernel` on a false claim can
exhaust memory. No sorry, native_decide or bv_decide.
-/

namespace SolarTV.Export.c3_keeper.Harvester.SourceCheck

open SolidCore.Refinement SolidCore.Refinement.Generic SolidCore.Refinement.Solar.AssembleTraceCompose

/-- The interpreter fuel of the symbolic run of the module: steps along each path. -/
def mirFuel : Nat := 64

/-- The selectors of `harvestStrategy()`, `tendStrategy()`, `harvestAndTend()` and the getters
`STRATEGY()`, `lastProfit()`, `totalProfit()` and `totalInvested()`. -/
def abi : List Nat := [0xf9b89542, 0x2b456ce4, 0x65c4f9c4, 0x185025ef, 0xd9f4ecbb, 0x86001519, 0x5216aeec]

/-- The scope's functions, each with no argument word. -/
def fns : List TFn :=
  [⟨0xf9b89542, 0⟩, ⟨0x2b456ce4, 0⟩, ⟨0x65c4f9c4, 0⟩, ⟨0x185025ef, 0⟩, ⟨0xd9f4ecbb, 0⟩, ⟨0x86001519, 0⟩,
    ⟨0x5216aeec, 0⟩]

set_option maxRecDepth 100000 in
/-- **The kernel's evaluation: slice 1's check accepts `stage0` on every external function, the three
with CALLs among them.** -/
theorem check_ok : checkT1 fuel mirFuel coreLit stage0 abi fns .off = true := by decide +kernel

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_ok

/-! ## The calls the check covers -/

set_option maxRecDepth 100000 in
/-- `harvestAndTend` makes two CALLs on a path: SolidCore's erased trace tree has depth 2 and every call
a zero-value `CALL`, and the lowered MIR's trace tree has depth 2. -/
theorem harvestAndTend_two_calls :
    ((coreLit.findFunctionBySelector? 0x65c4f9c4).bind (eraseFnT1 (envOf coreLit) fuel)).map
        (fun t => (t.depth, t.valueZero)) = some (2, true) ∧
      (symTreeT stage0 0x65c4f9c4 0 mirFuel .off).map TTree.depth = some 2 := by
  constructor <;> decide +kernel

/-- The type checker's first call statement of `harvestStrategy` (and of `harvestAndTend`), as `coreLit`
holds it: the answer of `STRATEGY.harvest()` assigned, cleaned, to the hoisted local `_sol_hoist_0`. -/
def firstCall : SolidCore.Solidity.Source.Stmt :=
  SolidCore.Solidity.Source.Stmt.tryExternalCall (SolidCore.Solidity.Shared.Call.ExternalCallKind.call) (SolidCore.Solidity.Source.Expr.word 334612527377952815220395571937444266832329338736) (SolidCore.Solidity.Source.Expr.encode (SolidCore.Solidity.Source.EncodeKind.withSelector) (some (SolidCore.Solidity.Source.Expr.word 1178674557)) [] [] []) (SolidCore.Solidity.Source.Expr.word 0) none false false [{ name := "__ext0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }] [SolidCore.Solidity.Source.AbiCleanup.uint 256] (SolidCore.Solidity.Source.Stmt.assign (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0") (SolidCore.Solidity.Source.Expr.castOp (SolidCore.Solidity.Source.CastKind.uintCleanup) 256 (SolidCore.Solidity.Source.Expr.var "__ext0"))) []

/-- `firstCall` is a call statement of slice 1 (`callStmtT?`). -/
theorem firstCall_slice1 : (callStmtT? firstCall).isSome = true := by decide +kernel

/-- After that call statement the position is fresh and keeps two answer words (`frAfter`): its success
body's assignment to a local keeps the position fresh (`keepStmt`), so a second call may follow. -/
theorem fr_after_call : frAfter 8 ⟨true, 0⟩ firstCall = ⟨true, 2⟩ := by decide +kernel

/-! ## Controls on the scope -/

set_option maxRecDepth 100000 in
/-- Control: a scope of no selector is refused. -/
theorem check_empty_refused : checkT1 fuel mirFuel coreLit stage0 [] fns .off = false := by decide +kernel

set_option maxRecDepth 100000 in
/-- Control: a scope whose selectors are not those of `fns` in order is refused. -/
theorem check_order_refused :
    checkT1 fuel mirFuel coreLit stage0
      [0x2b456ce4, 0xf9b89542, 0x65c4f9c4, 0x185025ef, 0xd9f4ecbb, 0x86001519, 0x5216aeec] fns .off = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Control: a selector outside the contract's ABI (the interface's `harvest()`) is refused. -/
theorem check_foreign_refused :
    checkT1 fuel mirFuel coreLit stage0 [0xf9b89542, 0x4641257d] [⟨0xf9b89542, 0⟩, ⟨0x4641257d, 0⟩] .off =
      false := by
  decide +kernel

/-! ## Controls on the module: copies of `stage0` with one edit -/

/-- `m` with each instruction of function `i` changed by `f`. -/
def mapFn (m : SolarTV.MIR.Lowered.Module) (i : Nat) (f : SolarTV.MIR.Lowered.Inst → SolarTV.MIR.Lowered.Inst) :
    SolarTV.MIR.Lowered.Module :=
  { m with
    functions := m.functions.mapIdx fun j fn =>
      if j = i then { fn with blocks := fn.blocks.map fun b => { b with insts := b.insts.map f } }
      else fn }

/-- `stage0` with the instruction `ins` of function `i` moved from block `src` to the start of block
`dst`. -/
def moveInst (i src dst : Nat) (ins : SolarTV.MIR.Lowered.Inst) (keep : SolarTV.MIR.Lowered.Inst → Bool) :
    SolarTV.MIR.Lowered.Module :=
  { stage0 with
    functions := stage0.functions.mapIdx fun j fn =>
      if j = i then
        { fn with
          blocks := fn.blocks.mapIdx fun k b =>
            if k = dst then { b with insts := ins :: b.insts }
            else if k = src then { b with insts := b.insts.filter keep }
            else b }
      else fn }

/-- A CALL sending the value 1 instead of 0. -/
def valueOne : SolarTV.MIR.Lowered.Inst → SolarTV.MIR.Lowered.Inst
  | .effect r (.call .call) [g, a, .const 0, i, n, o, k] => .effect r (.call .call) [g, a, .const 1, i, n, o, k]
  | i => i

/-- The CALL input's selector `harvest()` made `tend()` and back. -/
def swapSel : SolarTV.MIR.Lowered.Inst → SolarTV.MIR.Lowered.Inst
  | .effect none .mstore [.const 0, .const 0x4641257d] => .effect none .mstore [.const 0, .const 0x440368a3]
  | .effect none .mstore [.const 0, .const 0x440368a3] => .effect none .mstore [.const 0, .const 0x4641257d]
  | i => i

/-- `harvestStrategy` (function 4) sending its CALL with the value 1. -/
def valueMutant : SolarTV.MIR.Lowered.Module := mapFn stage0 4 valueOne

/-- `harvestAndTend` (function 6) with its two CALLs swapped: `tend()` first, then `harvest()`. -/
def swapMutant : SolarTV.MIR.Lowered.Module := mapFn stage0 6 swapSel

/-- `tendStrategy`'s read of `totalInvested` (`v16 = sload 2`, block 4, after the CALL returned) moved
to the start of block 0, before the CALL (the value still dominates its uses). -/
def readMutant : SolarTV.MIR.Lowered.Module :=
  moveInst 5 4 0 (.effect (some 16) .sload [.const 2]) fun
    | .effect (some 16) .sload [.const 2] => false
    | _ => true

/-- `harvestAndTend`'s read of `totalProfit` (`v34 = sload 1`, block 6, after both CALLs) moved to the start of
block 5, between the two CALLs. -/
def readMidMutant : SolarTV.MIR.Lowered.Module :=
  moveInst 6 6 5 (.effect (some 34) .sload [.const 1]) fun
    | .effect (some 34) .sload [.const 1] => false
    | _ => true

set_option maxRecDepth 100000 in
/-- Control: the CALL sending a nonzero value is refused. -/
theorem check_value_refused : checkT1 fuel mirFuel coreLit valueMutant abi fns .off = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Control: the two CALLs swapped are refused. -/
theorem check_swap_refused : checkT1 fuel mirFuel coreLit swapMutant abi fns .off = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Control: a storage read moved before the CALL is refused. -/
theorem check_read_refused : checkT1 fuel mirFuel coreLit readMutant abi fns .off = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Control: a storage read moved between the two CALLs is refused. -/
theorem check_readMid_refused : checkT1 fuel mirFuel coreLit readMidMutant abi fns .off = false := by
  decide +kernel

/-- Each edit took: a mutant equal to `stage0` would check (`check_ok`). -/
theorem mutants_differ :
    valueMutant ≠ stage0 ∧ swapMutant ≠ stage0 ∧ readMutant ≠ stage0 ∧ readMidMutant ≠ stage0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := check_value_refused; rw [h, check_ok] at this; exact Bool.noConfusion this
  · have := check_swap_refused; rw [h, check_ok] at this; exact Bool.noConfusion this
  · have := check_read_refused; rw [h, check_ok] at this; exact Bool.noConfusion this
  · have := check_readMid_refused; rw [h, check_ok] at this; exact Bool.noConfusion this

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.check_readMid_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_readMid_refused

end SolarTV.Export.c3_keeper.Harvester.SourceCheck
