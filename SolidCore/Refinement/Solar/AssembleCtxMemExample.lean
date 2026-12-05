import SolidCore.Refinement.Solar.AssembleCtxMemSim

/-!
# The checker with dynamic memory in blocks: an accepted program, refusing controls, non-vacuity

`prog` is one block, in `D`: it stores 42 at the offset the first calldata word names (an
offset no constant fixes) and returns the 32 bytes at 64 (a known range). `cx` is its certificate,
written by hand in the form `AssembleCtxKnownExample`'s takes.

* `check_ok`: `checkXM D` accepts the exact bytecode.
* `outside_fails`: with no block in `D` the same program, bytecode and certificate are refused:
  a store at an offset the constants do not fix is accepted only in a block of `D`.
* `log_dynamic_fails`: a LOG0 of a size read from calldata is refused even in a block of `D`,
  while its twin of a known size is accepted (`log_known_ok`).
* `forward_of_checkXM_nonvacuous` and `stage_of_checkXM_gas_nonvacuous` instantiate every hypothesis
  of the headline theorems with concrete values: a call whose offset is 64, whose run reaches 96 bytes
  (`reach_eq`), the memory bound 96 and the gas bound at it.
* `reach_past`: a call whose offset is `2 ^ 200` reaches past every memory bound the theorem takes, so
  no gas bound is claimed for it.
-/

namespace SolidCore.Refinement.Solar.AssembleCtxMemExample

open SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.AssembleCtx SolidCore.Refinement.Solar.AssembleCtxKnown
open SolidCore.Refinement.Solar.AssembleCtxMem
open SolidCore.Refinement.Final
open SolidCore.Refinement.Solar.Assemble SolarTV.Assembly

/-- Stores 42 at the offset the first calldata word names, and returns the word at 64. -/
def prog : Assemble.Program :=
  { blocks := [
    [.op (.stack (.push 42)),
     .op (.stack (.push 0)),
     .effect .calldataload 1,
     .op .store,
     .op (.stack (.push 32)),
     .op (.stack (.push 64)),
     .ret]] }

/-- `prog`'s bytecode: PUSH1 42, PUSH0, CALLDATALOAD, MSTORE, PUSH1 32, PUSH1 64, RETURN. -/
def code : ByteArray := ⟨#[0x60, 0x2a, 0x5f, 0x35, 0x52, 0x60, 0x20, 0x60, 0x40, 0xf3]⟩

def cx : CtxCert :=
  { base :=
    { offsets := [0x0], needs := [], top := 96, turned := [], costs := [7],
      rets := [], env := false, reads := false, calls := false },
    ctxs := [[{ need := 0, max := 0, types := [], labs := [], succ := [], rets := [] }]] }

def kn : List Known := [[]]

/-- The blocks with dynamic memory: the one block. -/
def D : List Nat := [0]

/-- The accepted program. -/
theorem check_ok : checkXM D prog code cx kn = true := by decide +kernel

/-- **A store at an offset the constants do not fix, outside `D`, is refused.** -/
theorem outside_fails : checkXM [] prog code cx kn = false := by decide +kernel

/-! ## LOG of a range the constants do not fix -/

/-- A LOG0 of the size the first calldata word names. -/
def progLog : Assemble.Program :=
  { blocks := [
    [.op (.stack (.push 0)),
     .effect .calldataload 1,
     .op (.stack (.push 0)),
     .effect (.log 0) 2,
     .stop]] }

/-- `progLog`'s bytecode: PUSH0, CALLDATALOAD, PUSH0, LOG0 (the last block's STOP left out). -/
def codeLog : ByteArray := ⟨#[0x5f, 0x35, 0x5f, 0xa0]⟩

/-- A LOG0 of 32 bytes: `progLog` with a known size. -/
def progLogK : Assemble.Program :=
  { blocks := [
    [.op (.stack (.push 32)),
     .op (.stack (.push 0)),
     .effect (.log 0) 2,
     .stop]] }

def codeLogK : ByteArray := ⟨#[0x60, 0x20, 0x5f, 0xa0]⟩

def cxLog : CtxCert :=
  { base :=
    { offsets := [0x0], needs := [], top := 96, turned := [], costs := [5],
      rets := [], env := false, reads := false, calls := false },
    ctxs := [[{ need := 0, max := 0, types := [], labs := [], succ := [], rets := [] }]] }

/-- The layout of `progLog` is its bytecode's: the refusal below is the block's. -/
theorem log_walk_ok : (walk (bytesOf codeLog) cxLog.base.offset 0 (lower progLog cxLog.base)).isSome = true := by
  decide +kernel

/-- **A dynamic LOG in a block of `D` is refused.** -/
theorem log_dynamic_fails : checkXM D progLog codeLog cxLog kn = false := by decide +kernel

/-- Its twin of a known size is accepted. -/
theorem log_known_ok : checkXM D progLogK codeLogK cxLog kn = true := by decide +kernel

/-! ## Non-vacuity of the headline theorems -/

/-- An oracle with EthLib's caller and hash. -/
def oracle : SolarTV.Machine.Oracle :=
  Assemble.ethOracle
    { env := fun _ _ _ => 0, result := fun _ => 0, storageAfter := fun _ _ => 0,
      transientAfter := fun _ _ => 0, keccak := fun _ => 0, caller := 0 }

/-- A call whose first calldata word is 64. -/
def call : SolarTV.Call :=
  { calldata := ⟨#[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40]⟩, callvalue := 0, storage := [] }

theorem ends : (SolarTV.Machine.iterate (SolarTV.EVM.Program.block oracle call prog) 1
    (0, [], SolarTV.Machine.State.initial call)).isSome = true := by decide +kernel

def result : SolarTV.Machine.Halt × SolarTV.Machine.State :=
  (SolarTV.Machine.iterate (SolarTV.EVM.Program.block oracle call prog) 1
    (0, [], SolarTV.Machine.State.initial call)).get ends

theorem hit : SolarTV.Machine.iterate (SolarTV.EVM.Program.block oracle call prog) 1
    (0, [], SolarTV.Machine.State.initial call) = some result :=
  (Option.some_get ends).symm

theorem run_one : SolarTV.EVM.Program.layer.run oracle prog call 1 = some result := hit

/-- The run reaches 96 bytes: the store's word at 64. -/
theorem reach_eq : reachRun oracle call prog 1 (0, [], SolarTV.Machine.State.initial call) = 96 := by
  decide +kernel

theorem reads_off : ¬ (cx.base.reads = true) := by decide

/-- `forward_of_checkXM` with every hypothesis instantiated. -/
theorem forward_of_checkXM_nonvacuous :
    Final.Target.runWith (gasBoundL { cx.base with top := 96 } 1) code call =
      some (SolarTV.Machine.observe call result.2 result.1) :=
  forward_of_checkXM check_ok oracle (fun _ => Assemble.ethOracle_ok _) (fun h => absurd h reads_off)
    call 1 result hit (T := 96) (by decide) (by decide) (by decide) (Nat.le_of_eq reach_eq) (Nat.le_refl _)

/-- `stage_of_checkXM_gas` with every hypothesis instantiated. -/
theorem stage_of_checkXM_gas_nonvacuous :
    Final.Target.runWith (gasBoundL { cx.base with top := 96 } 1) code call =
      some (SolarTV.Machine.observe call result.2 result.1) :=
  stage_of_checkXM_gas check_ok oracle (fun _ => Assemble.ethOracle_ok _) (fun h => absurd h reads_off)
    call 1 ⟨result, hit⟩ (T := 96) (by decide) (by decide) (by decide) (Nat.le_of_eq reach_eq)
    (Nat.le_refl _) _ (by
      change (SolarTV.EVM.Program.layer.result oracle prog call).map _ = _
      rw [SolarTV.EVM.Program.layer.result_of_ends ⟨1, run_one⟩]
      rfl)

/-! ## A call that reaches past every bound -/

/-- A call whose first calldata word is `2 ^ 200`. -/
def callBig : SolarTV.Call :=
  { calldata := ⟨#[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]⟩, callvalue := 0, storage := [] }

theorem reach_big :
    reachRun oracle callBig prog 1 (0, [], SolarTV.Machine.State.initial callBig) = 2 ^ 200 + 32 := by
  decide +kernel

/-- **The run of `callBig` reaches past every memory bound the theorem takes**, so no gas bound is
claimed for it. -/
theorem reach_past (T : Nat) (hT : T ≤ 2 ^ 32) :
    T < reachRun oracle callBig prog 1 (0, [], SolarTV.Machine.State.initial callBig) := by
  rw [reach_big]
  omega

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxMemExample.forward_of_checkXM_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forward_of_checkXM_nonvacuous

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxMemExample.stage_of_checkXM_gas_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stage_of_checkXM_gas_nonvacuous

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxMemExample.outside_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outside_fails

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxMemExample.reach_past' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reach_past

end SolidCore.Refinement.Solar.AssembleCtxMemExample
