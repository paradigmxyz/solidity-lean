import SolidCore.Refinement.Solar.AssembleCtxKnown
import SolidCore.Refinement.Solar.AssembleMem

/-!
# EVM IR to bytecode with a gas bound, for memory a run reaches past every constant

`AssembleCtxKnown.checkXK` accesses memory only at offsets known as constants, within `c.top`. A
copy whose length a call reads from storage (a `string` getter) stores at an offset that grows with
the length, so no constant bounds it. This file's checker, `checkXM D`, is `checkXK` with one
change: in the blocks `D`, MLOAD and MSTORE at an offset the constants do not fix, and RETURN and
REVERT of a range they do not fix, are accepted, with the data types `checkK` asks. Everything else,
every other block included, is `checkXK`'s.

What bounds those accesses is the run's own reach. `reach` mirrors SolarTV's `exec` instruction by
instruction and gives, as a natural number (so it never wraps), the furthest byte any memory access
of a block's run touches, and `reachRun` the furthest over the blocks a run enters. The forward
theorem (`forward_of_checkXM`, in `AssembleCtxMemSim`) holds of every call whose run reaches at most
`T` bytes, at the loop checker's gas bound with the memory bound `T`: a premise on SolarTV's run
alone, which a stage proves for the calls in scope (`Verify.Gas.Mem`, from the storage length).

Fails closed: an access whose offset the constants do not fix, outside `D`, is refused; LOG and
KECCAK256 still need known ranges (their price grows with the size); an effect that touches memory
in a way `reach` does not count makes `reach` larger than any `T` (`accessEnd`'s `unbounded`).
-/

namespace SolidCore.Refinement.Solar.AssembleCtxMem

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Final
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.AssembleCtx SolidCore.Refinement.Solar.AssembleCtxKnown
open SolarTV.Assembly
open SolarTV.EVM.Program (exec stepOp context output)

/-! ## The reach of a run -/

/-- More than any memory bound: the reach of an effect `reach` does not count. -/
def unbounded : Nat := 2 ^ 300

/-- The end of a range of `size` bytes at `offset`, or nothing when it is empty. -/
def rangeEnd (offset size : Word) : Nat := if size.toNat = 0 then 0 else offset.toNat + size.toNat

/-- The furthest byte an effect's memory access reaches, from its operands in pop order. -/
def effectEnd : Effect → List Word → Nat
  | .mload, offset :: _ => offset.toNat + 32
  | .mstore, offset :: _ => offset.toNat + 32
  | .mstore8, offset :: _ => offset.toNat + 1
  | .log _, offset :: size :: _ => rangeEnd offset size
  | .keccak256, offset :: size :: _ => rangeEnd offset size
  | .calldatacopy, dest :: _ :: size :: _ => rangeEnd dest size
  | .codecopy, dest :: _ :: size :: _ => rangeEnd dest size
  | .returndatacopy, dest :: _ :: size :: _ => rangeEnd dest size
  | .mcopy, dest :: source :: size :: _ => max (rangeEnd dest size) (rangeEnd source size)
  | .call _, _ | .create, _ | .create2, _ => unbounded
  | _, _ => 0

/-- The furthest byte a memory operation reaches, from the stack it runs on. -/
def opEnd : SolarTV.EVM.Memory.Op → List Word → Nat
  | .load, offset :: _ => offset.toNat + 32
  | .store, offset :: _ => offset.toNat + 32
  | .storeByte, offset :: _ => offset.toNat + 1
  | .copy, _ | .hash, _ => unbounded
  | _, _ => 0

/-- **The reach of a block's run**: `exec`'s cases, each giving the furthest byte its access touches
and the reach of the rest of the run. -/
def reach (o : Oracle) (call : Call) (b : Nat) :
    List SolarTV.EVM.Program.Instr → List Word → State → Nat
  | [], _, _ => 0
  | .op op :: rest, stack, s =>
    max (opEnd op stack) <|
      match stepOp (context o call s) op stack s.memory with
      | .error _ => 0
      | .ok (stack, memory) => reach o call b rest stack { s with memory }
  | .effect effect arity :: rest, stack, s =>
    if stack.length < arity then 0
    else max (effectEnd effect (stack.take arity)) <|
      match effect.apply o call (stack.take arity) s with
      | none => 0
      | some (result, s) =>
        let stack := match result with
          | some value => value :: stack.drop arity
          | none => stack.drop arity
        if stack.length > 1024 then 0 else reach o call b rest stack s
  | .jump _ :: _, _, _ => 0
  | .jumpi _ :: rest, stack, s =>
    if stack.length + 1 > 1024 then 0
    else match stack with
      | condition :: stack => if condition = 0 then reach o call b rest stack s else 0
      | [] => 0
  | .pushLabel target :: rest, stack, s =>
    if stack.length + 1 > 1024 then 0
    else reach o call b rest (BitVec.ofNat 256 target :: stack) s
  | .jumpDyn :: _, _, _ => 0
  | .jumpiDyn :: rest, stack, s =>
    match stack with
    | _ :: condition :: stack => if condition = 0 then reach o call b rest stack s else 0
    | _ => 0
  | .jumpTable _ :: _, _, _ => 0
  | .stop :: _, _, _ => 0
  | .ret :: _, stack, _ | .revert :: _, stack, _ =>
    match stack with
    | offset :: size :: _ => rangeEnd offset size
    | _ => 0
  | .invalid :: _, _, _ => 0

/-- **The reach of a run**: the furthest byte over the blocks it enters within `fuel`. -/
def reachRun (o : Oracle) (call : Call) (p : Assemble.Program) :
    Nat → Nat × List Word × State → Nat
  | 0, _ => 0
  | fuel + 1, (b, stack, s) =>
    match p.blocks[b]? with
    | none => 0
    | some instrs =>
      max (reach o call b instrs stack s) <|
        match exec o call b instrs stack s with
        | .inr next => reachRun o call p fuel next
        | .inl _ => 0

/-! ## The checker -/

/-- `AssembleLoop.blockStepK` with dynamic memory in the blocks `D`: MLOAD and MSTORE at an offset
the constants do not fix, and RETURN and REVERT of a range they do not fix, when `b` is in `D`. -/
def blockStepM (D : List Nat) (p : Program) (c : Cert) (mx : List Nat) (kn : List Known) (b : Nat)
    (ok : Nat → Known → List Ty → Nat → Bool) :
    Nat → Known → List Ty → Nat → Assemble.Instr → Bool
  | h, known, ty, k, .op .store =>
    match known with
    | some o :: _ => decide (1 ≤ k) && decide (2 ≤ h) && decide (o.toNat + 32 ≤ c.top) && isData ty 2 &&
      ok (h - 2) (known.drop 2) (ty.drop 2) (k - 1)
    | _ => D.contains b && decide (1 ≤ k) && decide (2 ≤ h) && isData ty 2 &&
      ok (h - 2) (known.drop 2) (ty.drop 2) (k - 1)
  | h, known, ty, k, .op .load =>
    match known with
    | some o :: _ => decide (1 ≤ k) && decide (1 ≤ h) && decide (o.toNat + 32 ≤ c.top) && isData ty 1 &&
      ok h (none :: known.drop 1) (some false :: ty.drop 1) (k - 1)
    | _ => D.contains b && decide (1 ≤ k) && decide (1 ≤ h) && isData ty 1 &&
      ok h (none :: known.drop 1) (some false :: ty.drop 1) (k - 1)
  | _, known, ty, _, .ret | _, known, ty, _, .revert =>
    match known with
    | some o :: some s :: _ => isData ty 2 && rangeOk c o s
    | _ => D.contains b && decide (2 ≤ ty.length) && isData ty 2
  | h, known, ty, k, i => blockStepK p c mx kn b ok h known ty k i

/-- `AssembleLoop.blockOkK` for `blockStepM`. -/
def blockOkM (D : List Nat) (p : Program) (c : Cert) (mx : List Nat) (kn : List Known) (b : Nat) :
    Nat → Known → List Ty → Nat → List Assemble.Instr → Bool
  | h, known, ty, _, [] => fallOkK p c mx kn b h ty known
  | h, known, ty, k, i :: rest =>
    match turnedElse c b i rest with
    | some e =>
      decide (3 ≤ k) && decide (1 ≤ h) && isData ty 1 &&
        jumpOkK p c mx kn b e (h - 1) ty.tail (known.drop 1) &&
        fallOkK p c mx kn b (h - 1) ty.tail (known.drop 1)
    | none =>
      if dropped p b i rest then
        match i with
        | .stop => true
        | _ => fallOkK p c mx kn b h ty known
      else blockStepM D p c mx kn b (fun h known ty k => blockOkM D p c mx kn b h known ty k rest) h known ty k i

/-- Block `b` under a certificate. -/
def blockCtxOkM (D : List Nat) (p : Assemble.Program) (c : Cert) (mx : List Nat) (kn : List Known)
    (b : Nat) (instrs : List Assemble.Instr) : Bool :=
  decide (labelItems p c b ≤ budget c b) && decide (c.need b ≤ maxH mx b) &&
    decide (maxH mx b + budget c b ≤ 1000) &&
    blockOkM D p c mx kn b (c.need b) (entryK kn b) (c.entry b) (budget c b - labelItems p c b) instrs

/-- Block `b` in context `j`. -/
def ctxOkM (D : List Nat) (p : Assemble.Program) (cx : CtxCert) (kn : List Known) (b j : Nat)
    (instrs : List Assemble.Instr) : Bool :=
  blockCtxOkM D p (certAt cx (p.blocks.length + 1) b j) (maxsAt cx (p.blocks.length + 1) b j) kn b instrs &&
    exitsOk p.blocks.length cx b j (exits b (cx.at b j).labs instrs) &&
    labsCover (cx.at b j).types (cx.at b j).labs (cx.at b j).rets

def blocksXM (D : List Nat) (p : Assemble.Program) (cx : CtxCert) (kn : List Known) :
    Nat → List (List Assemble.Instr) → Bool
  | _, [] => true
  | b, instrs :: rest =>
    (List.range (cx.count b)).all (fun j => ctxOkM D p cx kn b j instrs) && blocksXM D p cx kn (b + 1) rest

/-- **The checker with contexts, known constants and dynamic memory in `D`.** -/
def checkXM (D : List Nat) (p : Assemble.Program) (code : ByteArray) (cx : CtxCert) (kn : List Known) : Bool :=
  (walk (bytesOf code) cx.base.offset 0 (lower p cx.base)).isSome && labelsValid p cx.base code &&
    decide (cx.base.top % 32 = 0) && decide (cx.base.top ≤ 2 ^ 32) && decide (code.size < 2 ^ 32) &&
    decide (0 < cx.count 0) && decide ((cx.at 0 0).need = 0) && KLe [] (entryK kn 0) &&
    blocksXM D p cx kn 0 p.blocks

end SolidCore.Refinement.Solar.AssembleCtxMem
