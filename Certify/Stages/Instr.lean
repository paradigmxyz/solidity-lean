import SolarTV.EVMIR.Program
import SolarTV.MIR.Program

/-! # The exported programs as the inference reads them

The certificate inference (`Certify.Stages.Infer`, `Certify.Stages.Ctx`) and the fuels of the
stage proofs (`Certify.Stages.Command`) read the exported stages as data: the program a stage
module defines is evaluated in the interpreter and each EVM IR instruction classified here by
`Tag`, the shape of instruction the checkers distinguish. Nothing here is trusted: what the
inference computes from it is stated in the generated declarations and re-derived by the kernel.
-/

namespace Certify.Stages

open SolarTV SolarTV.EVM.Program

/-- One EVM IR instruction as the inference reads it. -/
inductive Tag where
  | push (value : Nat)
  | dup (index : Nat)
  | swap (index : Nat)
  | stack (name : String)
  | store
  | load
  | mem (name : String)
  | log (topics arity : Nat)
  | env (name : String) (arity : Nat)
  | effect (name : String) (arity : Nat)
  | jump (target : Nat)
  | jumpi (target : Nat)
  | pushLabel (target : Nat)
  | jumpDyn
  | jumpiDyn
  | stop
  | ret
  | revert
  /-- A static call (`.effect (.call .staticcall) 6`), which the checker with contexts runs. -/
  | staticcall
  | other
  deriving BEq, Repr, Inhabited

/-- The name of a stack operation without operands. -/
def opName : EVM.Op → Option String
  | .eq => "eq" | .sub => "sub" | .add => "add" | .mul => "mul" | .and => "and" | .or => "or"
  | .xor => "xor" | .iszero => "iszero" | .not => "not" | .div => "div" | .sdiv => "sdiv"
  | .mod => "mod" | .smod => "smod" | .exp => "exp" | .addmod => "addmod" | .mulmod => "mulmod"
  | .signextend => "signextend" | .lt => "lt" | .gt => "gt" | .slt => "slt" | .sgt => "sgt"
  | .byte => "byte" | .shl => "shl" | .shr => "shr" | .sar => "sar" | .clz => "clz"
  | .calldatasize => "calldatasize" | .returndatasize => "returndatasize" | .pop => "pop"
  | .push _ | .dup _ | .swap _ | .exchange _ _ => none

/-- The name of an effect without operands. -/
def effectName : Machine.Effect → Option String
  | .mload => "mload" | .mstore => "mstore" | .mstore8 => "mstore8" | .msize => "msize"
  | .sload => "sload" | .sstore => "sstore" | .tload => "tload" | .tstore => "tstore"
  | .calldataload => "calldataload" | .calldatasize => "calldatasize"
  | .callvalue => "callvalue" | .caller => "caller" | .address => "address"
  | .returndatasize => "returndatasize" | .keccak256 => "keccak256"
  | .calldatacopy => "calldatacopy" | .mcopy => "mcopy" | .returndatacopy => "returndatacopy"
  | .gas => "gas" | .codecopy => "codecopy" | .create => "create" | .create2 => "create2"
  | .log _ | .env _ | .call _ | .immutable .. => none

/-- The classification of one instruction. -/
def tag : Instr → Tag
  | .op (.stack (.push v)) => .push v.toNat
  | .op (.stack (.dup i)) => .dup i.val
  | .op (.stack (.swap i)) => .swap i.val
  | .op (.stack op) => match opName op with
    | some n => .stack n
    | none => .other
  | .op .store => .store
  | .op .load => .load
  | .op .storeByte => .mem "storeByte"
  | .op .size => .mem "size"
  | .op .copy => .mem "copy"
  | .op .hash => .mem "hash"
  | .effect (.log n) a => .log n a
  | .effect (.env name) a => .env name a
  | .effect (.call .staticcall) a => if a = 6 then .staticcall else .other
  | .effect e a => match effectName e with
    | some n => .effect n a
    | none => .other
  | .jump t => .jump t
  | .jumpi t => .jumpi t
  | .pushLabel t => .pushLabel t
  | .jumpDyn => .jumpDyn
  | .jumpiDyn => .jumpiDyn
  | .stop => .stop
  | .ret => .ret
  | .revert => .revert
  | .jumpTable _ | .invalid => .other

/-- The blocks of a program, each instruction classified. -/
def tags (p : Program) : Array (Array Tag) :=
  (p.blocks.map fun b => (b.map tag).toArray).toArray

/-! ## Block counts and call sites

The stage proofs' fuels: a loop-free run visits each block at most once, and each internal call
site (a MIR call, a call effect or a pushed return label) runs its callees' blocks again. -/

/-- An effect that calls out. -/
def effectIsCall : Machine.Effect → Bool
  | .call _ => true
  | _ => false

/-- The blocks of an EVM IR program. -/
def evmBlocks (p : Program) : Nat := p.blocks.length

/-- The call sites of an EVM IR program: its pushed labels and its call effects. -/
def evmCalls (p : Program) : Nat :=
  p.blocks.foldl (fun n b => b.foldl (fun n i => match i with
    | .pushLabel _ => n + 1
    | .effect e _ => if effectIsCall e then n + 1 else n
    | _ => n) n) 0

/-- The blocks of a lowered MIR module, over all its functions. -/
def mirBlocks (m : MIR.Lowered.Module) : Nat :=
  m.functions.foldl (fun n f => n + f.blocks.length) 0

/-- The call sites of a lowered MIR module: its calls and its call effects. -/
def mirCalls (m : MIR.Lowered.Module) : Nat :=
  m.functions.foldl (fun n f => f.blocks.foldl (fun n b => b.insts.foldl (fun n i => match i with
    | .call .. => n + 1
    | .effect _ e _ => if effectIsCall e then n + 1 else n
    | _ => n) n) n) 0

/-- A bound on the blocks a run visits: the block count when the program makes no call and does
not loop, times the square of one more than its call sites, times one more than the iterations
its loops make in all (a claim the end proof checks). -/
def fuelOf (blocks calls loops : Nat) : Nat := blocks * (1 + calls) ^ 2 * (1 + loops)

end Certify.Stages
