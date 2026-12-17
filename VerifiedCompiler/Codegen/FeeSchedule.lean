import VerifiedCompiler.EVM.ABI

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! The table only assumes the fees of actually executable instructions.
    Verify this extension on a concrete Osaka configuration. -/
open Gate

structure Schedule (c : Config) : Prop extends toNative : Native.Tariff c where
  rem : available c 0x06 = opInfo 5 2 1
  conj : available c 0x16 = opInfo 3 2 1
  xorOp : available c 0x18 = opInfo 3 2 1
  slt : available c 0x12 = opInfo 3 2 1
  sgt : available c 0x13 = opInfo 3 2 1
  sdiv : available c 0x05 = opInfo 5 2 1
  smod : available c 0x07 = opInfo 5 2 1
  signExt : available c 0x0b = opInfo 5 2 1
  ashr : available c 0x1d = opInfo 3 2 1
  readByte : available c 0x1a = opInfo 3 2 1
  modAdd : available c 0x08 = opInfo 8 3 1
  modMul : available c 0x09 = opInfo 8 3 1
  leading : available c 0x1e = opInfo 5 1 1

def price (n : Nat) : Opcode :=
   if n = 0x11 then opInfo 3 2 1
   else if n = 0x15 then opInfo 3 1 1
   else if 128 ≤ n ∧ n < 144 then opInfo 3 (n-128+1) (n-128+2)
   else if 144 ≤ n ∧ n < 160 then opInfo 3 (n-144+2) (n-144+2)
   else if n = 80 then opInfo 2 1 0
   else if n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 11 then opInfo 5 2 1
   else if n = 0x16 ∨ n = 0x18 ∨ n = 0x12 ∨ n = 0x13 ∨ n = 0x1d ∨ n = 0x1a then opInfo 3 2 1
   else if n = 8 ∨ n = 9 then opInfo 8 3 1
   else if n = 0x1e then opInfo 5 1 1
   else Series.price n

def osaka (root : Address) : Config :=
  {fork:=.osaka,root,opcodes:=(List.range 256).map price}

theorem priceAt (root : Address) (n : Nat) (hi : n < 256) :
    available (osaka root) n = price n := by
  simp [osaka,available,hi]

theorem inherited (root : Address) : Series.Tariff (osaka root) := by
  have active : ∀ n, 1 ≤ n → n ≤ 32 → available (osaka root) (0x5f+n) = opInfo 3 0 1 := by
    intro n lo hi
    rw [priceAt _ _ (by omega)]
    have h : ∀ i : Fin 32, price (0x5f+(i.val+1))=opInfo 3 0 1 := by decide +kernel
    simpa [Nat.sub_add_cancel lo] using h ⟨n-1,by omega⟩
  have book : Book (osaka root) := by
    refine ⟨rfl,?_,active,?_,?_,?_,?_,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  have tab : Deposit.Table (osaka root) := by
    refine ⟨book,?_⟩
    intro t
    cases t with
    | false => exact ⟨5000,priceAt root 0x55 (by decide)⟩
    | true => exact ⟨100,priceAt root 0x5d (by decide)⟩
  have plus : Plus (osaka root) := ⟨tab,priceAt root 0x80 (by decide)⟩
  have gets : ∀ t, ∃ cost, available (osaka root) (Gate.load t).toNat = opInfo cost 1 1 := by
    intro t
    cases t with
    | false => exact ⟨2100,priceAt root 0x54 (by decide)⟩
    | true => exact ⟨100,priceAt root 0x5c (by decide)⟩
  have gate : Prices (osaka root) := by
    refine ⟨plus,?_,?_,?_,?_,?_,?_,?_,?_,gets,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  have more : Fused.Table (osaka root) := by
    refine ⟨gate,?_,?_,?_,?_,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  refine ⟨more,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [priceAt _ _ (by decide)];rfl

theorem original (root : Address) : Tape.Tariff (osaka root) := by
  refine ⟨inherited root,?_,?_,?_⟩
  · intro n
    rw [priceAt root _ (by omega)]
    rw [price,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),show 128+n.val-128=n.val by omega]
  · intro n
    rw [priceAt root _ (by omega)]
    rw [price,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),show 144+n.val-144=n.val by omega]
  · exact priceAt root 80 (by decide)

theorem prices (root : Address) : Native.Tariff (osaka root) :=
  ⟨original root,priceAt root 0x11 (by decide),priceAt root 0x15 (by decide)⟩

theorem supported (root : Address) : Schedule (osaka root) := by
  refine ⟨prices root,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [priceAt root _ (by decide)];rfl

inductive Unary where
  | inv | isZero | clz
  deriving BEq, DecidableEq, Repr

def Unary.code : Unary → Byte
  | .inv => 0x19
  | .isZero => 0x15
  | .clz => 0x1e

def Unary.gas : Unary → Nat
  | .inv => 3
  | .isZero => 3
  | .clz => 5

def Unary.apply : Unary → Word → Word
  | .inv => Evm.not
  | .isZero => Evm.iszero
  | .clz => Evm.clz

theorem Unary.acts {cfg : Config} (book : Schedule cfg) (k : Unary)
    (x : Word) (stk : List Word) (bound : stk.length+1 ≤ 1024) :
    Acts cfg [k.code] k.gas 1 (x::stk) (k.apply x::stk) := by
  cases k with
  | inv =>
    exact arithmetic book.toBook 0x19 .not 3 1 book.complement rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | isZero =>
    exact arithmetic book.toBook 0x15 .iszero 3 1 book.isZero rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | clz =>
    exact arithmetic book.toBook 0x1e .clz 5 1 book.leading rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)

inductive Binary where
  | add | mul | sub | div | sdiv | mod | smod | signextend | lt | gt | slt | sgt | eq | band | bor | bxor | byte | shl | shr | sar
  deriving BEq, DecidableEq, Repr

def Binary.code : Binary → Byte
  | .add => 0x01
  | .mul => 0x02
  | .sub => 0x03
  | .div => 0x04
  | .sdiv => 0x05
  | .mod => 0x06
  | .smod => 0x07
  | .signextend => 0x0b
  | .lt => 0x10
  | .gt => 0x11
  | .slt => 0x12
  | .sgt => 0x13
  | .eq => 0x14
  | .band => 0x16
  | .bor => 0x17
  | .bxor => 0x18
  | .byte => 0x1a
  | .shl => 0x1b
  | .shr => 0x1c
  | .sar => 0x1d

def Binary.gas : Binary → Nat
  | .add => 3
  | .mul => 5
  | .sub => 3
  | .div => 5
  | .sdiv => 5
  | .mod => 5
  | .smod => 5
  | .signextend => 5
  | .lt => 3
  | .gt => 3
  | .slt => 3
  | .sgt => 3
  | .eq => 3
  | .band => 3
  | .bor => 3
  | .bxor => 3
  | .byte => 3
  | .shl => 3
  | .shr => 3
  | .sar => 3

def Binary.apply : Binary → Word → Word → Word
  | .add => Evm.add
  | .mul => Evm.mul
  | .sub => Evm.sub
  | .div => Evm.div
  | .sdiv => Evm.sdiv
  | .mod => Evm.mod
  | .smod => Evm.smod
  | .signextend => Evm.signextend
  | .lt => Evm.lt
  | .gt => Evm.gt
  | .slt => Evm.slt
  | .sgt => Evm.sgt
  | .eq => Evm.eq
  | .band => Evm.and
  | .bor => Evm.or
  | .bxor => Evm.xor
  | .byte => Evm.byte
  | .shl => Evm.shl
  | .shr => Evm.shr
  | .sar => Evm.sar

theorem Binary.acts {cfg : Config} (book : Schedule cfg) (k : Binary)
    (x y : Word) (stk : List Word) (bound : stk.length+2 ≤ 1024) :
    Acts cfg [k.code] k.gas 1 (x::y::stk) (k.apply x y::stk) := by
  cases k with
  | add =>
    exact arithmetic book.toBook 0x01 .add 3 2 book.addW rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | mul =>
    exact arithmetic book.toBook 0x02 .mul 5 2 book.mul rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | sub =>
    exact arithmetic book.toBook 0x03 .sub 3 2 book.sub rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | div =>
    exact arithmetic book.toBook 0x04 .div 5 2 book.div rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | sdiv =>
    exact arithmetic book.toBook 0x05 .sdiv 5 2 book.sdiv rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | mod =>
    exact arithmetic book.toBook 0x06 .mod 5 2 book.rem rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | smod =>
    exact arithmetic book.toBook 0x07 .smod 5 2 book.smod rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | signextend =>
    exact arithmetic book.toBook 0x0b .signextend 5 2 book.signExt rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | lt =>
    exact arithmetic book.toBook 0x10 .lt 3 2 book.lt rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | gt =>
    exact arithmetic book.toBook 0x11 .gt 3 2 book.gt rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | slt =>
    exact arithmetic book.toBook 0x12 .slt 3 2 book.slt rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | sgt =>
    exact arithmetic book.toBook 0x13 .sgt 3 2 book.sgt rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | eq =>
    exact arithmetic book.toBook 0x14 .eq 3 2 book.eq rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | band =>
    exact arithmetic book.toBook 0x16 .and 3 2 book.conj rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | bor =>
    exact arithmetic book.toBook 0x17 .or 3 2 book.orCost rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | bxor =>
    exact arithmetic book.toBook 0x18 .xor 3 2 book.xorOp rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | byte =>
    exact arithmetic book.toBook 0x1a .byte 3 2 book.readByte rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | shl =>
    exact arithmetic book.toBook 0x1b .shl 3 2 book.shiftL rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | shr =>
    exact arithmetic book.toBook 0x1c .shr 3 2 book.shiftR rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | sar =>
    exact arithmetic book.toBook 0x1d .sar 3 2 book.ashr rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)

inductive Triple where
  | addmod | mulmod
  deriving BEq, DecidableEq, Repr

def Triple.code : Triple → Byte
  | .addmod => 0x08
  | .mulmod => 0x09

def Triple.gas : Triple → Nat
  | .addmod => 8
  | .mulmod => 8

def Triple.apply : Triple → Word → Word → Word → Word
  | .addmod => Evm.addmod
  | .mulmod => Evm.mulmod

theorem Triple.acts {cfg : Config} (book : Schedule cfg) (k : Triple)
    (x y z : Word) (stk : List Word) (bound : stk.length+3 ≤ 1024) :
    Acts cfg [k.code] k.gas 1 (x::y::z::stk) (k.apply x y z::stk) := by
  cases k with
  | addmod =>
    exact arithmetic book.toBook 0x08 .addmod 8 3 book.modAdd rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)
  | mulmod =>
    exact arithmetic book.toBook 0x09 .mulmod 8 3 book.modMul rfl
      (by decide) (by simp) (by simp;omega) (fun _ => rfl)

end WordVM

end
