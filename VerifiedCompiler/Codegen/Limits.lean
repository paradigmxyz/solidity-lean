import VerifiedCompiler.Codegen.Control

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Straight-line IR with a distinguished failure reason and arbitrarily
    many results. The failure flag is evaluated even when the result list
    is empty. There are no gas, memory or termination premises on the
    source, even for the reverting path. -/
abbrev Input := Nat → Word
abbrev Reply := Except Word (List Word)
def success : Reply → Bool
  | .ok _ => true
  | .error _ => false
def replyData : Reply → List Byte
  | .ok xs => flatten xs
  | .error x => report x

structure Clause where
  reason : Signal
  values : List Signal

namespace Clause
variable (b : Clause)

def denote (a : Input) : Reply :=
  let z := b.reason.eval a
  if z = 0 then .ok (outputs a b.values) else .error z

def first := b.reason.emit.join (inst 0x80 3)
def payload (pc : Nat) (x : Word) :=
  b.first.join (choose (pc+b.first.bytes.length) (answer b.values) panic x)
def code (pc : Nat) := (b.payload pc 0).bytes
def spot (pc : Nat) := dest (pc+b.first.bytes.length) (answer b.values)

theorem static (pc : Nat) (x : Word) : (b.payload pc x).bytes = b.code pc := rfl

theorem exactFirst : Exact b.first :=
  (soundEncoding _).join (goodInst 0x80 3 (by decide))

theorem correctLayout (pc : Nat) (x : Word) : Exact (b.payload pc x) :=
  b.exactFirst.join (exactChoice _ _ (answerCorrect _) errorCorrect)

def room : Prop :=
  b.reason.depth+1 < 1024 ∧ b.values.length ≤ 2048 ∧
  ∀ e ∈ b.values, e.depth+2 < 1024

theorem layout (pc : Nat) : pc + (b.code pc).length = b.spot pc + 1 + panic.bytes.length := by
  simp only [code,payload,Piece.join,choose,front,List.length_append,flagLen,List.length_cons,
     spot,dest]
  omega

theorem execute {c : Config} (k : Schedule c) (f : Frame) (pc : Nat) (key : Word)
    (empty : f.memory = []) (fits : b.room) (bound : b.spot pc < 65536) :
    let a := Tape.args f.environment.input
    let r := b.denote a
    StopsAt c f pc (b.payload pc (b.reason.eval a)) [key] (success r) (replyData r) := by
  intro a r
  let x := b.reason.eval a
  obtain ⟨flagDepth,amount,depth⟩ := fits
  have test : Runs c f b.first [key] [x,x,key] :=
    (value k f b.reason [key] (by simp;omega)).pair
      (Runs.pure _ (duplicate k.toPlus x [key] (by simp)))
  have ok := returns k f b.values (stk:=[x,key]) empty amount (by simp)
    (fun e m => by have := depth e m;simp only [List.length_cons,List.length_nil];omega)
  have bad := panicExit k f x (stk:=[key]) (by simp) empty
  refine test.attach b.exactFirst ?_
  change StopsAt c f _ (choose _ _ _ x) [x,x,key] _ _
  by_cases eq : x = 0
  · have valid : r = .ok (outputs a b.values) := ite_eq_left eq
    rw [valid,eq]
    rw [eq] at ok
    exact chooseZero k f _ _ bound (by simp) (terminal ok)
  · have valid : r = .error x := ite_eq_right eq
    rw [valid]
    exact chooseNonzero k f _ _ x eq bound (by simp) (answerCorrect _) (terminal bad)

def validRoom : Bool :=
  decide (b.reason.depth+1 < 1024 ∧ b.values.length ≤ 2048) &&
    b.values.all (fun e => decide (e.depth+2 < 1024))

theorem validRoom_iff : b.validRoom = true ↔ b.room := by
  simp [validRoom,room,List.all_eq_true,and_assoc]

def cost := b.first.gas + (13 + max (answer b.values).gas (1+panic.gas))
def work := b.first.steps + (2 + max (answer b.values).steps (1+panic.steps))

theorem funded (pc : Nat) (x : Word) :
    (b.payload pc x).gas ≤ b.cost ∧ (b.payload pc x).steps ≤ b.work := by
  simp only [cost,work,payload,choose,Piece.join]
  split <;> omega

end Clause
end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Unsigned source operations and Solidity check flags. Comparisons
    and arithmetic use natural-number bounds at source. -/
abbrev limit := 2^256
def flagWord (p : Prop) [Decidable p] : Word := if p then 1 else 0

def carryAdd (x y : Word) : Prop := limit ≤ x.toNat+y.toNat
def carryMul (x y : Word) : Prop := limit ≤ x.toNat*y.toNat
instance (x y : Word) : Decidable (carryAdd x y) := inferInstanceAs (Decidable (limit ≤ x.toNat+y.toNat))
instance (x y : Word) : Decidable (carryMul x y) := inferInstanceAs (Decidable (limit ≤ x.toNat*y.toNat))

theorem zeroTest (x : Word) : Evm.iszero x = flagWord (x=0) := by
  by_cases h : x = 0 <;> simp [Evm.iszero,flagWord,h]

theorem ltTest (x y : Word) : Evm.lt x y = flagWord (x.toNat < y.toNat) := by
  simp [Evm.lt,flagWord,BitVec.ult_iff_toNat_lt]

theorem gtTest (x y : Word) : Evm.gt x y = flagWord (y.toNat < x.toNat) := ltTest _ _

theorem eqTest (x y : Word) : Evm.eq x y = flagWord (x = y) := by
  simp [Evm.eq,flagWord]

theorem flagCongr {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q) :
    flagWord p = flagWord q := by
  by_cases h : p
  · simp only [flagWord,h,e.mp h,ite_true]
  · simp only [flagWord,h,mt e.mpr h,ite_false]

theorem addOverflow (x y : Word) :
    Evm.lt (Evm.add x y) x = flagWord (carryAdd x y) := by
  rw [ltTest, Evm.add, BitVec.toNat_add]
  apply flagCongr
  unfold carryAdd limit
  have := x.isLt
  have := y.isLt
  omega

theorem upper : full.toNat + 1 = limit := by decide +kernel

theorem product (x y : Word) (pos : y ≠ 0) :
    full.toNat / y.toNat < x.toNat ↔ carryMul x y := by
  have nonzero : 0 < y.toNat := Nat.pos_of_ne_zero (by
    intro h;exact pos (BitVec.eq_of_toNat_eq h))
  rw [Nat.div_lt_iff_lt_mul nonzero]
  unfold carryMul
  rw [←upper]
  omega

theorem mulOverflow (x y : Word) :
    Evm.mul (Evm.iszero (Evm.iszero y)) (Evm.gt x (Evm.div full y)) =
      flagWord (carryMul x y) := by
  by_cases h : y = 0
  · subst y
    simp [zeroTest,flagWord,Evm.mul,carryMul,limit]
  · rw [gtTest,Evm.div,BitVec.toNat_udiv,zeroTest,zeroTest]
    have yy : flagWord (flagWord (y=0)=0) = 1 := by
      unfold flagWord
      rw [ite_eq_right h, ite_eq_left rfl]
    rw [yy,Evm.mul]
    rw [flagCongr (product x y h)]
    simp

theorem sumExact (x y : Word) (h : ¬carryAdd x y) :
    (Evm.add x y).toNat = x.toNat+y.toNat := by
  rw [Evm.add,BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]

theorem prodExact (x y : Word) (h : ¬carryMul x y) :
    (Evm.mul x y).toNat = x.toNat*y.toNat := by
  rw [Evm.mul,BitVec.toNat_mul,Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]

theorem subExact (x y : Word) (h : ¬ x.toNat < y.toNat) :
    (Evm.sub x y).toNat = x.toNat-y.toNat := by
  rw [Evm.sub,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_lt h))]

theorem divExact (x y : Word) : (Evm.div x y).toNat = x.toNat/y.toNat :=
  BitVec.toNat_udiv

theorem modExact (x y : Word) (h : y ≠ 0) : (Evm.mod x y).toNat = x.toNat%y.toNat := by
  simp only [Evm.mod,beq_eq_false_iff_ne.mpr h, Bool.cond_false, BitVec.toNat_umod]

theorem ternarySum (x y n : Word) (h : n ≠ 0) :
    (Evm.addmod x y n).toNat = (x.toNat+y.toNat)%n.toNat := by
  have hn := n.isLt
  have lt := x.isLt
  have rt := y.isLt
  have pos : 0 < n.toNat := Nat.pos_of_ne_zero (fun z => h (BitVec.eq_of_toNat_eq z))
  have size := Nat.mod_lt (x.toNat+y.toNat) pos
  simp only [Evm.addmod,beq_eq_false_iff_ne.mpr h,Bool.cond_false,BitVec.toNat_setWidth,
    BitVec.toNat_umod,BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt (show x.toNat < 2^512 by omega),
    Nat.mod_eq_of_lt (show y.toNat < 2^512 by omega),
    Nat.mod_eq_of_lt (show n.toNat < 2^512 by omega),
    Nat.mod_eq_of_lt (show x.toNat+y.toNat < 2^512 by omega),
    Nat.mod_eq_of_lt (Nat.lt_trans size hn)]

set_option exponentiation.threshold 512 in
theorem ternaryProd (x y n : Word) (h : n ≠ 0) :
    (Evm.mulmod x y n).toNat = (x.toNat*y.toNat)%n.toNat := by
  have hn := n.isLt
  have lt := x.isLt
  have rt := y.isLt
  have pos : 0 < n.toNat := Nat.pos_of_ne_zero (fun z => h (BitVec.eq_of_toNat_eq z))
  have size := Nat.mod_lt (x.toNat*y.toNat) pos
  have big : x.toNat*y.toNat < 2^512 := by
    have v := Nat.mul_lt_mul_of_lt_of_lt lt rt
    exact v
  simp only [Evm.mulmod,beq_eq_false_iff_ne.mpr h,Bool.cond_false,BitVec.toNat_setWidth,
    BitVec.toNat_umod,BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt (show x.toNat < 2^512 by omega),
    Nat.mod_eq_of_lt (show y.toNat < 2^512 by omega),
    Nat.mod_eq_of_lt (show n.toNat < 2^512 by omega),
    Nat.mod_eq_of_lt big,Nat.mod_eq_of_lt (Nat.lt_trans size hn)]

end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! An explicit check channel, so an error in an expression discarded
    by a conditional or a short-circuiting boolean is not observed. -/
namespace Signal

def zero := literal 0
def one := literal 1
def no (x : Signal) := unary .isZero x
def yes (x : Signal) := no (no x)
def withFlag (x : Signal) (n : Word) := binary .mul x (literal n)

/-- mask = 0xFF..FF on false, zero on true. -/
def blend (condition t e : Signal) : Signal :=
  binary .bxor t (binary .band (binary .sub zero (no condition)) (binary .bxor t e))

/-- The scalar IR is total, even in the unselected expression. -/
def select : Signal → Signal → Signal → Signal
  | .literal v,t,e => if v = 0 then e else t
  | k, .literal x, .literal y => if x = y then literal x else blend k (literal x) (literal y)
  | k,t,e => blend k t e

/-- Left-biased exception sequencing. This operator, unlike or, retains
    the exact error if both subexpressions fail. -/
def first (x y : Signal) : Signal :=
  match x,y with
  | .literal v,e => if v = 0 then e else x
  | _,.literal v => if v = 0 then x else binary .add x (binary .mul (no x) y)
  | _,_ => binary .add x (binary .mul (no x) y)

@[simp] theorem evalZero (a : Input) : zero.eval a = 0 := rfl
@[simp] theorem evalOne (a : Input) : one.eval a = 1 := rfl
theorem negative (a : Input) (x : Signal) :
    (no x).eval a = flagWord (x.eval a = 0) := zeroTest _
theorem positive (a : Input) (x : Signal) :
    (yes x).eval a = flagWord (x.eval a ≠ 0) := by
  rw [yes,negative,negative]
  by_cases h : x.eval a = 0
  · rw [h];rfl
  · unfold flagWord
    rw [ite_eq_right h,ite_eq_left h,ite_eq_left rfl]

theorem timesCode {p : Prop} [Decidable p] {a : Input} {x : Signal}
    (h : x.eval a = flagWord p) (n : Word) :
    (withFlag x n).eval a = if p then n else 0 := by
  change (x.eval a)*n = _
  rw [h]
  by_cases r : p <;> simp [flagWord,r]

theorem blendLaw (a : Input) (k t e : Signal) :
    (blend k t e).eval a = if k.eval a = 0 then e.eval a else t.eval a := by
  change (t.eval a ^^^ ((0 - (no k).eval a) &&& (t.eval a ^^^ e.eval a))) = _
  rw [negative,flagWord]
  split
  · rw [show (0:Word)-1 = BitVec.allOnes 256 by decide]
    rw [BitVec.allOnes_and,←BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · simp

theorem selects (a : Input) (k t e : Signal) :
    (select k t e).eval a = if k.eval a = 0 then e.eval a else t.eval a := by
  unfold select
  split
  · simp only [eval];split <;> simp_all
  · split
    · rename_i h
      cases h
      simp
    exact blendLaw _ _ _ _
  exact blendLaw _ _ _ _

theorem prefer (a : Input) (x y : Signal) :
    (first x y).eval a = if x.eval a = 0 then y.eval a else x.eval a := by
  have general : (binary .add x (binary .mul (no x) y)).eval a =
      if x.eval a = 0 then y.eval a else x.eval a := by
    change x.eval a + ((no x).eval a * y.eval a) = _
    rw [negative,flagWord]
    split <;> rename_i h <;> simp [h]
  unfold first
  split
  · simp only [eval];split <;> simp_all [eval]
  · split
    · rename_i h
      subst_vars
      split <;> simp_all [eval]
    exact general
  exact general

end Signal
end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Source rules for unsigned Solidity. Shifts use the entire RHS as
    the distance. The two division errors and both modulus checks
    remain active inside an unchecked block. -/
abbrev Scalar := Except Word Word
def decode (fail result : Word) : Scalar :=
  if fail = 0 then .ok result else .error fail

inductive UIntOp where
  | add | sub | mul | div | mod | band | bor | bxor | shl | shr
  | lt | gt | eq | ne | le | ge
  deriving BEq, DecidableEq, Repr

namespace UIntOp
open Signal

def issue (wrap : Bool) (x y : Word) : UIntOp → Word
  | .add => if wrap then 0 else if carryAdd x y then 0x11 else 0
  | .sub => if wrap then 0 else if x.toNat < y.toNat then 0x11 else 0
  | .mul => if wrap then 0 else if carryMul x y then 0x11 else 0
  | .div | .mod => if y = 0 then 0x12 else 0
  | _ => 0

def result (x y : Word) : UIntOp → Word
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .div => Series.w (x.toNat/y.toNat)
  | .mod => if y = 0 then 0 else Series.w (x.toNat%y.toNat)
  | .band => x &&& y
  | .bor => x ||| y
  | .bxor => x ^^^ y
  | .shl => if y.toNat < 256 then x <<< y.toNat else 0
  | .shr => if y.toNat < 256 then x >>> y.toNat else 0
  | .lt => flagWord (x.toNat < y.toNat)
  | .gt => flagWord (y.toNat < x.toNat)
  | .eq => flagWord (x = y)
  | .ne => flagWord (x ≠ y)
  | .le => flagWord (x.toNat ≤ y.toNat)
  | .ge => flagWord (y.toNat ≤ x.toNat)

def apply (wrap : Bool) (op : UIntOp) (x y : Word) :=
  decode (op.issue wrap x y) (op.result x y)

def trap (wrap : Bool) (s t : Signal) : UIntOp → Signal
  | .add => if wrap then zero else withFlag (binary .lt (binary .add s t) s) 0x11
  | .sub => if wrap then zero else withFlag (binary .lt s t) 0x11
  | .mul => if wrap then zero else withFlag
      (binary .mul (yes t) (binary .gt s (binary .div (literal full) t))) 0x11
  | .div | .mod => withFlag (no t) 0x12
  | _ => zero

def lower (s t : Signal) : UIntOp → Signal
  | .add => binary .add s t
  | .sub => binary .sub s t
  | .mul => binary .mul s t
  | .div => binary .div s t
  | .mod => binary .mod s t
  | .band => binary .band s t
  | .bor => binary .bor s t
  | .bxor => binary .bxor s t
  | .shl => binary .shl t s
  | .shr => binary .shr t s
  | .lt => binary .lt s t
  | .gt => binary .gt s t
  | .eq => binary .eq s t
  | .ne => no (binary .eq s t)
  | .le => no (binary .gt s t)
  | .ge => no (binary .lt s t)

theorem checked (a : Input) (w : Bool) (op : UIntOp) (s t : Signal) :
    (op.trap w s t).eval a = op.issue w (s.eval a) (t.eval a) := by
  cases op <;> cases w <;> try rfl
  · exact timesCode (x:=binary .lt (binary .add s t) s) (a:=a) (addOverflow (s.eval a) (t.eval a)) _
  · exact timesCode (x:=binary .lt s t) (a:=a) (ltTest (s.eval a) (t.eval a)) _
  · exact timesCode (x:=binary .mul (yes t) (binary .gt s (binary .div (literal full) t)))
      (a:=a) (mulOverflow (s.eval a) (t.eval a)) _
  all_goals exact timesCode (negative a t) _

theorem invert (p q : Prop) [Decidable p] [Decidable q] (h : ¬p ↔ q) :
    Evm.iszero (flagWord p) = flagWord q := by
  rw [zeroTest]
  apply flagCongr
  rw [←h]
  by_cases a : p <;> simp [flagWord,a]

theorem lowered (a : Input) (op : UIntOp) (s t : Signal) :
    (op.lower s t).eval a = op.result (s.eval a) (t.eval a) := by
  let x := s.eval a
  let y := t.eval a
  cases op with
  | div =>
    change Evm.div x y = Series.w (x.toNat/y.toNat)
    rw [←divExact];simp [Series.w]
  | mod =>
    change Evm.mod x y = if y = 0 then 0 else Series.w (x.toNat%y.toNat)
    split
    · simp_all [Evm.mod]
    · rename_i h
      rw [←modExact _ _ h];simp [Series.w]
  | shl =>
    change Evm.shl y x = if y.toNat < 256 then x <<< y.toNat else 0
    simp [Evm.shl,BitVec.ult_iff_toNat_lt]
  | shr =>
    change Evm.shr y x = if y.toNat < 256 then x >>> y.toNat else 0
    simp [Evm.shr,BitVec.ult_iff_toNat_lt]
  | lt => exact ltTest _ _
  | gt => exact gtTest _ _
  | eq => exact eqTest _ _
  | ne =>
    change Evm.iszero (Evm.eq x y) = _
    rw [eqTest];exact invert _ _ Iff.rfl
  | ge =>
    change Evm.iszero (Evm.lt x y) = _
    rw [ltTest];exact invert _ _ Nat.not_lt
  | le =>
    change Evm.iszero (Evm.gt x y) = _
    rw [gtTest];exact invert _ _ Nat.not_lt
  | _ => rfl

end UIntOp
end WordVM

end
