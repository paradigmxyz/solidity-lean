import VerifiedCompiler.Arithmetic.Bounds

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Width
open WordVM

/-! Unconditional width rules. For subtraction the mathematical
    difference is signed; if unchecked, wrap that difference modulo
    the source width, even for an unbounded intermediate. -/

def delta (n : Size) (wrap : Bool) (x y : Nat) : Scalar :=
    if wrap then .ok (BitVec.ofInt 256 (((x:Int)-(y:Int)) % (modulus n:Int)))
    else if x < y then .error 17 else finish n false (x-y)

theorem kWord (v : Word) : BitVec.ofInt 256 (v.toNat:Int) = v := by
   rw [signNat,Series.w,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem minusWord (x y : Word) :
    BitVec.ofInt 256 ((x.toNat:Int)-y.toNat) = x-y := by
   apply BitVec.eq_of_toInt_eq
   rw [BitVec.toInt_ofInt,BitVec.toInt_sub,BitVec.toInt_eq_toNat_bmod (x:=x),
        BitVec.toInt_eq_toNat_bmod (x:=y),Int.bmod_sub_bmod, Int.sub_bmod_bmod]

theorem clippedInt (n : Size) (k : Int) :
   clipped n (BitVec.ofInt 256 k) = BitVec.ofInt 256 (k % (modulus n : Int)) := by
   rw [clipped,←signNat,BitVec.toNat_ofInt,Int.natCast_emod,
       Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
       Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr (divides n))]

theorem differenceLaw (n : Size) (wrap : Bool) (x y : Word) :
    down n wrap (UIntOp.apply wrap .sub x y) = delta n wrap x.toNat y.toNat := by
    cases wrap
    case true =>
       change Except.ok (clipped n (x-y)) = (_ : Scalar)
       rw [←minusWord x y,clippedInt];rfl
    by_cases small : x.toNat < y.toNat
    · simp [delta,UIntOp.apply,UIntOp.issue,WordVM.decode,small,down]
    simp only [delta,UIntOp.apply,UIntOp.issue,WordVM.decode,small,UIntOp.result,
       Bool.false_eq_true,ite_false,ite_true]
    have u := difference x y (Nat.le_of_not_gt small)
    rw [←u]
    have v : widenThen false (x-y).toNat = .ok (x-y) := by
       have h : (x-y).toNat < limit := (x-y).isLt
       simp only [widenThen,h,decide_true,Bool.or_true,ite_true,Series.w,
          BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [←agreesWithNat,v]

/-- Only the three potentially overflowing operators insert a width
    test. For unsigned division and remainder a canonical dividend
    bounds the result. Both still panic on zero divisors. -/
inductive Math where
   | add | sub | mul | div | mod
   deriving Repr,BEq,DecidableEq

def Math.unsigned (n : Size) (wrap : Bool) (x y : Nat) : Math → Scalar
   | .add => finish n wrap (x+y)
   | .sub => delta n wrap x y
   | .mul => finish n wrap (x*y)
   | .div => if y=0 then .error 18 else .ok (Series.w (x/y))
   | .mod => if y=0 then .error 18 else .ok (Series.w (x%y))

def Math.unsignedCode (n : Size) (wrap : Bool) (x y : Term) : Math → Term
   | .add => narrow n wrap (.pair wrap .add x y)
   | .sub => narrow n wrap (.pair wrap .sub x y)
   | .mul => narrow n wrap (.pair wrap .mul x y)
   | .div => .pair wrap .div x y
   | .mod => .pair wrap .mod x y

theorem overTerms (n : Size) (wrap : Bool) (x y : Term) (op : UIntOp)
    (f : Word → Word → Scalar) (law : ∀ u v, down n wrap (UIntOp.apply wrap op u v) = f u v)
    (a : Input) : (narrow n wrap (.pair wrap op x y)).eval a = lift2 f (x.eval a) (y.eval a) := by
    rw [narrowed,Term.eval]
    cases x.eval a with
    | error => rfl
    | ok u =>
      cases y.eval a with
      | error => rfl
      | ok v => exact law u v

theorem unsignedLaw (a : Input) (op : Math) (n : Size) (wrap : Bool) (x y : Term) :
   (op.unsignedCode n wrap x y).eval a =
     lift2 (fun u v => op.unsigned n wrap u.toNat v.toNat) (x.eval a) (y.eval a) := by
   cases op
   · exact overTerms n wrap x y .add _ (sumLaw n wrap) a
   · exact overTerms n wrap x y .sub _ (differenceLaw n wrap) a
   · exact overTerms n wrap x y .mul _ (productLaw n wrap) a
   all_goals
     rw [Math.unsignedCode,Term.eval]
     cases x.eval a with
     | error => rfl
     | ok u =>
       cases y.eval a with
       | error => rfl
       | ok v =>
         have eq : v.toNat = 0 ↔ v = 0 := BitVec.toNat_inj (x:=v) (y:=(0:Word))
         by_cases h : v = 0
         · subst v; rfl
         simp only [lift2,bind,Except.bind,UIntOp.apply,UIntOp.issue,UIntOp.result,
            WordVM.decode,h,Math.unsigned,eq,ite_false,ite_true]
def Math.integer (n : Size) (wrap : Bool) (x y : Int) : Math → Scalar
  | .add => finishInt n wrap (x+y)
  | .sub => finishInt n wrap (x-y)
  | .mul => finishInt n wrap (x*y)
  | .div => if y = 0 then .error 18 else finishInt n wrap (x.tdiv y)
  | .mod => if y = 0 then .error 18 else finishInt n wrap (x.tmod y)

def Math.signedCode (n : Size) (wrap : Bool) (x y : Term) : Math → Term
  | .add => signedSum n false wrap x y
  | .sub => signedSum n true wrap x y
  | .mul => factor .mul n wrap x y
  | .div => factor .div n wrap x y
  | .mod => factor .mod n wrap x y

theorem signedLaw (a : Input) (op : Math) (n : Size) (wrap : Bool) (x y : Term) :
   (op.signedCode n wrap x y).eval a =
     lift2 (fun u v => op.integer n wrap u.toInt v.toInt) (x.eval a) (y.eval a) := by
   cases op
   · exact sumAll a n false wrap x y
   · exact sumAll a n true wrap x y
   · exact factorLaw a .mul n wrap x y
   all_goals rw [Math.signedCode,factorLaw];congr 1;funext u v
   · simp only [answer,dropped,show (Factor.div != Factor.mul) = true from rfl,
         Bool.true_and,beq_iff_eq,Factor.icalc,Math.integer]
   · simp only [answer,dropped,show (Factor.mod != Factor.mul) = true from rfl,
         Bool.true_and,beq_iff_eq,Factor.icalc,Math.integer]
end Width
end Language
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Width
open WordVM

/-! Explicit conversion is not checked arithmetic. Integer narrowing
    truncates, signed narrowing re-extends, bytesN keeps the high bytes.
    Conversions between a word and the corresponding bytes type shift
    between low-aligned and high-aligned forms. -/

def upper (n : Size) : Word := ~~~(lowMask (256-bits n))

def tidy : ScalarType → Word → Word
   | .uint n, v => clipped n v
   | .sint n, v => castInt n v
   | .addr, v => clipped 19 v
   | .bit, v => v
   | .bytes n, v => v &&& upper n

def tidyTerm : ScalarType → Term → Term
   | .uint n, e => mask n e
   | .sint n, e => sign n e
   | .addr, e => mask 19 e
   | .bit, e => e
   | .bytes n, e => .single (.bit (upper n)) e

theorem tidyLower (t : ScalarType) (e : Term) (a : Input) :
    (tidyTerm t e).eval a = (e.eval a).map (tidy t) := by
   cases t with
   | uint n => exact masking n e a
   | sint n => exact signLower n e a
   | addr => exact masking 19 e a
   | bit => rw [tidyTerm];cases e.eval a <;> rfl
   | bytes n => rw [tidyTerm,Term.eval];cases e.eval a <;> rfl

theorem lowZero (n : Size) (x : Word) :
     canonical (.bytes n) x ↔ x &&& lowMask (256-bits n) = (0:Word) := by
    rw [canonical,←maskedNat (Nat.sub_le 256 (bits n)) x,Evm.and,BitVec.and_comm]
    exact BitVec.toNat_inj (x:=x &&& lowMask (256-bits n)) (y:=(0:Word))

theorem upward (x mask : Word) : (x &&& ~~~mask) &&& mask = (0 : Word) := by
    rw [BitVec.and_assoc,BitVec.and_comm (~~~mask),BitVec.and_not_self]
    exact BitVec.and_zero

theorem noDirt (n : Size) (x : Word) (h : x.toNat < modulus n) : clipped n x = x := by
    rw [←clipEval,masked (bitsFit n).1 _ h]

theorem fixed {t : ScalarType} {v : Word} (h : canonical t v) : tidy t v = v := by
   cases t with
   | uint => exact noDirt _ _ h
   | addr => exact noDirt 19 _ h
   | bit => rfl
   | sint n => exact (signedCanonical n v).mpr h
   | bytes n =>
      have clean := (lowZero n v).mp h
      have e := BitVec.and_or_distrib_left (x:=v) (y:=lowMask (256-bits n)) (z:=upper n)
      rw [upper,BitVec.or_not_self,BitVec.and_allOnes,clean,
         show (0:Word) = 0#256 from rfl,BitVec.zero_or] at e
      exact e.symm

theorem canonicalResult (t : ScalarType) (v : Word) (numeric : t ≠ .bit) :
   canonical t (tidy t v) := by
   cases t with
   | bit => contradiction
   | uint n =>
     change (clipped n v).toNat < modulus n
     rw [fillL];exact Nat.mod_lt _ (positive n)
   | addr =>
     change (clipped 19 v).toNat < modulus 19
     rw [fillL];exact Nat.mod_lt _ (positive 19)
   | sint n => exact (signedRange n _).mpr (castRange n v)
   | bytes n => exact (lowZero n _).mpr (upward _ _)

inductive Shift where
    | left | logical | arith
    deriving Repr,BEq,DecidableEq

def Shift.run (u v : Word) : Shift → Word
   | .left => if v.toNat < 256 then u <<< v.toNat else 0
   | .logical => if v.toNat < 256 then u >>> v.toNat else 0
   | .arith => if v.toNat < 256 then u.sshiftRight v.toNat
               else if u.msb then BitVec.allOnes 256 else 0

/-- Huge EVM shift amounts must not become gigantic Nat allocations
    during direct execution of the reference evaluator. -/
theorem capped (u v : Word) (op : Shift) : op.run u v = match op with
   | .left => u <<< v.toNat
   | .logical => u >>> v.toNat
   | .arith => u.sshiftRight v.toNat := by
    cases op <;> rw [Shift.run] <;> split
    all_goals try rfl
    · exact (BitVec.shiftLeft_eq_zero (by omega)).symm
    · exact (BitVec.ushiftRight_eq_zero (by omega)).symm
    change (if u.msb then BitVec.allOnes 256 else 0) = u.sshiftRight v.toNat
    split
    next set =>
      rw [BitVec.sshiftRight_eq_of_msb_true set,BitVec.ushiftRight_eq_zero (by omega)]
      rfl
    next zero =>
      have clear : u.msb = false := Bool.not_eq_true _ ▸ zero
      rw [BitVec.sshiftRight_eq_of_msb_false clear,BitVec.ushiftRight_eq_zero (by omega)]
      rfl

def Shift.code (x y : Term) : Shift → Term
   | .left => .pair true .shl x y
   | .logical => .pair true .shr x y
   | .arith => aright x y

theorem asShift (op : Shift) (a : Input) (x y : Term) :
   (op.code x y).eval a = lift2 (fun u v => .ok (op.run u v)) (x.eval a) (y.eval a) := by
   cases op
   case arith => simp only [capped];exact shiftRight a x y
   all_goals rw [Shift.code,Term.eval]
   all_goals
     cases x.eval a with
     | error => rfl
     | ok u =>
       cases y.eval a with
       | error => rfl
       | ok v =>
          simp only [lift2,bind,Except.bind,UIntOp.apply,UIntOp.issue,UIntOp.result,
              WordVM.decode,capped,ite_true]
          split
          · rfl
          first | (rw [BitVec.shiftLeft_eq_zero (by omega)]; rfl) |
                  (rw [BitVec.ushiftRight_eq_zero (by omega)]; rfl)

theorem shiftLaw (t : ScalarType) (op : Shift) (a : Input) (x y : Term) :
   (tidyTerm t (op.code x y)).eval a =
     lift2 (fun u v => .ok (tidy t (op.run u v))) (x.eval a) (y.eval a) := by
    rw [tidyLower,asShift]
    cases x.eval a <;> cases y.eval a <;> rfl
def padding (n : Size) : Word := Series.w (256-bits n)

theorem padValue (n : Size) : (padding n).toNat = 256-bits n :=
   natWord _ (by omega)

def leftBytes (n : Size) (v : Word) := v <<< (padding n).toNat
def unpad (n : Size) (v : Word) := v >>> (padding n).toNat

theorem factorization (n : Size) : modulus n * 2^(256-bits n) = 2^256 := by
   rw [modulus,←Nat.pow_add,Nat.add_sub_of_le (bitsFit _).1]

theorem roundTrip (n : Size) (v : Word) :
    unpad n (leftBytes n v) = clipped n v := by
   apply BitVec.eq_of_toNat_eq
   rw [unpad,leftBytes,padValue,BitVec.toNat_ushiftRight,
       BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,fillL,
       ←factorization n, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem bytesTrip (n : Size) (v : Word) (valid : canonical (.bytes n) v) :
    leftBytes n (unpad n v) = v := by
   apply BitVec.eq_of_toNat_eq
   rw [unpad,leftBytes,padValue,BitVec.toNat_shiftLeft,
       BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
       Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero valid),Nat.mod_eq_of_lt v.isLt]
theorem saturates :
    Shift.left.run 1 full = 0 ∧ Shift.logical.run full full = 0 ∧
    Shift.arith.run full full = full ∧ Shift.arith.run 1 full = 0 := by
   decide +kernel
end Width
end Language
end LedgerVM

end
