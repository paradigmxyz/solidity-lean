import VerifiedCompiler.Arithmetic.Words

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

def polar (negative : Bool) (m : Nat) : Int := if negative then -(m : Int) else (m : Int)

def magnitude (x : Term) := Term.choose (neg x) (.pair true .sub (.lit 0) x) x

theorem polarLaw (k : Int) : polar (decide (k < 0)) k.natAbs = k := by
    simp only [polar,decide_eq_true_eq];split <;> omega

theorem natBounds (u : Word) : u.toInt.natAbs ≤ 2^255 := by
   have h := allInt u
   have : (half 31:Int)=2^255 := by decide
   unfold fitsInt at h
   omega

theorem signNat (k : Nat) : BitVec.ofInt 256 (k : Int) = Series.w k := by
   apply BitVec.eq_of_toInt_eq
   rw [fromNat,BitVec.toInt_ofInt]

theorem byMagnitude {a : Input} {x : Term} {u : Word} (h : x.eval a = .ok u) :
    (magnitude x).eval a = .ok (Series.w u.toInt.natAbs) := by
   rw [magnitude,trial (isNegative h),computed (Term.eval.eq_1 _ _) h,h]
   have eq := congrArg (BitVec.ofInt 256) (polarLaw u.toInt)
   rw [BitVec.ofInt_toInt] at eq
   split
   next small =>
     rw [polar,ite_eq_left (decide_eq_true small),BitVec.ofInt_neg,signNat] at eq
     change Except.ok (0 - u) = (Except.ok _ : Scalar)
     rw [show (0:Word)-u = -u from BitVec.zero_sub u]
     conv => lhs;rw [←eq,BitVec.neg_neg]
   next large =>
     rw [polar,ite_eq_right (by simpa only [decide_eq_true_eq] using large),signNat] at eq
     exact congrArg Except.ok eq.symm

def applySign (negative : Bool) (v : Word) := if negative then -v else v

theorem asInt (negate : Bool) (m : Nat) :
    applySign negate (Series.w m) = BitVec.ofInt 256 (polar negate m) := by
  cases negate <;> simp only [applySign,polar,ite_true,Bool.false_eq_true,ite_false,
      BitVec.ofInt_neg,signNat]

def finishMagnitude (n : Size) (wrap negative : Bool) (m : Word) : Scalar :=
  if wrap || (if negative then m.toNat ≤ half n else m.toNat < half n) then
    .ok (castInt n (applySign negative m))
  else .error 17

def atSign (n : Size) (wrap negative : Bool) : Scalar → Scalar
  | .error k => .error k
  | .ok v => finishMagnitude n wrap negative v

theorem fromMagnitude (n : Size) (wrap negative : Bool) (m : Nat) :
  atSign n wrap negative (widenThen wrap m) = finishInt n wrap (polar negative m) := by
   cases wrap
   case true =>
     simp only [widenThen,Bool.true_or,ite_true,atSign,finishMagnitude,asInt,castLaw,finishInt]
   have h := twice n;have f := fits n
   by_cases small : m < limit
   · simp only [widenThen,Bool.false_or,decide_eq_true_eq,small,ite_true,atSign,finishMagnitude,
         asInt,castLaw,finishInt,natWord m small]
     have hp := halfPositive n
     cases negative <;> simp only [polar,fitsInt,Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq] <;>
       split <;> split <;> first | rfl | omega
   unfold limit at small
   have bad : ¬ fitsInt n (polar negative m) := by
      unfold fitsInt polar
      split <;> omega
   simp only [widenThen,finishInt,limit,small,bad,decide_false,Bool.false_or,
      ite_false,Bool.false_eq_true,atSign]

def impose (negative : Bool) (x : Term) :=
   if negative then Term.pair true .sub (.lit 0) x else x

theorem imposed (negative : Bool) (x : Term) (a : Input) :
    (impose negative x).eval a = (x.eval a).map (applySign negative) := by
  unfold impose
  split
  next h =>
     rw [Term.eval,Term.eval,h]
     cases e : x.eval a with
     | error => rfl
     | ok u => exact congrArg Except.ok (BitVec.zero_sub u)
  next h =>
     rw [show negative = false by cases negative <;> simp_all]
     cases x.eval a <;> rfl

def signPart (n : Size) (wrap negative : Bool) (x : Term) : Term :=
   let answer := sign n (impose negative x)
   if wrap then answer else
      .choose (.pair true (if negative then .le else .lt) x (.lit (Series.w (half n))))
         answer overflow

theorem polarLower (n : Size) (wrap negative : Bool) (x : Term) (a : Input) :
    (signPart n wrap negative x).eval a = atSign n wrap negative (x.eval a) := by
   unfold signPart
   cases wrap
   case true =>
      simp only [ite_true,signLower,imposed]
      cases x.eval a <;> rfl
   simp only [Bool.false_eq_true,ite_false]
   cases h : x.eval a with
   | error k =>
     exact failsChoice (badLeft h _ _) _ _
   | ok v =>
     have small : (Term.pair true (if negative then .le else .lt) x
         (.lit (Series.w (half n)))).eval a =
          .ok (flagWord (if negative then v.toNat ≤ half n else v.toNat < half n)) := by
        rw [computed h (Term.eval.eq_1 _ _)]
        conv => rhs; rw [←halfToNat n]
        cases negative <;> rfl
     rw [trial small,signLower,imposed,h,failure17,atSign,finishMagnitude]
     cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true,Bool.false_or,decide_eq_true_eq]
     all_goals rfl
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

/-! Multiplication and division lower using a sign and a magnitude.
    Quotient truncates toward zero. The remainder retains the dividend's
    sign, not the quotient's. min divided by negative one is checked by signed narrowing. -/
open WordVM

inductive Factor where
  | mul | div | mod
  deriving Repr, BEq, DecidableEq

open Factor

def Factor.op : Factor → UIntOp
  | .mul => .mul
  | .div => .div
  | .mod => .mod

def Factor.ncalc (x y : Nat) : Factor → Nat
   | .mul => x*y
   | .div => x/y
   | .mod => x%y

def Factor.icalc (x y : Int) : Factor → Int
   | .mul => x*y
   | .div => x.tdiv y
   | .mod => x.tmod y

def Factor.direction (sx sy : Bool) : Factor → Bool
   | .mod => sx
   | .mul | .div => sx != sy

theorem formula (op : Factor) (sx sy : Bool) (m n : Nat) :
   polar (op.direction sx sy) (op.ncalc m n) =
     op.icalc (polar sx m) (polar sy n) := by
   cases op <;> cases sx <;> cases sy <;>
     simp [direction,ncalc,icalc,polar,Int.neg_tdiv,Int.tdiv_neg,Int.neg_tmod,Int.tmod_neg,
           Int.neg_mul,Int.mul_neg,Int.neg_neg]
   all_goals rw [←Int.ofNat_tmod,←Int.natCast_emod]

theorem exactSigns (op : Factor) (x y : Int) :
   polar (op.direction (decide (x<0)) (decide (y<0))) (op.ncalc x.natAbs y.natAbs) =
     op.icalc x y := by
   rw [formula,polarLaw,polarLaw]
def dropped (op : Factor) (k : Int) := op != .mul && k == 0

def answer (op : Factor) (n : Size) (wrap : Bool) (x y : Int) : Scalar :=
    if dropped op y then .error 18 else finishInt n wrap (op.icalc x y)

theorem asMag (k : Word) : (Series.w k.toInt.natAbs).toNat = k.toInt.natAbs :=
  natWord _ (by have := natBounds k;omega)

theorem magZero (k : Word) : Series.w k.toInt.natAbs = 0 ↔ k.toInt = 0 := by
   rw [←BitVec.toNat_inj,asMag,show BitVec.toNat (0:Word) = 0 from rfl]
   omega

theorem soSmall (u : Word) : u.toInt.natAbs < limit := by
    have := natBounds u
    unfold limit;omega

theorem scaling (op : Factor) (w : Bool) (u v : Word) :
   UIntOp.apply w op.op (Series.w u.toInt.natAbs) (Series.w v.toInt.natAbs) =
     if dropped op v.toInt then .error 18 else
       widenThen w (op.ncalc u.toInt.natAbs v.toInt.natAbs) := by
   cases op
   case mul =>
      simp only [Factor.op,asWordMul,asMag,dropped,Factor.ncalc]
      rfl
   case div =>
      have tiny := Nat.lt_of_le_of_lt (Nat.div_le_self _ v.toInt.natAbs) (soSmall u)
      by_cases zero : v.toInt = 0
      · rw [(magZero v).mpr zero,zero];rfl
      simp only [Factor.op,Factor.ncalc,dropped,UIntOp.apply,UIntOp.issue,WordVM.decode,UIntOp.result,
         magZero,zero,asMag,widenThen,tiny,beq_iff_eq,ite_false,decide_true,Bool.or_true,ite_true,
         Bool.and_eq_true, and_false]
   case mod =>
      by_cases zero : v.toInt = 0
      · rw [(magZero v).mpr zero,zero];rfl
      have tiny := Nat.lt_of_le_of_lt (Nat.mod_le _ v.toInt.natAbs) (soSmall u)
      simp only [Factor.op,Factor.ncalc,dropped,UIntOp.apply,UIntOp.issue,WordVM.decode,UIntOp.result,
         magZero,zero,asMag,widenThen,tiny,beq_iff_eq,ite_false,decide_true,Bool.or_true,ite_true,
         Bool.and_eq_true, and_false]
def orient (y : Term) (branches : Bool → Term) :=
   Term.choose (neg y) (branches true) (branches false)

theorem oriented {a : Input} {x : Term} {u : Word} (h : x.eval a = .ok u)
    (branches : Bool → Term) :
    (orient x branches).eval a = (branches (decide (u.toInt < 0))).eval a := by
    rw [orient,trial (isNegative h)]
    by_cases p : u.toInt < 0 <;> simp [p]

def factor (op : Factor) (n : Size) (wrap : Bool) (x y : Term) : Term :=
   let k := Term.pair wrap op.op (magnitude x) (magnitude y)
   orient x (fun u => orient y (fun v => signPart n wrap (op.direction u v) k))

theorem factorLaw (a : Input) (op : Factor) (n : Size) (wrap : Bool) (x y : Term) :
   (factor op n wrap x y).eval a =
       lift2 (fun u v => answer op n wrap u.toInt v.toInt) (x.eval a) (y.eval a) := by
    unfold factor
    cases hx : x.eval a with
    | error k => exact failsChoice (signFails hx) _ _
    | ok u =>
       rw [oriented hx]
       cases hy : y.eval a with
       | error k => exact failsChoice (signFails hy) _ _
       | ok v =>
          rw [oriented hy,polarLower,computed (byMagnitude hx) (byMagnitude hy),scaling]
          change _ = answer op n wrap u.toInt v.toInt
          rw [answer]
          split
          · rfl
          rw [fromMagnitude,exactSigns]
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

def bias (x : Term) := Term.pair true .add x (.lit (Series.w (half 31)))
def key (x : Word) := x+Series.w (half 31)

theorem orderKey (x : Word) : ((key x).toNat : Int) = x.toInt + 2^255 := by
  have := x.isLt
  have h : half 31 = 2^255 := rfl
  rw [key,BitVec.toNat_add,halfToNat,h,BitVec.toInt_eq_toNat_cond]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem flip (x y : Word) : (key x).toNat < (key y).toNat ↔ x.toInt < y.toInt := by
    have := orderKey x
    have := orderKey y
    omega

def signedLess (equal : Bool) (x y : Term) :=
    Term.pair true (if equal then .le else .lt) (bias x) (bias y)

theorem biased (a : Input) (x : Term) : (bias x).eval a = (x.eval a).map key := by
   rw [bias,Term.eval,Term.eval]
   cases x.eval a <;> rfl

theorem compare (a : Input) (x y : Term) (equal : Bool) :
    (signedLess equal x y).eval a = lift2 (fun u v =>
      .ok (flagWord (if equal then u.toInt ≤ v.toInt else u.toInt < v.toInt))) (x.eval a) (y.eval a) := by
    rw [signedLess]
    have led := biased a x
    have rhs := biased a y
    cases hx : x.eval a with
    | error k =>
        have b : (bias x).eval a = .error k := by rw [led,hx];rfl
        exact badLeft b _ _
    | ok u =>
      have c : (bias x).eval a = .ok (key u) := by rw [led,hx];rfl
      cases hy : y.eval a with
      | error k =>
        have b : (bias y).eval a = .error k := by rw [rhs,hy];rfl
        exact badRight c b _ _
      | ok v =>
        have d : (bias y).eval a = .ok (key v) := by rw [rhs,hy];rfl
        rw [computed c d]
        cases equal
        · exact congrArg Except.ok (flagCongr (flip u v))
        have h := flip v u
        exact congrArg Except.ok (flagCongr (show (key u).toNat ≤ (key v).toNat ↔ u.toInt ≤ v.toInt by omega))
theorem negBit (x : Word) : x.msb = true ↔ x.toInt < 0 := by
    have := x.isLt
    rw [BitVec.toInt_eq_msb_cond]
    cases x.msb <;> simp; omega

def notWord (x : Term) := Term.single .inv x

theorem inverted {a : Input} {x : Term} {u : Word} (ok : x.eval a = .ok u) :
    (notWord x).eval a = .ok (~~~u) := by
   rw [notWord,Term.eval,ok];rfl

theorem invertedError {a : Input} {x : Term} {k : Word} (ok : x.eval a = .error k) :
    (notWord x).eval a = .error k := by
   rw [notWord,Term.eval,ok];rfl

theorem shrStep {a : Input} {x y : Term} {u v : Word}
    (hx : x.eval a = .ok u) (hy : y.eval a = .ok v) :
    (Term.pair true .shr x y).eval a = .ok (u >>> v.toNat) := by
   rw [computed hx hy]
   change Except.ok (if v.toNat < 256 then u >>> v.toNat else 0) = (_ : Scalar)
   split
   · rfl
   rw [BitVec.ushiftRight_eq_zero (by omega)];rfl

def aright (x y : Term) :=
   Term.choose (neg x) (notWord (.pair true .shr (notWord x) y)) (.pair true .shr x y)

theorem shiftRight (a : Input) (x y : Term) :
    (aright x y).eval a = lift2 (fun u v => .ok (u.sshiftRight v.toNat)) (x.eval a) (y.eval a) := by
    rw [aright]
    cases hx : x.eval a with
    | error k => exact failsChoice (signFails hx) _ _
    | ok u =>
      rw [trial (isNegative hx)]
      cases hy : y.eval a with
      | error k =>
         rw [invertedError (badRight (inverted hx) hy _ _),badRight hx hy,ite_self];rfl
      | ok v =>
         rw [inverted (shrStep (inverted hx) hy),shrStep hx hy]
         change _ = Except.ok (u.sshiftRight v.toNat)
         split
         next neg => rw [BitVec.sshiftRight_eq_of_msb_true ((negBit _).mpr neg)]
         next nneg =>
           rw [BitVec.sshiftRight_eq_of_msb_false (Bool.not_eq_true _ ▸ mt (negBit u).mp nneg)]
end Width
end Language
end LedgerVM

end
