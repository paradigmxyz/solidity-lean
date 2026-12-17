import VerifiedCompiler.Scalar.Comparison

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language

/-! An executable arithmetic reference over mathematical naturals and
    signed integers. A panic is part of the result. Neither the compiler
    nor the validator may turn it into the low bits of the answer. -/
namespace Width
open WordVM

abbrev Size := Fin 32
def modulus (n : Size) : Nat := 2^bits n

theorem stamp : bits 31 = 256 := by decide
theorem positive (n : Size) : 0 < modulus n := Nat.two_pow_pos _
theorem fits (n : Size) : modulus n ≤ 2^256 :=
  Nat.pow_le_pow_right (by decide) (bitsFit n).1

theorem divides (n : Size) : modulus n ∣ 2^256 :=
  Nat.pow_dvd_pow _ (bitsFit n).1

def clipped (n : Size) (x : Word) := Series.w (x.toNat % modulus n)

theorem clipEval (n : Size) (x : Word) :
    Evm.and (lowMask (bits n)) x = clipped n x := by
   apply BitVec.eq_of_toNat_eq
   rw [maskedNat (bitsFit n).1,clipped,natWord _ (Nat.lt_of_lt_of_le
     (Nat.mod_lt _ (positive n)) (fits n))]
   rfl

theorem clipSeries (n : Size) (x : Nat) :
    clipped n (Series.w x) = Series.w (x % modulus n) := by
   rw [clipped,Series.w,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (divides n)]

def finish (n : Size) (wrap : Bool) (x : Nat) : Scalar :=
   if wrap || x < modulus n then .ok (Series.w (x % modulus n))
   else .error 17

def down (n : Size) (wrap : Bool) : Scalar → Scalar
   | .error k => .error k
   | .ok x => if wrap then .ok (clipped n x)
              else if x.toNat < modulus n then .ok x else .error 17

def widenThen (wrap : Bool) (v : Nat) : Scalar :=
    if wrap || v < limit then .ok (Series.w v) else .error 17

theorem agreesWithNat (n : Size) (wrap : Bool) (v : Nat) :
    down n wrap (widenThen wrap v) = finish n wrap v := by
    cases wrap
    · by_cases q : v < limit
      · simp only [widenThen,finish,down,Bool.false_or,q,decide_true,ite_true,
          Bool.false_eq_true,ite_false,natWord v q,decide_eq_true_eq]
        split
        next ok => rw [Nat.mod_eq_of_lt ok]
        rfl
      have small : ¬v < modulus n := fun lt => q (Nat.lt_of_lt_of_le lt (fits _))
      simp [widenThen,down,finish,q,small]
    simp [down,widenThen,finish,clipSeries]

theorem wordSum (x y : Word) : Series.w (x.toNat+y.toNat) = x+y := by
  unfold Series.w
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.ofNat_toNat,
     BitVec.setWidth_eq,BitVec.setWidth_eq]

theorem wordProduct (x y : Word) : Series.w (x.toNat*y.toNat) = x*y := by
  unfold Series.w
  rw [BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.ofNat_toNat,
     BitVec.setWidth_eq,BitVec.setWidth_eq]

theorem asWordAdd (wrap : Bool) (x y : Word) :
   UIntOp.apply wrap .add x y = widenThen wrap (x.toNat+y.toNat) := by
  cases wrap
  · by_cases h : limit ≤ x.toNat+y.toNat
    · simp [UIntOp.apply,WordVM.decode,UIntOp.issue,carryAdd,h,widenThen,Nat.not_lt.mpr h]
    simp [UIntOp.apply,WordVM.decode,UIntOp.issue,carryAdd,h,widenThen,Nat.lt_of_not_ge h,
      UIntOp.result,wordSum]
  simp [UIntOp.apply,WordVM.decode,UIntOp.issue,widenThen,UIntOp.result,wordSum]

theorem sumLaw (n : Size) (wrap : Bool) (x y : Word) :
   down n wrap (UIntOp.apply wrap .add x y) = finish n wrap (x.toNat+y.toNat) :=
   (congrArg (down n wrap) (asWordAdd wrap x y)).trans (agreesWithNat _ _ _)

theorem asWordMul (wrap : Bool) (x y : Word) :
   UIntOp.apply wrap .mul x y = widenThen wrap (x.toNat*y.toNat) := by
  cases wrap
  · by_cases h : limit ≤ x.toNat*y.toNat
    · simp [UIntOp.apply,WordVM.decode,UIntOp.issue,carryMul,h,widenThen,Nat.not_lt.mpr h]
    simp [UIntOp.apply,WordVM.decode,UIntOp.issue,carryMul,h,widenThen,Nat.lt_of_not_ge h,
      UIntOp.result,wordProduct]
  simp [UIntOp.apply,WordVM.decode,UIntOp.issue,widenThen,UIntOp.result,wordProduct]

theorem productLaw (n : Size) (wrap : Bool) (x y : Word) :
   down n wrap (UIntOp.apply wrap .mul x y) = finish n wrap (x.toNat*y.toNat) :=
   (congrArg (down n wrap) (asWordMul wrap x y)).trans (agreesWithNat _ _ _)

def diff (n : Size) (wrap : Bool) (x y : Nat) : Scalar :=
   if wrap then .ok (Series.w ((modulus n - y + x) % modulus n))
   else if x < y then .error 17 else .ok (Series.w (x-y))

theorem cropSub (n : Size) (x y : Word)
    (small : y.toNat < modulus n) :
  clipped n (x-y) = Series.w ((modulus n - y.toNat + x.toNat) % modulus n) := by
  rw [clipped,BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (divides n)]
  have wide := fits n
  have eq : 2^256 - y.toNat + x.toNat =
        (modulus n - y.toNat + x.toNat) + (2^256 - modulus n) := by omega
  rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd
        (Nat.dvd_sub (divides n) (Nat.dvd_refl _)),Nat.add_zero,Nat.mod_mod]

theorem difference (x y : Word) (h : y.toNat ≤ x.toNat) :
    (x-y).toNat = x.toNat-y.toNat := by
   have w := x.isLt
   rw [BitVec.toNat_sub]
   rw [show 2^256-y.toNat+x.toNat=2^256+(x.toNat-y.toNat) by omega]
   rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem subLaw (n : Size) (wrap : Bool) {x y : Word}
    (a : x.toNat < modulus n) (b : y.toNat < modulus n) :
    down n wrap (UIntOp.apply wrap .sub x y) = diff n wrap x.toNat y.toNat := by
   cases wrap
   · by_cases h : x.toNat < y.toNat
     · simp [UIntOp.apply,WordVM.decode,UIntOp.issue,h,down,diff]
     have valid : y.toNat ≤ x.toNat := Nat.le_of_not_gt h
     have fit : (x-y).toNat < modulus n := (difference x y valid).symm ▸ (by omega : x.toNat-y.toNat < modulus n)
     simp only [UIntOp.apply,WordVM.decode,UIntOp.issue,h,UIntOp.result,down,fit,diff,
       Bool.false_eq_true,ite_false,ite_true]
     rw [←difference x y valid,Series.w,BitVec.ofNat_toNat,BitVec.setWidth_eq]
   simp [UIntOp.apply,WordVM.decode,UIntOp.issue,UIntOp.result,diff,down,cropSub n _ _ b]

/-- Target term forms. A range test intentionally evaluates its
    argument first, so a division panic cannot be overwritten by 0x11. -/
def overflow : Term := .pair false .sub (.lit 0) (.lit 1)
def mask (n : Size) (x : Term) : Term :=
   .pair true .band (.lit (lowMask (bits n))) x
def narrow (n : Size) (wrap : Bool) (x : Term) : Term :=
  if wrap then mask n x
  else .choose (.pair true .lt (.lit (lowMask (bits n))) x) overflow x

theorem failure17 (a : Input) : overflow.eval a = .error 17 := by
   rw [overflow,Term.eval,Term.eval,Term.eval]
   rfl

theorem masking (n : Size) (x : Term) (a : Input) :
   (mask n x).eval a = (x.eval a).map (clipped n) := by
  rw [mask,Term.eval,Term.eval]
  cases x.eval a with
  | error => rfl
  | ok v => exact congrArg Except.ok (clipEval n v)

theorem narrowed (n : Size) (wrap : Bool) (x : Term) (a : Input) :
    (narrow n wrap x).eval a = down n wrap (x.eval a) := by
   rw [narrow];split
   next h => rw [h,masking];cases x.eval a <;> rfl
   next h =>
     have f : wrap = false := by cases wrap <;> simp_all
     rw [f,Term.eval,Term.eval,Term.eval,failure17]
     cases x.eval a with
     | error => rfl
     | ok v =>
       change (if flagWord ((lowMask (bits n)).toNat < v.toNat) = 0 then Except.ok v else Except.error 17 : Scalar) = _
       rw [←ltTest]
       simp only [above (bitsFit n).1,down,modulus,Bool.false_eq_true,ite_false]
       congr 1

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

def castInt (n : Size) (x : Word) : Word :=
  Evm.signextend (Series.w n.val) x

theorem fromInt (n : Size) (x : Word) :
   (castInt n x).toInt = x.toInt.bmod (modulus n) := by
   rw [castInt,sextWidth,BitVec.toInt_signExtend_of_le (bitsFit n).1,
       BitVec.toInt_setWidth,BitVec.toInt_eq_toNat_bmod (x:=x),Int.bmod_bmod_of_dvd (divides n)]
   rfl

theorem twice (n : Size) : modulus n = half n * 2 := by
  have h := (bitsFit n).2
  unfold modulus half
  conv => lhs; rw [← Nat.sub_add_cancel h,Nat.pow_succ]

theorem halfPositive (n : Size) : 0 < half n := Nat.two_pow_pos _
theorem halfToNat (n : Size) : (Series.w (half n)).toNat = half n := by
    have := twice n; have := fits n
    exact natWord _ (by omega)

theorem reduceInt (n : Size) (x : Word) :
    (castInt n x).toInt = (↑(x.toNat % modulus n) : Int).bmod (modulus n) := by
   rw [fromInt,BitVec.toInt_eq_toNat_bmod,Int.bmod_bmod_of_dvd (divides n),
     Int.natCast_emod,Int.emod_bmod]

def extend (n : Size) (x : Word) :=
   let y := clipped n x
   if y.toNat < half n then y else y - Series.w (modulus n)

theorem fillL (n : Size) (x : Word) :
    (clipped n x).toNat = x.toNat % modulus n :=
   natWord _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (positive _)) (fits _))

theorem fromNat (k : Nat) : (Series.w k).toInt = (k : Int).bmod (2^256) := by
   rw [BitVec.toInt_eq_toNat_bmod,Series.w,BitVec.toNat_ofNat,
     Int.natCast_emod,Int.emod_bmod]
theorem castExact (n : Size) (x : Word) : extend n x = castInt n x := by
   have h := fits n
   have eq := twice n
   have small := Nat.mod_lt x.toNat (positive n)
   apply BitVec.eq_of_toInt_eq
   simp only [extend,fillL]
   rw [reduceInt,Int.bmod_def,Int.emod_eq_of_lt (by omega) (by omega)]
   split
   next lt =>
     rw [ite_eq_left (by omega)]
     rw [clipped,fromNat,Int.bmod_eq_of_le (by omega) (by omega)]
   rw [ite_eq_right (by omega)]
   rw [BitVec.toInt_sub,clipped,fromNat,fromNat,Int.bmod_sub_bmod,Int.sub_bmod_bmod,
       Int.bmod_eq_of_le (by omega) (by omega)]
theorem badLeft {a : Input} {x y : Term} {k : Word} (h : x.eval a = .error k)
    (op : UIntOp) (wrap : Bool) :
    (Term.pair wrap op x y).eval a = .error k := by
   rw [Term.eval,h];rfl

theorem badRight {a : Input} {x y : Term} {v k : Word} (h : x.eval a = .ok v)
    (r : y.eval a = .error k) (op : UIntOp) (wrap : Bool) :
    (Term.pair wrap op x y).eval a = .error k := by
   rw [Term.eval,h,r];rfl

theorem computed {a : Input} {x y : Term} {u v : Word}
    (h : x.eval a = .ok u) (r : y.eval a = .ok v) (op : UIntOp) (wrap : Bool) :
    (Term.pair wrap op x y).eval a = UIntOp.apply wrap op u v := by
   rw [Term.eval,h,r];rfl

theorem trial {a : Input} {b : Term} {p : Prop} [Decidable p]
    (h : b.eval a = .ok (flagWord p)) (x y : Term) :
    (Term.choose b x y).eval a = (if p then x.eval a else y.eval a) := by
   rw [Term.eval,h]
   by_cases ok : p
   · rw [ite_eq_left ok,flagWord,ite_eq_left ok]
     change (if (1:Word) = 0 then y.eval a else x.eval a) = _
     rw [ite_eq_right (by decide)]
   rw [ite_eq_right ok,flagWord,ite_eq_right ok];rfl

def sign (n : Size) (x : Term) : Term :=
    let y := mask n x
    .choose (.pair true .lt y (.lit (Series.w (half n)))) y
        (.pair true .sub y (.lit (Series.w (modulus n))))

theorem signLower (n : Size) (x : Term) (a : Input) :
    (sign n x).eval a = (x.eval a).map (castInt n) := by
    unfold sign
    have h := masking n x a
    cases q : x.eval a with
    | error k =>
       rw [q] at h
       change (mask n x).eval a = .error k at h
       rw [Term.eval,badLeft h];rfl
    | ok v =>
       rw [q] at h
       change (mask n x).eval a = .ok (clipped n v) at h
       have flag : (Term.pair true .lt (mask n x) (.lit (Series.w (half n)))).eval a =
             .ok (flagWord ((clipped n v).toNat < half n)) := by
          rw [computed h (Term.eval.eq_1 _ _)]
          change Except.ok (flagWord ((clipped n v).toNat < (Series.w (half n)).toNat)) = (_ : Scalar)
          rw [halfToNat]
       rw [trial flag,h,computed h (Term.eval.eq_1 _ _)]
       change _ = Except.ok (castInt n v)
       rw [←castExact,extend]
       split <;> rfl
def fitsInt (n : Size) (k : Int) :=
     - (half n : Int) ≤ k ∧ k < (half n : Int)

instance (n : Size) (k : Int) : Decidable (fitsInt n k) := by
  unfold fitsInt
  infer_instance

theorem castRange (n : Size) (x : Word) : fitsInt n (castInt n x).toInt := by
   have := twice n
   have := Int.le_bmod (x:=x.toInt) (positive n)
   have := Int.bmod_le (x:=x.toInt) (positive n)
   rw [fromInt]
   unfold fitsInt
   omega

theorem castLaw (n : Size) (x : Int) :
    castInt n (BitVec.ofInt 256 x) = BitVec.ofInt 256 (x.bmod (modulus n)) := by
   apply BitVec.eq_of_toInt_eq
   have h := twice n
   have u := fits n
   have hi := Int.bmod_le (x:=x) (positive n)
   have lo := Int.le_bmod (x:=x) (positive n)
   rw [fromInt,BitVec.toInt_ofInt,Int.bmod_bmod_of_dvd (divides n),
       BitVec.toInt_ofInt,Int.bmod_eq_of_le (m:=2^256) (by omega) (by omega)]

def finishInt (n : Size) (wrap : Bool) (k : Int) : Scalar :=
    if wrap || fitsInt n k then .ok (BitVec.ofInt 256 (k.bmod (modulus n))) else .error 17

theorem wideEnough (n : Size) (k : Int) (h : fitsInt n k) :
    fitsInt 31 k := by
    unfold fitsInt at *
    have : half n ≤ half 31 := Nat.pow_le_pow_right (by decide)
          (show bits n - 1 ≤ 255 by have := bitsFit n;omega)
    omega

theorem admitted (n : Size) (k : Int) (h : fitsInt n k) : k.bmod (modulus n) = k := by
    have := twice n;unfold fitsInt at h
    apply Int.bmod_eq_of_le <;> omega

theorem exactWord (n : Size) (k : Int) (h : fitsInt n k) :
    (BitVec.ofInt 256 k).toInt = k :=
  (BitVec.toInt_ofInt k).trans (admitted 31 _ (wideEnough n _ h))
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

/-! Reduce two's-complement arithmetic to ordinary WordVM terms.
    The high bit is tested at *256*, including for sign-extended
    narrow arguments. Signed narrowing is a separate operation. -/

open WordVM
def neg (x : Term) : Term :=
    .pair true .ge x (.lit (Series.w (half 31)))

theorem isNegative {a : Input} {x : Term} {v : Word} (ok : x.eval a = .ok v) :
    (neg x).eval a = .ok (flagWord (v.toInt < 0)) := by
  rw [neg,computed ok (Term.eval.eq_1 _ _)]
  change Except.ok (flagWord ((Series.w (half 31)).toNat ≤ v.toNat)) = (_ : Scalar)
  rw [halfToNat]
  congr 1
  apply flagCongr
  have := v.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  change ((2:Nat)^255 ≤ v.toNat) ↔ _
  split <;> omega

def signedDown (n : Size) (wrap : Bool) : Scalar → Scalar
   | .error k => .error k
   | .ok v => if wrap then .ok (castInt n v)
              else if signed n v then .ok v else .error 17

def into (n : Size) (wrap : Bool) (x : Term) : Term :=
   if wrap then sign n x
   else .choose (.pair true .eq (sign n x) x) x overflow

theorem intoCorrect (n : Size) (wrap : Bool) (x : Term) (a : Input) :
    (into n wrap x).eval a = signedDown n wrap (x.eval a) := by
   cases wrap
   case true =>
      simp only [into,ite_true,signLower]
      cases (x.eval a) <;> rfl
   simp only [into,Bool.false_eq_true,ite_false]
   cases h : x.eval a with
   | error k =>
      have bad : (sign n x).eval a = .error k := by rw [signLower,h];rfl
      rw [Term.eval,badLeft bad];rfl
   | ok v =>
      have good : (sign n x).eval a = .ok (castInt n v) := by rw [signLower,h];rfl
      have flag : (Term.pair true .eq (sign n x) x).eval a =
          .ok (flagWord (castInt n v = v)) := by rw [computed good h];rfl
      rw [trial flag,h,failure17,signedDown,castInt]
      simp only [Bool.false_eq_true,ite_false,signedCanonical]

theorem fromResult (n : Size) (wrap : Bool) (k : Int) :
    signedDown n wrap (finishInt 31 wrap k) = finishInt n wrap k := by
   have lim : modulus 31 = 2^256 := rfl
   cases wrap
   case true =>
     simp only [finishInt,Bool.true_or,ite_true,signedDown,castLaw,lim,
       Int.bmod_bmod_of_dvd (divides n)]
   by_cases tight : fitsInt 31 k
   · simp only [finishInt,Bool.false_or,decide_eq_true_eq,tight,ite_true,signedDown,
        Bool.false_eq_true,ite_false,admitted _ _ tight,signedRange,exactWord 31 k tight]
     by_cases ok : fitsInt n k
     · rw [ite_eq_left ok,admitted _ _ ok]
       unfold fitsInt at ok
       rw [ite_eq_left ok]
     rw [ite_eq_right ok]
     unfold fitsInt at ok
     rw [ite_eq_right ok]
   have large := mt (wideEnough n k) tight
   simp [finishInt,tight,large,signedDown]

def result (minus : Bool) (u v : Int) := if minus then u-v else u+v
def positiveOp (minus : Bool) (v : Int) := if minus then v < 0 else 0 ≤ v
instance (minus : Bool) (v : Int) : Decidable (positiveOp minus v) := by
    cases minus <;> simp only [positiveOp,Bool.false_eq_true,ite_false,ite_true] <;> infer_instance
def withinRange (minus : Bool) (x y r : Int) :=
   if x < 0 then positiveOp minus y ∨ r < 0 else ¬positiveOp minus y ∨ 0 ≤ r

instance (minus : Bool) (x y r : Int) : Decidable (withinRange minus x y r) := by
    unfold withinRange
    split <;> infer_instance

theorem allInt (x : Word) : fitsInt 31 x.toInt := by
    have := BitVec.le_toInt x
    have := BitVec.toInt_le (x:=x)
    change - ((2^255:Nat) : Int) ≤ x.toInt ∧ x.toInt < ((2^255:Nat):Int)
    omega

theorem condition (minus : Bool) (x y r : Word)
    (low : r.toInt = (result minus x.toInt y.toInt).bmod (2^256)) :
    withinRange minus x.toInt y.toInt r.toInt ↔ fitsInt 31 (result minus x.toInt y.toInt) := by
    have a := allInt x
    have b := allInt y
    have c := allInt r
    have h : (half 31 : Int) = 2^255 := by decide
    constructor
    · intro ok
      have dt := ((Int.bmod_eq_iff (Nat.two_pow_pos _)).mp low.symm).2.2
      have ef := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dt (by
        unfold fitsInt at a b c
        unfold withinRange positiveOp at ok
        cases minus <;> simp only [result, Bool.false_eq_true,ite_false,ite_true] at ok ⊢ <;>
          split at ok <;> omega)
      rw [←show r.toInt = result minus x.toInt y.toInt by omega]
      exact c
    intro fit
    rw [show r.toInt = result minus x.toInt y.toInt from low.trans (admitted 31 _ fit)]
    unfold withinRange positiveOp result
    cases minus <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> split <;> omega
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

def plus (minus : Bool) (x y : Term) := Term.pair true (if minus then .sub else .add) x y
def signCase (minus : Bool) (y t f : Term) : Term :=
   if minus then .choose (neg y) t f else .choose (neg y) f t
def testSum (minus wrap : Bool) (x y : Term) : Term :=
    let r := plus minus x y
    if wrap then r else
    .choose (neg x)
       (signCase minus y r (.choose (neg r) r overflow))
       (signCase minus y (.choose (neg r) overflow r) r)

def signedSum (n : Size) (minus wrap : Bool) (x y : Term) :=
   into n wrap (testSum minus wrap x y)

theorem positiveCase {a : Input} {y : Term} {v : Word} (hy : y.eval a = .ok v)
    (minus : Bool) (t f : Term) :
    (signCase minus y t f).eval a =
       if positiveOp minus v.toInt then t.eval a else f.eval a := by
   cases minus <;> simp only [positiveOp,signCase,ite_true,Bool.false_eq_true,ite_false,
       trial (isNegative hy)]
   all_goals split <;> (split <;> first | rfl | omega)

theorem sumWord {a : Input} {x y : Term} {u v : Word} (hx : x.eval a = .ok u)
    (hy : y.eval a = .ok v) (minus : Bool) :
    (plus minus x y).eval a = .ok (if minus then u-v else u+v) := by
    rw [plus,computed hx hy];cases minus <;> rfl

theorem sumLow (u v : Word) (minus : Bool) :
    (if minus then u-v else u+v).toInt = (result minus u.toInt v.toInt).bmod (2^256) := by
   cases minus
   · exact BitVec.toInt_add _ _
   exact BitVec.toInt_sub
theorem signedChecked {a : Input} {x y : Term} {u v : Word} (hx : x.eval a = .ok u)
    (hy : y.eval a = .ok v) (minus : Bool) :
    (testSum minus false x y).eval a =
         finishInt 31 false (result minus u.toInt v.toInt) := by
    let r := if minus then u-v else u+v
    have h := sumWord hx hy minus
    have lo := sumLow u v minus
    have ret : r = BitVec.ofInt 256 ((result minus u.toInt v.toInt).bmod (modulus 31)) := by
       rw [show (result minus u.toInt v.toInt).bmod (modulus 31) = r.toInt from lo.symm,
           BitVec.ofInt_toInt]
    have test := condition minus u v r lo
    simp only [testSum,Bool.false_eq_true,ite_false,trial (isNegative hx),
       positiveCase hy,trial (isNegative h),failure17,h,finishInt,Bool.false_or,decide_eq_true_eq,
       ←ret,←test,withinRange]
    by_cases p : u.toInt < 0 <;> by_cases q : positiveOp minus v.toInt <;>
      simp only [p,q,not_true_eq_false,true_or,false_or,ite_false,ite_true,not_false_eq_true]
    all_goals try rfl
    change (if r.toInt < 0 then Except.error 17 else Except.ok r : Scalar) = _
    by_cases m : r.toInt < 0
    · rw [ite_eq_left m,ite_eq_right (by omega)]
    rw [ite_eq_right m,ite_eq_left (by omega)]

def lift2 (f : Word → Word → Scalar) (x y : Scalar) : Scalar := do f (←x) (←y)

theorem signFails {a : Input} {x : Term} {k : Word} (h : x.eval a = .error k) :
    (neg x).eval a = .error k := badLeft h _ _

theorem failsChoice {a : Input} {c : Term} {k : Word} (h : c.eval a = .error k)
    (x y : Term) : (Term.choose c x y).eval a = .error k := by
  rw [Term.eval,h]; rfl

theorem signCaseFails {a : Input} {y : Term} {k : Word} (h : y.eval a = .error k)
    (minus : Bool) (t f : Term) :
    (signCase minus y t f).eval a = .error k := by
    rw [signCase];split <;> exact failsChoice (signFails h) _ _

theorem wholeSum (a : Input) (minus wrap : Bool) (x y : Term) :
     (testSum minus wrap x y).eval a =
      lift2 (fun u v => finishInt 31 wrap (result minus u.toInt v.toInt)) (x.eval a) (y.eval a) := by
    cases hx : x.eval a with
    | error k =>
      rw [testSum]; split
      · exact badLeft hx _ _
      exact failsChoice (signFails hx) _ _
    | ok u =>
      cases hy : y.eval a with
      | error k =>
        rw [testSum];split
        · exact badRight hx hy _ _
        rw [trial (isNegative hx),signCaseFails hy,signCaseFails hy,ite_self];rfl
      | ok v =>
        cases wrap
        · exact signedChecked hx hy minus
        simp only [testSum,ite_true,sumWord hx hy]
        change _ = finishInt 31 true (result minus u.toInt v.toInt)
        simp only [finishInt,Bool.true_or,ite_true]
        rw [show (result minus u.toInt v.toInt).bmod (modulus 31) =
          (if minus then u-v else u+v).toInt from (sumLow u v minus).symm,BitVec.ofInt_toInt]

theorem sumAll (a : Input) (n : Size) (minus wrap : Bool) (x y : Term) :
    (signedSum n minus wrap x y).eval a =
       lift2 (fun u v => finishInt n wrap (result minus u.toInt v.toInt)) (x.eval a) (y.eval a) := by
   rw [signedSum,intoCorrect,wholeSum]
   cases x.eval a with
   | error => rfl
   | ok u =>
      cases y.eval a with
      | error => rfl
      | ok v => exact fromResult n wrap (result minus u.toInt v.toInt)
end Width
end Language
end LedgerVM

end
