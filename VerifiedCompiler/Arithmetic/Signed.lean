import VerifiedCompiler.Arithmetic.Unsigned

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Width
open WordVM FromSource
namespace Path

/-! Detect signed overflow from the signs of both inputs and
    the truncated result, including the 256-bit boundary. No wider
    machine register is assumed. The extra test at a narrow width
    is independent of the 256-bit wrap test. -/
open Signal

def sx (n : Size) (v : Signal) :=
   if n = 31 then v else cleaned (.sint n) v

theorem sxLaw (n : Size) (v : Signal) (a : Input) :
    (sx n v).eval a = castInt n (v.eval a) := by
   rw [sx];split
   next eq =>
     subst n
     apply Eq.symm
     apply (signedCanonical 31 _).mpr
     exact (signedRange _ _).mpr (allInt _)
   exact narrowedSignal a _ _

def low (n : Size) := -(Series.w (half n))
def high (n : Size) := Series.w (half n - 1)

theorem lowInt (n : Size) : (low n).toInt = - (half n : Int) := by
   have h : fitsInt n (-(half n : Int)) := by
     have := halfPositive n
     unfold fitsInt;omega
   have v := exactWord n _ h
   rw [BitVec.ofInt_neg,signNat] at v
   exact v

theorem highInt (n : Size) : (high n).toInt = (half n : Int)-1 := by
   have h : fitsInt n (↑(half n-1)) := by
      have := halfPositive n
      unfold fitsInt;omega
   rw [high,←signNat,exactWord n _ h]
   have := halfPositive n
   omega

def filterRange (n : Size) (v : Signal) : Instruction :=
   .trap (.binary .slt v (.literal (low n))) 17
      (.trap (.binary .sgt v (.literal (high n))) 17 (.done (sx n v)))

theorem gtInt (x y : Word) : Evm.sgt x y = flagWord (y.toInt < x.toInt) :=
   ltInt y x

theorem filterRangeLaw (a : Input) (n : Size) (v : Signal) :
    (filterRange n v).run a =
      if fitsInt n (v.eval a).toInt then .ok (castInt n (v.eval a)) else .error 17 := by
   have l : (binary .slt v (.literal (low n))).eval a =
     flagWord ((v.eval a).toInt < -(half n : Int)) := by
       change Evm.slt (v.eval a) (low n) = _
       rw [ltInt,lowInt]
   have r : (binary .sgt v (.literal (high n))).eval a =
     flagWord ((half n : Int)-1 < (v.eval a).toInt) := by
       change Evm.sgt (v.eval a) (high n) = _
       rw [gtInt,highInt]
   rw [filterRange,trapCase l,trapCase r,Instruction.run,sxLaw]
   unfold fitsInt
   repeat' split
   all_goals first | rfl | omega

def selectResult (n : Size) (wrap : Bool) (v : Signal) : Instruction :=
   if wrap || n = 31 then .done (sx n v) else filterRange n v

theorem selected (n : Size) (w : Bool) (x : Signal) (a : Input) (k : Int)
    (word : (x.eval a).toInt = k.bmod (2^256)) (bounded : w = false → fitsInt 31 k) :
    (selectResult n w x).run a = finishInt n w k := by
   have eq : x.eval a = BitVec.ofInt 256 k := by
      apply BitVec.eq_of_toInt_eq;rw [word,BitVec.toInt_ofInt]
   cases w
   · have legal := bounded rfl
     rw [selectResult]
     split
     next fullWidth =>
        have identity : n = 31 := by simpa using fullWidth
        subst n
        rw [Instruction.run,sxLaw,eq,castLaw,finishInt,ite_eq_left (by simp [legal])]
     rw [filterRangeLaw,eq,exactWord 31 _ legal,castLaw,finishInt]
     simp only [Bool.false_or,decide_eq_true_eq]
   simp only [selectResult,Bool.true_or,ite_true,Instruction.run,sxLaw,eq,castLaw,finishInt]
def over (minus : Bool) (x y r : Signal) : Signal :=
    let left := Signal.binary .sgt (.literal 0) x
    let right := Signal.binary .sgt (.literal 0) y
    let change := Signal.binary .bxor (minusFlag r) left
    if minus then Signal.binary .band change (.binary .bxor left right)
    else Signal.binary .band (.binary .eq right left) change

theorem signalOverflow (minus : Bool) (x y r : Signal) (a : Input) :
   (over minus x y r).eval a =
     flagWord (¬withinRange minus (x.eval a).toInt (y.eval a).toInt (r.eval a).toInt) := by
   have flip (u : Signal) :
       (Signal.binary .sgt (.literal 0) u).eval a = flagWord ((u.eval a).toInt < 0) :=
     gtInt 0 _
   have test (x y : Signal) (op : Binary) :
       (Signal.binary op x y).eval a = op.apply (x.eval a) (y.eval a) := rfl
   cases minus <;> simp only [over,Bool.false_eq_true,ite_true,ite_false,
       test _ _ .band,test _ _ .bxor,test _ _ .eq,flip,negativeFlag,withinRange,positiveOp]
   all_goals
     by_cases p : (x.eval a).toInt < 0 <;>
       by_cases q : (y.eval a).toInt < 0 <;> by_cases s : (r.eval a).toInt < 0 <;>
       simp only [p,q,s,←Int.not_lt, ite_true,ite_false,not_true_eq_false,
          not_false_eq_true,or_true,or_false,flagWord] <;> rfl

def sumDecision (n : Size) (minus wrap : Bool) (x y : Signal) :=
   let z := combine minus x y
   let r := selectResult n wrap z
   if wrap then r else Instruction.trap (over minus x y z) 17 r

theorem sumPaths (n : Size) (minus wrap : Bool) (x y : Signal) (a : Input) :
   (sumDecision n minus wrap x y).run a =
      finishInt n wrap (result minus (x.eval a).toInt (y.eval a).toInt) := by
   let z := combine minus x y
   let k := result minus (x.eval a).toInt (y.eval a).toInt
   have eq : (z.eval a).toInt = k.bmod (2^256) := by
      rw [show z = combine minus x y from rfl,combineLaw];exact sumLow _ _ _
   have ok := condition minus (x.eval a) (y.eval a) (z.eval a) eq
   cases wrap
   case true => exact selected n true z a k eq (by intro h; contradiction)
   simp only [sumDecision,Bool.false_eq_true,ite_false]
   rw [trapCase (signalOverflow minus x y z a)]
   split
   next bad =>
      have h : ¬fitsInt n k := fun v => bad (ok.mpr (wideEnough n k v))
      change Except.error 17 = finishInt n false k
      rw [finishInt,ite_eq_right (by simp [h])]
   next good => exact selected n false z a k eq (fun _ => ok.mp (Classical.not_not.mp good))

def sumOptions : Selection where
  attempt _ op x y :=
      match op with
      | .sint n w .add => some (sumDecision n false w x y)
      | .sint n w .sub => some (sumDecision n true w x y)
      | _ => none
  law a _ _ op x y z h := by
      cases op <;> try contradiction
      case sint n w k =>
        cases k <;> try contradiction
        · cases h;exact sumPaths n false w x y a
        · cases h;exact sumPaths n true w x y a

end Path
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
open WordVM FromSource
namespace Path

/-! Signed quotient and remainder. EVM's exceptional MIN / -1
    result wraps; checked Solidity must report overflow instead.
    Every zero divisor panics even in an unchecked expression. -/

theorem absWithin (n : Size) {x : Int} (h : fitsInt n x) :
   x.natAbs ≤ half n := by unfold fitsInt at h;omega

theorem divEdge (n : Size) {x y : Int} (h : fitsInt n x) (nz : y ≠ 0) :
    fitsInt n (x.tdiv y) ↔ ¬(x = - (half n : Int) ∧ y = -1) := by
    have pos := halfPositive n
    by_cases neg : y = -1
    · rw [neg,Int.tdiv_neg,Int.tdiv_one]
      unfold fitsInt at h ⊢;omega
    by_cases one : y = 1
    · rw [one, Int.tdiv_one];exact iff_of_true h (by omega)
    have large : 1 < y.natAbs := by omega
    have m := absWithin n h
    have lt : (x.tdiv y).natAbs < half n := by
       rw [Int.natAbs_tdiv]
       change x.natAbs / y.natAbs < half n
       by_cases zero : x.natAbs = 0
       · rw [zero,Nat.zero_div];exact pos
       exact Nat.lt_of_lt_of_le (Nat.div_lt_self (by omega) large) m
    unfold fitsInt;omega

theorem remInside (n : Size) (x : Int) {y : Int} (h : fitsInt n y) (nz : y ≠ 0) :
    fitsInt n (x.tmod y) := by
    have lo : (x.tmod y).natAbs < half n := by
       rw [Int.natAbs_tmod]
       exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Int.natAbs_pos.mpr nz)) (absWithin n h)
    unfold fitsInt;omega

theorem sdiv (x y : Word) :
    (Evm.sdiv x y).toInt = (x.toInt.tdiv y.toInt).bmod (2^256) :=
   BitVec.toInt_sdiv x y

theorem smod (x y : Word) (nz : y ≠ 0) :
    (Evm.smod x y).toInt = (x.toInt.tmod y.toInt).bmod (2^256) := by
    have h : (y == 0) = false := beq_eq_false_iff_ne.mpr nz
    rw [Evm.smod,h,Bool.cond_false]
    have norm := admitted 31 _ (allInt (x.srem y))
    rw [BitVec.toInt_srem] at norm ⊢
    exact norm.symm

def minNeg (n : Size) (x y : Signal) :=
   Signal.binary .mul (.binary .eq (.literal (low n)) x) (.binary .eq (.literal full) y)

theorem intWord (x y : Word) : x = y ↔ x.toInt = y.toInt := BitVec.toInt_inj.symm

theorem exceptLaw (n : Size) (x y : Signal) (a : Input) :
   (minNeg n x y).eval a =
   flagWord ((x.eval a).toInt = -(half n : Int) ∧ (y.eval a).toInt = -1) := by
   change Evm.mul (Evm.eq (low n) (x.eval a)) (Evm.eq full (y.eval a)) = _
   have left : low n = x.eval a ↔ (x.eval a).toInt = -(half n : Int) := by
       rw [intWord,lowInt,eq_comm]
   have right : full = y.eval a ↔ (y.eval a).toInt = -1 := by
       rw [intWord,show full.toInt = -1 by decide,eq_comm]
   simp only [eqTest,flagWord,left,right]
   split <;> split <;> simp_all only [ and_true,  and_false, ite_true,ite_false]
   all_goals rfl

def signedDivide (n : Size) (wrap rem : Bool) (x y : Signal) :=
   let v := Signal.binary (if rem then .smod else .sdiv) x y
   let r := Instruction.done (sx n v)
   Instruction.trap y.no 18
      (if wrap || rem then r else .trap (minNeg n x y) 17 r)

theorem narrowedLow (n : Size) (v : Signal) (a : Input) (z : Int)
     (h : (v.eval a).toInt = z.bmod (2^256)) :
    (sx n v).eval a = BitVec.ofInt 256 (z.bmod (modulus n)) := by
   have eq : v.eval a = BitVec.ofInt 256 z := by
      rw [intWord,h,BitVec.toInt_ofInt]
   rw [sxLaw,eq,castLaw]

theorem divPath (n : Size) (w : Bool) (x y : Signal) (a : Input)
    (before : canonical (.sint n) (x.eval a)) :
    (signedDivide n w false x y).run a =
       Math.integer n w (x.eval a).toInt (y.eval a).toInt .div := by
   have iffZero : y.eval a = 0 ↔ (y.eval a).toInt = 0 := intWord _ (0:Word)
   simp only [signedDivide,trapCase (Signal.negative a y),Math.integer,Bool.or_false,iffZero,
        Bool.false_eq_true,ite_false]
   split
   · rfl
   next nz =>
     have law := divEdge n ((signedRange n _).mp before) nz
     have raw := narrowedLow n (.binary .sdiv x y) a _ (sdiv (x.eval a) (y.eval a))
     cases w
     case true => simp only [ite_true,Instruction.run,raw,finishInt,Bool.true_or]
     simp only [Bool.false_eq_true,ite_false,trapCase (exceptLaw n x y a),Instruction.run,raw,
       finishInt,Bool.false_or,decide_eq_true_eq,law]
     split <;> simp_all

theorem remPath (n : Size) (w : Bool) (x y : Signal) (a : Input)
    (before : canonical (.sint n) (y.eval a)) :
    (signedDivide n w true x y).run a =
       Math.integer n w (x.eval a).toInt (y.eval a).toInt .mod := by
   have iffZero : y.eval a = 0 ↔ (y.eval a).toInt = 0 := intWord _ (0:Word)
   simp only [signedDivide,trapCase (Signal.negative a y),Math.integer,Bool.or_true,iffZero,ite_true]
   split
   · rfl
   next nz =>
     have law := remInside n (x.eval a).toInt ((signedRange n _).mp before) nz
     have raw := narrowedLow n (.binary .smod x y) a _ (smod (x.eval a) (y.eval a) (mt iffZero.mp nz))
     simp only [Instruction.run,raw,finishInt,law,decide_true,Bool.or_true,ite_true]
def divideOptions : Selection where
   attempt hs op x y := match op with
     | .sint n w .div => if known hs (.sint n) x then some (signedDivide n w false x y) else none
     | .sint n w .mod => if known hs (.sint n) y then some (signedDivide n w true x y) else none
     | _ => none
   law a hs valid op x y p h := by
     cases op <;> try contradiction
     case sint n w k =>
       cases k <;> try contradiction
       all_goals dsimp only at h; split at h <;> try contradiction
       · rename_i hit;cases h;exact divPath _ _ _ _ _ (verified valid hit)
       · rename_i hit;cases h;exact remPath _ _ _ _ _ (verified valid hit)

theorem division : Guarantee (target divideOptions) := correctness _
end Path
end Width
end Language
end LedgerVM

end
