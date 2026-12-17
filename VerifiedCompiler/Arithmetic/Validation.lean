import VerifiedCompiler.Arithmetic.Emitter

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Width
open WordVM Signal

/-! Emit a signed arithmetic operation as one payload and one
    exception flag. The flag and the payload may compute independently,
    but a high-word overflow has priority over the narrowing step. -/
def minusFlag (x : Signal) := Signal.binary .slt x Signal.zero

theorem negativeFlag (a : Input) (x : Signal) :
   (minusFlag x).eval a = flagWord ((x.eval a).toInt < 0) := ltInt _ (0:Word)

theorem pick {a : Input} {p : Prop} [Decidable p] {x : Signal}
   (flag : x.eval a = flagWord p) (u v : Signal) :
    (Signal.select x u v).eval a = if p then u.eval a else v.eval a := by
    rw [selects,flag,flagWord]
    split
    · rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]

def negativeTest (x u v : Signal) := Signal.select (minusFlag x) u v
theorem negativeTestLaw (a : Input) (x u v : Signal) :
    (negativeTest x u v).eval a = if (x.eval a).toInt < 0 then u.eval a else v.eval a :=
    pick (negativeFlag _ _) _ _

def positiveTest (minus : Bool) (y u v : Signal) :=
   if minus then negativeTest y u v else negativeTest y v u

theorem positiveTestLaw (a : Input) (minus : Bool) (y u v : Signal) :
    (positiveTest minus y u v).eval a =
        if positiveOp minus (y.eval a).toInt then u.eval a else v.eval a := by
   cases minus <;> simp only [positiveOp,positiveTest,ite_true,Bool.false_eq_true,ite_false,
       negativeTestLaw]
   all_goals split <;> (split <;> first | rfl | omega)

def penalty : Signal := .literal 17

def violation (minus : Bool) (x y r : Signal) :=
   negativeTest x
     (positiveTest minus y Signal.zero (negativeTest r Signal.zero penalty))
     (positiveTest minus y (negativeTest r penalty Signal.zero) Signal.zero)

theorem violationLaw (a : Input) (minus : Bool) (x y r : Signal) :
   (violation minus x y r).eval a =
       if withinRange minus (x.eval a).toInt (y.eval a).toInt (r.eval a).toInt then 0 else 17 := by
   simp only [violation,negativeTestLaw,positiveTestLaw,withinRange,penalty,evalZero,Signal.eval]
   by_cases p : (x.eval a).toInt < 0 <;> by_cases q : positiveOp minus (y.eval a).toInt <;>
        simp only [p,q,true_or,false_or,not_true_eq_false,not_false_eq_true,ite_true,ite_false]
   split <;> split <;> first | rfl | omega

def narrowFlag (n : Size) (x : Signal) :=
   withFlag (no (.binary .eq (cleaned (.sint n) x) x)) 17

theorem narrowFlagLaw (a : Input) (n : Size) (x : Signal) :
    (narrowFlag n x).eval a = if signed n (x.eval a) then 0 else 17 := by
   rw [narrowFlag]
   have eq : (Signal.binary .eq (cleaned (.sint n) x) x).eval a =
       flagWord (signed n (x.eval a)) := by
      rw [Signal.eval,narrowedSignal]
      change Evm.eq (castInt _ _) _ = _
      rw [eqTest]
      exact flagCongr (signedCanonical n _)
   rw [timesCode (negative a _),eq,flagWord]
   split
   · rw [ite_eq_right (by decide)]
   rw [ite_eq_left rfl]
def castResult (n : Size) (wrap : Bool) (x : Checked) : Checked :=
   if wrap then ⟨x.flag,cleaned (.sint n) x.val⟩ else
     ⟨Signal.first x.flag (narrowFlag n x.val),x.val⟩

theorem castResultLaw (a : Input) (n : Size) (w : Bool) (x : Checked) :
    (castResult n w x).atCall a = signedDown n w (x.atCall a) := by
    cases w
    · simp only [castResult,Bool.false_eq_true,ite_false,Checked.atCall,Signal.prefer,narrowFlagLaw]
      by_cases yes : x.flag.eval a = 0
      · rw [ite_eq_left yes,WordVM.decode,WordVM.decode,ite_eq_left yes]
        by_cases inside : signed n (x.val.eval a)
        · rw [ite_eq_left inside,ite_eq_left rfl,signedDown,ite_eq_right (by decide),ite_eq_left inside]
        rw [ite_eq_right inside,ite_eq_right (by decide), signedDown,ite_eq_right (by decide),ite_eq_right inside]
      rw [ite_eq_right yes,WordVM.decode,ite_eq_right yes];rfl
    simp only [castResult,ite_true,Checked.atCall,narrowedSignal,WordVM.decode]
    split <;> rfl

def combine (minus : Bool) (x y : Signal) :=
    Signal.binary (if minus then .sub else .add) x y

theorem combineLaw (a : Input) (minus : Bool) (x y : Signal) :
    (combine minus x y).eval a =
      if minus then x.eval a - y.eval a else x.eval a + y.eval a := by
   cases minus <;> rfl

def checkedSum (minus wrap : Bool) (x y : Signal) : Checked :=
    let r := combine minus x y
    ⟨if wrap then Signal.zero else violation minus x y r,r⟩

theorem checkedSumLaw (a : Input) (minus wrap : Bool) (x y : Signal) :
    (checkedSum minus wrap x y).atCall a =
      finishInt 31 wrap (result minus (x.eval a).toInt (y.eval a).toInt) := by
   let r := combine minus x y
   let value := result minus (x.eval a).toInt (y.eval a).toInt
   have h : (r.eval a).toInt = value.bmod (modulus 31) := by
      rw [show r = combine minus x y from rfl,combineLaw]
      exact sumLow _ _ _
   have gate := condition minus (x.eval a) (y.eval a) (r.eval a) h
   have ret : BitVec.ofInt 256 (value.bmod (modulus 31)) = r.eval a := by
      rw [←h,BitVec.ofInt_toInt]
   cases wrap
   · change WordVM.decode ((violation minus x y r).eval a) (r.eval a) = finishInt 31 false value
     rw [violationLaw]
     by_cases safe : fitsInt 31 value
     · rw [ite_eq_left (gate.mpr safe),finishInt,ite_eq_left (by simp [safe]),ret];rfl
     rw [ite_eq_right (mt gate.mp safe),finishInt,ite_eq_right (by simp [safe])];rfl
   change Except.ok (r.eval a) = finishInt 31 true value
   rw [finishInt,ite_eq_left (by simp),ret]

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
open WordVM Signal

def applyMinus (negate x : Signal) :=
    Signal.select negate (.binary .sub Signal.zero x) x

theorem applyMinusLaw {a : Input} {m : Signal} {negate : Bool}
    (flag : m.eval a = flagWord (negate = true)) (x : Signal) :
    (applyMinus m x).eval a = applySign negate (x.eval a) := by
   rw [applyMinus,pick flag,applySign]
   split
   · exact BitVec.zero_sub _
   rfl

def absSignal (x : Signal) := applyMinus (minusFlag x) x

theorem absSignalLaw (a : Input) (x : Signal) :
   (absSignal x).eval a = Series.w (x.eval a).toInt.natAbs := by
  let negative := decide ((x.eval a).toInt < 0)
  have test : (minusFlag x).eval a = flagWord (negative=true) := by
     rw [negativeFlag];apply flagCongr; simp only [negative,decide_eq_true_eq]
  rw [absSignal,applyMinusLaw test]
  have exact : applySign negative (Series.w (x.eval a).toInt.natAbs) = x.eval a := by
     rw [asInt,polarLaw,BitVec.ofInt_toInt]
  have invol (w : Word) (p : Bool) : applySign p (applySign p w) = w := by
     cases p <;> simp [applySign,BitVec.neg_neg]
  exact (congrArg (applySign negative) exact.symm).trans (invol _ _)

def polarity (op : Factor) (x y : Signal) : Signal :=
   match op with
   | .mod => minusFlag x
   | _ => no (.binary .eq (minusFlag x) (minusFlag y))

theorem polarityLaw (a : Input) (op : Factor) (x y : Signal) :
    (polarity op x y).eval a =
     flagWord (op.direction (decide ((x.eval a).toInt < 0)) (decide ((y.eval a).toInt < 0)) = true) := by
   cases op
   case mod =>
      simp only [polarity,Factor.direction,negativeFlag,decide_eq_true_eq]
   all_goals
      simp only [polarity,Signal.negative,Signal.eval,negativeFlag,Factor.direction]
      by_cases l : (x.eval a).toInt < 0 <;> by_cases r : (y.eval a).toInt < 0 <;>
        simp only [l,r,flagWord,ite_true,ite_false,decide_true,decide_false] <;> rfl

def room (n : Size) (negative : Bool) :=
   if negative then half n else half n - 1

def boundSignal (n : Size) (m : Signal) :=
   Signal.select m (.literal (Series.w (half n))) (.literal (Series.w (half n-1)))

theorem boundValue {a : Input} {m : Signal} {negative : Bool}
   (flag : m.eval a = flagWord (negative=true)) (n : Size) :
    (boundSignal n m).eval a = Series.w (room n negative) := by
   rw [boundSignal,pick flag,room]
   split <;> rfl

def testMagnitude (n : Size) (wrap : Bool) (m v : Signal) : Signal :=
   if wrap then Signal.zero else withFlag (.binary .gt v (boundSignal n m)) 17

theorem magnitudeLaw {a : Input} {m : Signal} {negative : Bool}
   (flag : m.eval a = flagWord (negative=true)) (n : Size) (wrap : Bool) (v : Signal) :
   (testMagnitude n wrap m v).eval a =
      if wrap || (if negative then (v.eval a).toNat ≤ half n else (v.eval a).toNat < half n)
      then 0 else 17 := by
   have test : (Signal.binary .gt v (boundSignal n m)).eval a =
         flagWord (room n negative < (v.eval a).toNat) := by
      rw [Signal.eval,boundValue flag]
      change Evm.gt (v.eval a) (Series.w (room n negative)) = _
      have r : room n negative < 2^256 := by
         have := twice n;have := fits n
         unfold room;split <;> omega
      rw [gtTest,natWord _ r]
   have h := halfPositive n
   cases wrap
   · simp only [testMagnitude,Bool.false_eq_true,ite_false,timesCode test 17,Bool.false_or]
     cases negative <;> simp only [room,Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq] <;>
        split <;> split <;> first | rfl | omega
   rfl

def settle (n : Size) (w : Bool) (m : Signal) (x : Checked) : Checked :=
   ⟨Signal.first x.flag (testMagnitude n w m x.val),
     cleaned (.sint n) (applyMinus m x.val)⟩

theorem settleLaw {a : Input} {m : Signal} {negative : Bool}
   (flag : m.eval a = flagWord (negative=true)) (n : Size) (w : Bool) (x : Checked) :
   (settle n w m x).atCall a = atSign n w negative (x.atCall a) := by
   simp only [settle,Checked.atCall,Signal.prefer,magnitudeLaw flag,narrowedSignal,applyMinusLaw flag]
   by_cases h : x.flag.eval a = 0
   · simp only [h,WordVM.decode,ite_true,atSign,finishMagnitude]
     split <;> split <;> rfl
   simp only [WordVM.decode,h,ite_false,atSign]

def scale (op : Factor) (n : Size) (w : Bool) (x y : Signal) : Checked :=
   let u := absSignal x
   let v := absSignal y
   settle n w (polarity op x y)
       ⟨op.op.trap w u v,op.op.lower u v⟩

theorem scaleCorrect (op : Factor) (a : Input) (n : Size) (w : Bool) (x y : Signal) :
   (scale op n w x y).atCall a =
      answer op n w (x.eval a).toInt (y.eval a).toInt := by
   simp only [scale,settleLaw (polarityLaw a op x y),
      FromSource.afterPair,absSignalLaw,scaling,answer]
   split
   · rfl
   rw [fromMagnitude,exactSigns]
def signedStep (n : Size) (w : Bool) (x y : Signal) : Math → Checked
  | .add => castResult n w (checkedSum false w x y)
  | .sub => castResult n w (checkedSum true w x y)
  | .mul => scale .mul n w x y
  | .div => scale .div n w x y
  | .mod => scale .mod n w x y

theorem signedStepLaw (a : Input) (n : Size) (w : Bool) (k : Math) (x y : Signal) :
    (signedStep n w x y k).atCall a =
       k.integer n w (x.eval a).toInt (y.eval a).toInt := by
   cases k
   · rw [signedStep,castResultLaw,checkedSumLaw,fromResult];rfl
   · rw [signedStep,castResultLaw,checkedSumLaw,fromResult];rfl
   · exact scaleCorrect .mul a _ _ _ _
   all_goals rw [signedStep,scaleCorrect]
   · simp only [answer,dropped,show (Factor.div != Factor.mul) = true from rfl,
         Bool.true_and,beq_iff_eq,Factor.icalc,Math.integer]
   · simp only [answer,dropped,show (Factor.mod != Factor.mul) = true from rfl,
         Bool.true_and,beq_iff_eq,Factor.icalc,Math.integer]

def chip (op : TwoOp) (x y : Signal) :=
   match op with
   | .sint n w k => signedStep n w x y k
   | _ => simpleStep op x y

def small : Kit where
   step := chip
   exactStep a op x y := by
      cases op
      case sint => exact signedStepLaw _ _ _ _ _ _
      all_goals exact simpleOK _ _ _ _

def arithmetic := fused small file

theorem hardware : Guarantee arithmetic := optimizes small file
end Width
end Language
end LedgerVM

end
