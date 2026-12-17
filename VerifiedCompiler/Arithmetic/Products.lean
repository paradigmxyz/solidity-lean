import VerifiedCompiler.Arithmetic.Signed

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

/-! Reversible multiplication. The ordinary division-back test
    has one false negative at MIN * -1. The additional sign gate is
    essential. Prove each direction without trusting the optimizer. -/

theorem fromQuotient (n : Size) {x : Int} (fit : fitsInt n x) (y : Int) :
    fitsInt n (x.tdiv y * y) := by
   have le : (x.tdiv y * y).natAbs ≤ x.natAbs := by
      rw [Int.natAbs_mul,Int.natAbs_tdiv]; exact Nat.div_mul_le_self _ _
   have bound := absWithin n fit
   have bound2 : x < 0 → x.tdiv y * y ≤ 0 := by
      intro neg
      have rel := Int.tdiv_mul_add_tmod x y
      have m := Int.tmod_nonneg y (show 0 ≤ -x by omega)
      rw [Int.neg_tmod] at m
      have l : (x.tmod y).natAbs ≤ x.natAbs := by
         rw [Int.natAbs_tmod];exact Nat.mod_le _ _
      omega
   have := halfPositive n
   unfold fitsInt at *
   omega

def recoverProduct (x y : Word) :=
    y = 0 ∨ x = Evm.sdiv (x * y) y

def signBarrier (x y : Word) :=
    y.toInt < 0 ∧ x = low 31

theorem signBarrierExcludes (u v : Word)
    (neg : signBarrier u v) : ¬fitsInt 31 (u.toInt*v.toInt) := by
    obtain ⟨sign,rfl⟩ := neg
    rw [lowInt]
    have almost : (half 31:Int) ≤ - (half 31:Int)*v.toInt := by
       have h := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ -v.toInt by omega)
           (show (0:Int) ≤ half 31 by omega)
       rw [Int.mul_one,Int.mul_neg] at h
       rw [Int.neg_mul];exact h
    exact fun h => (Int.not_lt.mpr almost) h.2

theorem recoverable (x y : Word) (fit : fitsInt 31 (x.toInt*y.toInt)) :
    recoverProduct x y := by
   by_cases z : y=0
   · exact Or.inl z
   have nonzero : y.toInt ≠ 0 := (mt (intWord y 0).mpr z)
   right
   rw [intWord,sdiv,BitVec.toInt_mul]
   rw [show (x.toInt*y.toInt).bmod (2^256) = x.toInt*y.toInt from admitted 31 _ fit]
   rw [Int.mul_tdiv_cancel x.toInt nonzero]
   exact (admitted 31 _ (allInt x)).symm

theorem productFit (x y : Word) :
    recoverProduct x y ∧ ¬signBarrier x y ↔ fitsInt 31 (x.toInt*y.toInt) := by
   constructor
   · rintro ⟨back,barrier⟩
     by_cases zero : y=0
     · subst y;rw [show (0:Word).toInt=0 from rfl,Int.mul_zero]
       exact allInt 0
     have nz : y.toInt ≠ 0 := mt (intWord y 0).mpr zero
     have q := (intWord _ _).mp (back.resolve_left zero)
     rw [sdiv] at q
     by_cases edge : (x*y).toInt = -(half 31:Int) ∧ y.toInt = -1
     · have left : x = low 31 := by
          rw [intWord,lowInt,q,edge.1,edge.2,Int.tdiv_neg,Int.tdiv_one,Int.neg_neg]
          decide
       exact False.elim (barrier ⟨by rw [edge.2];decide,left⟩)
     have same := (divEdge 31 (allInt (x*y)) nz).mpr edge
     have value : x.toInt = (x*y).toInt.tdiv y.toInt :=
        q.trans (admitted 31 _ same)
     rw [value]
     exact fromQuotient 31 (allInt _) _
   intro fit
   exact ⟨recoverable _ _ fit,fun h => signBarrierExcludes _ _ h fit⟩

instance (x y : Word) : Decidable (recoverProduct x y) := by
   unfold recoverProduct;infer_instance

instance (x y : Word) : Decidable (signBarrier x y) := by
   unfold signBarrier;infer_instance

def badDivision (x y : Signal) : Signal :=
  Signal.no (.binary .bor y.no (.binary .eq x (.binary .sdiv (.binary .mul x y) y)))

def badSign (x y : Signal) : Signal :=
  .binary .band (.binary .sgt (.literal 0) y) (.binary .eq (.literal (low 31)) x)

theorem badDivisionLaw (x y : Signal) (a : Input) :
   (badDivision x y).eval a =
      flagWord (¬recoverProduct (x.eval a) (y.eval a)) := by
   change Evm.iszero (Evm.or (Evm.iszero (y.eval a)) (Evm.eq (x.eval a)
     (Evm.sdiv (x.eval a * y.eval a) (y.eval a)))) = _
   rw [zeroTest,zeroTest,eqTest]
   apply flagCongr
   have gate (p q : Prop) [Decidable p] [Decidable q] :
      Evm.or (flagWord p) (flagWord q) = 0 ↔ ¬(p ∨ q) := by
      by_cases i : p <;> by_cases j : q <;>
        simp only [flagWord,i,j,ite_true,ite_false] <;> decide
   exact gate _ _

theorem badSignLaw (x y : Signal) (a : Input) :
    (badSign x y).eval a = flagWord (signBarrier (x.eval a) (y.eval a)) := by
   change Evm.and (Evm.sgt 0 (y.eval a)) (Evm.eq (low 31) (x.eval a)) = _
   simp only [gtInt,eqTest,signBarrier,flagWord,show (0:Word).toInt = 0 from rfl,
      eq_comm (a:=low 31) (b:=x.eval a)]
   split <;> split <;> simp_all only [ and_true,  and_false, ite_true,ite_false]
   all_goals rfl

theorem smallProduct (n : Size) (h : n.val < 16) {x y : Word}
    (u : canonical (.sint n) x) (v : canonical (.sint n) y) :
    fitsInt 31 (x.toInt * y.toInt) := by
   have lu := absWithin n ((signedRange n _).mp u)
   have lv := absWithin n ((signedRange n _).mp v)
   have bb : (x.toInt * y.toInt).natAbs < half 31 := by
      rw [Int.natAbs_mul]
      apply Nat.lt_of_le_of_lt (Nat.mul_le_mul lu lv)
      unfold half
      rw [←Nat.pow_add]
      exact Nat.pow_lt_pow_right (by decide) (show bits n-1+(bits n-1) < 255 by unfold bits;omega)
   unfold fitsInt; omega

def mulInstruction (n : Size) (w skipTest : Bool) (x y : Signal) :=
    let tail := selectResult n w (.binary .mul x y)
    if w || skipTest then tail else
       Instruction.trap (badDivision x y) 17 (.trap (badSign x y) 17 tail)

theorem mulRule (n : Size) (w skipTest : Bool) (x y : Signal) (a : Input)
   (short : skipTest = true → fitsInt 31 ((x.eval a).toInt * (y.eval a).toInt)) :
   (mulInstruction n w skipTest x y).run a =
     Math.integer n w (x.eval a).toInt (y.eval a).toInt .mul := by
   let raw := Signal.binary .mul x y
   have lowBits : (raw.eval a).toInt =
      ((x.eval a).toInt*(y.eval a).toInt).bmod (2^256) := BitVec.toInt_mul _ _
   rw [Math.integer,mulInstruction]
   split
   next simple =>
      apply selected _ _ raw _ _ lowBits
      intro checked
      exact short (by simpa [checked] using simple)
   next wide =>
      simp only [Bool.or_eq_true] at wide
      have checked : w = false := by cases w <;> simp_all
      rw [trapCase (badDivisionLaw x y a),trapCase (badSignLaw x y a)]
      split
      next err =>
         have bad : ¬ fitsInt n ((x.eval a).toInt * (y.eval a).toInt) :=
            fun h => err (recoverable _ _ (wideEnough _ _ h))
         rw [finishInt,ite_eq_right (by simp [bad,checked])]
      next safe =>
         split
         next err =>
            have bad : ¬ fitsInt n ((x.eval a).toInt * (y.eval a).toInt) :=
              fun h => signBarrierExcludes _ _ err (wideEnough _ _ h)
            rw [finishInt,ite_eq_right (by simp [bad,checked])]
         next no =>
            exact selected _ _ raw _ _ lowBits
               (fun _ => (productFit _ _).mp ⟨Classical.not_not.mp safe,no⟩)
def cheap (hs : List Shape) (n : Size) (x y : Signal) :=
    n.val < 16 && known hs (.sint n) x && known hs (.sint n) y

def times : Selection where
   attempt hs op x y := match op with
      | .sint n w .mul => some (mulInstruction n w (cheap hs n x y) x y)
      | _ => none
   law a hs ok op x y p hit := by
      cases op <;> try contradiction
      case sint n w k =>
        cases k <;> try contradiction
        cases hit
        apply mulRule
        intro skipTest
        simp only [cheap,Bool.and_eq_true,decide_eq_true_eq] at skipTest
        exact smallProduct n skipTest.1.1 (verified ok skipTest.1.2) (verified ok skipTest.2)

def numeric (useMask : Bool) :=
   (selectUint useMask).orElse (sumOptions.orElse (times.orElse divideOptions))

def mathTarget (useMask : Bool) := target (numeric useMask)

theorem combined (useMask : Bool) : Guarantee (mathTarget useMask) := correctness _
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

/-! Word-level rewrites used symmetrically by the validator.
    Preserve arbitrary 256-bit values; normalize truthiness only for
    operations whose result is known to be exactly zero or one. -/

theorem eqXor (x y : Word) :
    Evm.iszero (Evm.xor x y) = Evm.eq x y := by
   rw [zeroTest,eqTest]
   apply flagCongr
   change x ^^^ y = 0 ↔ _
   exact BitVec.xor_eq_zero_iff

theorem twiceZero (p : Prop) [Decidable p] :
    Evm.iszero (Evm.iszero (flagWord p)) = flagWord p := by
    by_cases h : p <;> simp only [flagWord,h,ite_true,ite_false] <;> rfl

def boolean : Binary → Bool
  | .eq | .lt | .gt | .slt | .sgt => true
  | _ => false

theorem unitRange {op : Binary} (b : boolean op = true) (x y : Word) :
    Evm.iszero (Evm.iszero (op.apply x y)) = op.apply x y := by
   cases op <;> try contradiction
   all_goals simp only [Binary.apply,eqTest,ltTest,gtTest,ltInt,gtInt,twiceZero]

def remove (x : Signal) :=
   match x with
   | .binary .bxor a b => Signal.binary .eq a b
   | .unary .isZero y@(.binary op _ _) =>
       if boolean op then y else Signal.no x
   | .unary .isZero y@(.unary .isZero _) => y
   | _ => Signal.no x

theorem removeLaw (x : Signal) (a : Input) :
   (remove x).eval a = Evm.iszero (x.eval a) := by
   unfold remove
   split
   · exact (eqXor _ _).symm
   next op u v =>
     split
     next ok => exact (unitRange ok (u.eval a) (v.eval a)).symm
     rfl
   next u =>
     change Evm.iszero _ = Evm.iszero (Evm.iszero (Evm.iszero _))
     rw [zeroTest,twiceZero]
   rfl

def dropLow (n : Size) : Signal → Signal
   | .binary .band (.literal mask) v =>
       if mask = lowMask (bits n) then v else .binary .band (.literal mask) v
   | .binary .band v (.literal mask) =>
       if mask = lowMask (bits n) then v else .binary .band v (.literal mask)
   | x => x

theorem strip (a : Input) (n : Size) (x : Signal) :
    ((dropLow n x).eval a).setWidth (bits n) = (x.eval a).setWidth (bits n) := by
    have erase (v : Word) :
        v.setWidth (bits n) = (Evm.and (lowMask (bits n)) v).setWidth (bits n) := by
       apply BitVec.eq_of_toNat_eq
       rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,maskedNat (bitsFit n).1,Nat.mod_mod]
    unfold dropLow
    split
    next w v =>
      split
      next eq => subst w;exact erase _
      rfl
    next x w _ =>
      split
      next eq =>
        subst w
        change _ = ((x.eval a) &&& lowMask (bits n)).setWidth (bits n)
        rw [BitVec.and_comm];exact erase _
      rfl
    rfl

def coreWord (n : Size) : Signal → Signal
   | .binary .add x y => .binary .add (dropLow n x) (dropLow n y)
   | .binary .sub x y => .binary .sub (dropLow n x) (dropLow n y)
   | .binary .mul x y => .binary .mul (dropLow n x) (dropLow n y)
   | .binary .shl k x => .binary .shl k (dropLow n x)
   | v => v

theorem wordNeg (v : Word) : -v = -(1#256) * v := by
   rw [BitVec.neg_mul,BitVec.one_mul]

theorem rightShifted (n : Size) (k x y : Word)
    (h : x.setWidth (bits n) = y.setWidth (bits n)) :
    (Evm.shl k x).setWidth (bits n) = (Evm.shl k y).setWidth (bits n) := by
   apply BitVec.eq_of_toNat_eq
   have val := congrArg BitVec.toNat h
   simp only [BitVec.toNat_setWidth] at val
   unfold Evm.shl
   cases k.ult 256
   · rfl
   simp only [Bool.cond_true,BitVec.shiftLeft_eq',BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq]
   rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (bitsFit n).1),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (bitsFit n).1)]
   rw [Nat.mul_mod, val,←Nat.mul_mod]

theorem boundedOp (a : Input) (n : Size) (x : Signal) :
   ((coreWord n x).eval a).setWidth (bits n) = (x.eval a).setWidth (bits n) := by
   have ok := (bitsFit n).1
   unfold coreWord; split
   · simp only [Signal.eval,Binary.apply,Evm.add,BitVec.setWidth_add _ _ ok,strip]
   · simp only [Signal.eval,Binary.apply,Evm.sub,BitVec.sub_eq_add_neg,BitVec.setWidth_add _ _ ok,strip]
     rw [wordNeg,BitVec.setWidth_mul _ _ ok,strip,←BitVec.setWidth_mul _ _ ok,←wordNeg]
   · simp only [Signal.eval,Binary.apply,Evm.mul,BitVec.setWidth_mul _ _ ok,strip]
   · exact rightShifted _ _ _ _ (strip _ _ _)
   rfl
def extendCode (key : Word) (x : Signal) :=
   if ok : key.toNat < 32 then
      let n : Size := ⟨key.toNat,ok⟩
      sx n (coreWord n (dropLow n x))
   else Signal.binary .signextend (.literal key) x

theorem extension (key : Word) (x : Signal) (a : Input) :
    (extendCode key x).eval a = Evm.signextend key (x.eval a) := by
   unfold extendCode;split
   next good =>
     let n : Size := ⟨key.toNat,good⟩
     have eq : Series.w n.val = key := by
        change BitVec.ofNat 256 (BitVec.toNat key) = key
        rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
     dsimp only
     rw [sxLaw,castInt,sextWidth,boundedOp,strip,←sextWidth,eq]
   rfl

def both : Binary → Signal → Signal → Signal
   | .sgt,x,y => .binary .slt y x
   | .band,.literal k,v => if k = full then v else .binary .band (.literal k) v
   | .band,v,.literal k => if k = full then v else .binary .band v (.literal k)
   | .signextend,.literal k,v => extendCode k v
   | op,x,y => .binary op x y

theorem bothLaw (op : Binary) (x y : Signal) (a : Input) :
    (both op x y).eval a = op.apply (x.eval a) (y.eval a) := by
   unfold both;split
   · rfl
   next k v =>
      split
      next h => cases h;exact BitVec.allOnes_and.symm
      rfl
   next v k _ =>
      split
      next h => cases h;exact BitVec.and_allOnes.symm
      rfl
   next k v => exact extension _ _ _
   rfl
def reduce : Signal → Signal
   | .unary .isZero v => remove (reduce v)
   | .unary .inv v => .unary .inv (reduce v)
   | .unary .clz v => .unary .clz (reduce v)
   | .binary op x y => both op (reduce x) (reduce y)
   | .triple op x y z => .triple op (reduce x) (reduce y) (reduce z)
   | x => x

theorem reduceLaw (a : Input) (x : Signal) : (reduce x).eval a = x.eval a := by
    induction x
    case unary op x ih =>
       cases op
       all_goals first | (rw [reduce,removeLaw,ih];rfl) | (rw [reduce,Signal.eval,ih];rfl)
    case binary k x y ix iy => rw [reduce,bothLaw,ix,iy];rfl
    case triple k x y z ix iy iz => rw [reduce,Signal.eval,ix,iy,iz];rfl
    all_goals rfl

def finishExit : Harvest.Exit → Harvest.Exit
   | .refuse => .refuse
   | .give xs => .give (xs.map reduce)
   | .panic x => .panic (reduce x)

def cleanedTree : Tree → Tree
   | .halt x => .halt (finishExit x)
   | .ask t y n => .ask (reduce t) (cleanedTree y) (cleanedTree n)

theorem rewriteLaw (a : Input) (t : Tree) : (cleanedTree t).eval a = t.eval a := by
   induction t
   case halt x =>
     cases x <;> simp only [cleanedTree,finishExit,Tree.eval,Harvest.Exit.outcome,
             List.map_map,Function.comp_def,reduceLaw]
   case ask t y n l r => rw [cleanedTree,Tree.eval,reduceLaw,l,r];rfl

def lite : Rewrite := ⟨cleanedTree,rewriteLaw⟩

def relation (hs : List Shape) (budget : Nat) (s t : Tree) : Bool :=
   agrees budget (lite.transform s) (((preprocess hs).thenDo lite).transform t)

theorem matchesCode (p : Selection) {m : Image} {slots : Layout} {steps depth : Nat}
    {hints : List Shape} {x y : Tree}
    (src : sourceTree (target p) m.source slots = some x)
    (trace : nativeTree m slots steps = some y)
    (equal : relation hints depth x y = true) :
    Preserves sourceModel m := joined _ lite ((preprocess hints).thenDo lite) src trace equal
end Path
end Width
end Language
end LedgerVM

end
