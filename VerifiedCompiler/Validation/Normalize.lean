import VerifiedCompiler.Validation.Solver

set_option Elab.async false

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! A common observation language for code using shifts instead of
    powers of two, opposite jump polarities and shared panic edges. -/
namespace Polish
open Signal (literal unary binary)
open Harvest.Quotient

def raiseBy (k : Word) (x : Signal) : Signal :=
  let d := k.toNat.log2
  if d < 256 ∧ k = Series.w (2^d) then
    binary .shl (.literal (Series.w d)) x
  else binary .mul (.literal k) x

def score : Signal → Nat
  | .binary _ (.literal n) _ => n.toNat+1
  | _ => 0

def improve2 (op : Binary) (x y : Signal) : Signal :=
  if Canon.symmetric op && Canon.rank x == Canon.rank y && score y < score x then
    binary op y x
  else binary op x y

def clean : Signal → Signal
  | .unary .isZero (.unary .isZero (.unary .isZero z)) => .unary .isZero z
  | .binary .mul (.literal k) y => raiseBy k y
  | .binary .shr (.literal k) y =>
      if 256 ≤ k.toNat then .literal 0 else binary .shr (.literal k) y
  | .binary op x y => improve2 op x y
  | x => x

variable (a : Input)
theorem raised (k : Word) (y : Signal) :
    (raiseBy k y).eval a = Evm.mul k (y.eval a) := by
  unfold raiseBy
  dsimp only
  split
  next h =>
    change Evm.shl (Series.w k.toNat.log2) (y.eval a) = _
    rw [←Quotient.raise _ _ h.1,←h.2]
  rfl

theorem swapped (op : Binary) (x y : Signal) :
    (improve2 op x y).eval a = op.apply (x.eval a) (y.eval a) := by
  unfold improve2
  split
  next h =>
    simp only [Bool.and_eq_true] at h
    exact Canon.comm _ _ _ h.1.1
  rfl

theorem cleanEq (x : Signal) : (clean x).eval a = x.eval a := by
  unfold clean
  split
  · exact (clamp _).symm
  · exact raised _ _ _
  · split
    next h => exact (shiftToZero _ _ h).symm
    rfl
  · exact swapped _ _ _ _
  · rfl

def carry : Signal → Signal
  | .unary k x => clean (.unary k (carry x))
  | .binary k x y => clean (.binary k (carry x) (carry y))
  | .triple k x y z => .triple k (carry x) (carry y) (carry z)
  | x => x

theorem carries (x : Signal) : (carry x).eval a = x.eval a := by
  induction x <;> simp only [carry,cleanEq,Signal.eval, *]

def refine (x : Signal) : Signal := carry (Facts.reduce [] (improve x))

theorem refines (x : Signal) : (refine x).eval a = x.eval a := by
  rw [refine,carries,Facts.safe (Facts.nil _),improves]

def press (n : Word) (v : Signal) (l r : Tree) : Tree :=
  if n.toNat < 256 then .ask (binary .lt (literal (Series.w (2^n.toNat-1))) v) l r
  else (r : Tree)

theorem pressed (n : Word) (v : Signal) (l r : Tree) :
    (press n v l r).eval a = Tree.eval a (.ask (.binary .shr (.literal n) v) l r) := by
  unfold press
  split
  next lo =>
    have m := bits (v.eval a) _ lo
    have n0 : Series.w n.toNat = n := by simp [Series.w]
    rw [n0] at m
    rw [Tree.eval,Tree.eval]
    exact ite_congr (propext (Decidable.not_iff_not.mp m.symm)) (fun _ => rfl) (fun _ => rfl)
  next hi =>
    simp only [Tree.eval,Signal.eval,Binary.apply,shiftToZero _ n (Nat.le_of_not_gt hi),ite_true]

def ask (x : Signal) (l r : Tree) : Tree :=
   match x with
   | .binary .bor p q => .ask p l (.ask q l r)
   | .binary .shr (.literal n) y => press n y l r
   | v => .ask v l r

theorem askEq (x : Signal) (l r : Tree) : (ask x l r).eval a =
    if x.eval a = 0 then r.eval a else l.eval a := by
  unfold ask
  split
  · simp only [Tree.eval,Signal.eval,Binary.apply,Quotient.either]
    split <;> simp only [*, true_and,false_and,ite_false]
  · exact pressed a _ _ _ _
  · rfl

def normal : Tree → Tree
 | .halt .refuse => .halt .refuse
 | .halt (.panic x) => .halt (.panic (refine x))
 | .halt (.give xs) => .halt (.give (xs.map refine))
 | .ask c l r => ask (refine c) (normal l) (normal r)

theorem same (t : Tree) : (normal t).eval a = t.eval a := by
  induction t with
  | halt h =>
    cases h <;> simp only [normal,Tree.eval,Exit.outcome,List.map_map,
      Function.comp_def,refines]
  | ask c l r ih ih' => rw [normal,askEq,refines,ih,ih',Tree.eval]

end Polish

def acceptsTrees (limit : Nat) (source target : Tree) : Bool :=
   Solver.prove limit [] (Polish.normal source) (Polish.normal target)

theorem accepted {n : Nat} {p : Program} {s : Summary}
    (small : FromSource.accepts p = true)
    (proof : acceptsTrees n (FromSource.contract p) s.tree = true)
    (e : Env) (bound : e.input.length < 2^256) :
    p.denote e = s.outcome e := by
  have h := Solver.universal proof (image e)
  rw [Polish.same,Polish.same,FromSource.law p small e bound] at h
  exact h

end Harvest

end

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! The optimizer may pack guards using bitwise masks, or use the
    difference as a conditional branch. These identities are conditional
    on one-bit operands where required, never on test cases. -/
namespace Marks
open Signal (unary binary literal)
open Facts (knownBit boolean)
variable (a : Input)

def mask (k : Binary) (x y : Signal) : Signal :=
  if knownBit x && knownBit y then
     match k with
     | .band => binary .mul x y
     | .mul => Signal.yes (binary .mul x y)
     | _ => binary k x y
  else binary k x y

theorem masked (k : Binary) (x y : Signal) :
    (mask k x y).eval a = k.apply (x.eval a) (y.eval a) := by
  unfold mask
  split
  next h =>
    obtain ⟨b,d⟩ := (Bool.and_eq_true _ _).mp h
    cases k <;> try rfl
    all_goals
      rcases boolean (a:=a) b with e|e <;> rcases boolean (a:=a) d with g|g <;>
        simp only [Signal.yes,Signal.no,Signal.eval,e,g] <;> rfl
  rfl

def certify : Signal → Signal
  | .unary k x => unary k (certify x)
  | .binary k x y => mask k (certify x) (certify y)
  | .triple k x y z => .triple k (certify x) (certify y) (certify z)
  | x => x

theorem correct (x : Signal) : (certify x).eval a = x.eval a := by
  induction x <;> simp only [certify,Signal.eval,masked, *]

def test (c : Signal) (l r : Tree) : Tree :=
  match c with
  | .binary .sub x y => .ask (Quotient.checkedEq x y) r l
  | x => .ask x l r

theorem testing (c : Signal) (l r : Tree) :
    (test c l r).eval a = if c.eval a = 0 then r.eval a else l.eval a := by
  unfold test
  split
  next x y =>
    rw [Tree.eval,Quotient.checkedEq_ok]
    have d := delta a x y
    simp only [live,Canon.arrangeEq] at d
    have q : (binary .eq x y).eval a = 0 ↔
        (binary .sub x y).eval a ≠ 0 := by
      rw [Signal.eval]
      have b := Bool.eq_iff_iff.mp d
      simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,ne_eq,Classical.not_not] at b
      exact b.symm
    by_cases z : (binary .sub x y).eval a = 0
    · rw [ite_eq_right (mt q.mp (Classical.not_not.mpr z)),ite_eq_left z]
    rw [ite_eq_left (q.mpr z),ite_eq_right z]
  rfl

def mark : Tree → Tree
  | .ask c l r => test (certify c) (mark l) (mark r)
  | .halt .refuse => .halt .refuse
  | .halt (.panic x) => .halt (.panic (certify x))
  | .halt (.give xs) => .halt (.give (xs.map certify))

theorem preserved (t : Tree) : (mark t).eval a = t.eval a := by
  induction t with
  | halt h =>
    cases h <;> simp only [mark,Tree.eval,Exit.outcome,List.map_map,
      Function.comp_def,correct]
  | ask c l r ih ih' => rw [mark,testing,correct,ih,ih',Tree.eval]

end Marks

def simplify (t : Tree) := Marks.mark (Polish.normal t)

def agrees (n : Nat) (x y : Tree) : Bool :=
  Solver.prove n [] (simplify x) (simplify y)

theorem valid {n : Nat} {p : Program} {s : Summary}
    (small : FromSource.accepts p = true)
    (proof : agrees n (FromSource.contract p) s.tree = true)
    (e : Env) (bound : e.input.length < 2^256) :
    p.denote e = s.outcome e := by
  have h := Solver.universal proof (image e)
  simp only [simplify,Marks.preserved,Polish.same] at h
  rw [FromSource.law p small e bound] at h
  exact h

end Harvest

end
