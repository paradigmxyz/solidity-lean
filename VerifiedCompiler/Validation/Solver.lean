import VerifiedCompiler.Validation.Trace

set_option Elab.async false

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! Facts are functions of independent inputs, not their sampled
    values. Each entry has a proof obligation under the chosen branch. -/
abbrev Facts := List (Signal × Word)
def Trust (a : Input) (g : Facts) := ∀ p ∈ g, p.1.eval a = p.2

namespace Facts
open Signal (literal unary binary)

variable {a : Input} {g h : Facts}

theorem nil (a : Input) : Trust a [] := by intro x m;cases m

theorem add {x v} (ok : Trust a g) (yes : Signal.eval a x = v) :
    Trust a ((x,v)::g) := by
  intro p mem
  rcases List.mem_cons.mp mem with e|tail
  · subst p;exact yes
  exact ok _ tail

theorem combine (u : Trust a g) (v : Trust a h) : Trust a (g++h) := by
  intro p m
  exact (List.mem_append.mp m).elim (u p) (v p)

def signal (x : Signal) : Facts → Signal
  | [] => x
  | (u,v)::g => if x=u then literal v else signal x g

theorem read (ok : Trust a g) (x : Signal) :
    (signal x g).eval a = x.eval a := by
  induction g with
  | nil => rfl
  | cons pair g ih =>
    obtain ⟨u,v⟩ := pair
    rw [signal]
    split
    next eq => subst u; exact (ok (x,v) List.mem_cons_self).symm
    exact ih (fun p m => ok _ (List.mem_cons_of_mem _ m))

def reduce (g : Facts) : Signal → Signal
  | .literal v => literal v
  | .arg i => signal (.arg i) g
  | .unary k x => signal (un k (reduce g x)) g
  | .binary k x y => signal (Canon.arrange k (reduce g x) (reduce g y)) g
  | .triple k x y z => signal (Canon.order3 k (reduce g x) (reduce g y) (reduce g z)) g

theorem safe (ok : Trust a g) (x : Signal) :
    (reduce g x).eval a = x.eval a := by
  induction x <;> simp only [reduce,read ok,unaryEq,Canon.arrangeEq,Canon.three,Signal.eval, *]

def eqs (x y : Signal) : Facts :=
   match x,y with
   | .literal k,t | t,.literal k => [(t,k)]
   | _,_ => []

theorem eqsValid {x y : Signal} (h : x.eval a = y.eval a) : Trust a (eqs x y) := by
  unfold eqs
  split
  · exact add (nil a) h.symm
  · exact add (nil a) h
  · exact nil _

def knownBit : Signal → Bool
  | .unary .isZero _ | .binary .eq .. | .binary .lt .. | .binary .gt .. => true
  | _ => false

theorem boolean0 {p : Prop} [Decidable p] : flagWord p = 0 ∨ flagWord p = 1 := by
  by_cases h : p <;> simp [flagWord,h]

theorem boolean {x} (h : knownBit x = true) : x.eval a = 0 ∨ x.eval a = 1 := by
  match x with
  | .arg _ | .literal _ | .triple .. => contradiction
  | .unary op v =>
    cases op <;> try contradiction
    rw [Signal.eval,Unary.apply,zeroTest]
    exact boolean0
  | .binary op v w =>
    cases op <;> try contradiction
    all_goals simp only [Signal.eval,Binary.apply,eqTest,ltTest,gtTest]
    all_goals exact boolean0
def says (x : Signal) (b : Bool) : Facts :=
   if b then
     (unary .isZero x,0) :: (if knownBit x then [(x,1)] else [])
   else [(x,0)]

def Represents (a : Input) (t : Signal) (b : Bool) : Prop :=
  decide (t.eval a ≠ 0) = b

theorem base {x b} (h : Represents a x b) : Trust a (says x b) := by
  cases b
  · exact add (nil a) (Classical.not_not.mp (of_decide_eq_false h))
  · have ne : x.eval a ≠ 0 := of_decide_eq_true h
    simp only [says,ite_true]
    apply add
    · split
      next bit => exact add (nil _) ((boolean bit).resolve_left ne)
      exact nil a
    · rw [Signal.eval,Unary.apply,zeroTest,flagWord,ite_eq_right ne]

theorem nzEq {x y : Signal} (h : Represents a (binary .eq x y) true) :
    x.eval a = y.eval a := by
  have ne := of_decide_eq_true h
  rw [Signal.eval,Binary.apply,eqTest,flagWord] at ne
  split at ne
  · assumption
  contradiction

theorem nzLt {x y : Signal} (h : Represents a (binary .lt x y) true) :
    (x.eval a).toNat < (y.eval a).toNat := by
  have ne := of_decide_eq_true h
  rw [Signal.eval,Binary.apply,ltTest,flagWord] at ne
  split at ne
  · assumption
  contradiction

def detail : Signal → Bool → Facts
  | .binary .eq x y,true => eqs x y
  | .binary .lt x y,true => (binary .lt y x,0) :: says y true
  | _,_ => []

theorem refineFacts {x b} (h : Represents a x b) : Trust a (detail x b) := by
  unfold detail
  split
  · exact eqsValid (nzEq h)
  · have pos := nzLt h
    refine add (base ?_) ?_
    · apply decide_eq_true
      intro zero
      rw [zero] at pos
      exact Nat.not_lt_zero _ pos
    · rw [Signal.eval,Binary.apply,ltTest,flagWord,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt pos))]
  exact nil _

def learn (x : Signal) (b : Bool) (g : Facts) :=
  says x b ++ (detail x b ++ g)

theorem learned {x b} (h : Represents a x b) (u : Trust a g) :
    Trust a (learn x b g) := combine (base h) (combine (refineFacts h) u)

end Facts

/-! A branch predicate and its polarity. The normalized predicate is
    shared by opposite branches, and one branch never justifies another. -/
def live (a : Input) (x : Signal) := decide (x.eval a ≠ 0)

structure Guard where
  test : Signal
  positive : Bool

def Guard.flip (g : Guard) : Guard := ⟨g.test,!g.positive⟩
def Guard.truth (a : Input) (g : Guard) :=
  if g.positive then live a g.test else !live a g.test

theorem flipped (a : Input) (g : Guard) :
    g.flip.truth a = !g.truth a := by
  rcases g with ⟨v,_|_⟩ <;> simp [Guard.flip,Guard.truth]

def pivot : Signal → Guard
  | .unary .isZero x => (pivot x).flip
  | .binary .sub x y => ⟨Canon.arrange .eq x y,false⟩
  | .binary .mul (.literal k) y =>
      if k ≠ 0 ∧ Facts.knownBit y = true then pivot y
      else ⟨.binary .mul (.literal k) y,true⟩
  | x => ⟨x,true⟩

theorem negated (a : Input) (x : Signal) :
    live a (.unary .isZero x) = !live a x := by
  simp only [live,Signal.eval,Unary.apply,zeroTest,flagWord]
  by_cases isZero : x.eval a = 0 <;> simp [isZero]

theorem delta (a : Input) (x y : Signal) :
    live a (.binary .sub x y) = !live a (Canon.arrange .eq x y) := by
  simp only [live,Canon.arrangeEq,Signal.eval,Binary.apply,Evm.sub,eqTest,flagWord]
  by_cases same : x.eval a = y.eval a
  · simp [same]
  · have ne : x.eval a - y.eval a ≠ 0 := by
      intro h
      apply same
      have z := congrArg (· + y.eval a) h
      rw [BitVec.sub_add_cancel] at z
      simpa using z
    simp [same];exact decide_eq_true ne

theorem testEq (a : Input) (x : Signal) : (pivot x).truth a = live a x := by
  induction x using pivot.induct
  case case1 x ih => rw [pivot,flipped,ih,negated]
  case case2 x y => exact (delta a x y).symm
  case case3 k y h ih =>
    rw [pivot,ite_eq_left h,ih]
    rcases Facts.boolean (a:=a) h.2 with off|on
    · simp [live,Signal.eval,off,Binary.apply,Evm.mul]
    · simp [live,Signal.eval,on,Binary.apply,Evm.mul];exact h.1
  case case4 k y h => rw [pivot,ite_eq_right h];rfl
  all_goals rw [pivot] <;> first | rfl | assumption

end Harvest

end

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! Comparison by a checked partition of the call domain. A fact
    affects the subtree under the corresponding assumption only. -/
namespace Solver

open Facts
variable {a : Input} {g : Facts}

/-- Independent of the environment queried later. -/
def resolved (g : Facts) (x : Signal) : Option Bool :=
  match signal (un .isZero x) g with
  | .literal v => some (decide (v = 0))
  | _ => none

theorem prediction (u : Trust a g) {x} {b} (h : resolved g x = some b) :
    live a x = b := by
  unfold resolved at h
  split at h
  next v eq =>
    cases h
    have k := read u (un .isZero x)
    rw [eq,Signal.eval,unaryEq,Unary.apply,zeroTest,flagWord] at k
    subst v
    by_cases t : x.eval a = 0 <;> simp [live,t]
  contradiction

structure Partition where
  t : Signal
  hi : Tree
  lo : Tree

def Partition.pick (p : Partition) (a : Input) : Tree := if live a p.t then p.hi else p.lo

def atTest (g : Facts) (x : Signal) (l r : Tree) : Partition :=
  let q := pivot (reduce g x)
  let z := reduce g q.test
  if q.positive then ⟨z,l,r⟩ else ⟨z,r,l⟩

theorem partition (u : Trust a g) (x l r) :
    ((atTest g x l r).pick a).eval a = Tree.eval a (.ask x l r) := by
  let q := pivot (reduce g x)
  have e : q.truth a = live a x := (testEq a _).trans (by simp only [live,safe u])
  have k : live a (reduce g q.test) = live a q.test := by simp only [live,safe u]
  change (Partition.pick (if q.positive then ⟨reduce g q.test,l,r⟩ else ⟨reduce g q.test,r,l⟩) a).eval a = _
  rw [Tree.eval]
  by_cases h : q.positive = true
  · rw [ite_eq_left h,Partition.pick,k]
    rw [Guard.truth,ite_eq_left h] at e
    rw [e]
    simp only [live,decide_eq_true_eq,ne_eq]
    by_cases y : x.eval a = 0 <;> simp only [y,not_true_eq_false,ite_false,ite_true,not_false_eq_true]
  · rw [ite_eq_right h,Partition.pick,k]
    rw [Guard.truth,ite_eq_right h] at e
    by_cases y : x.eval a = 0
    · have b : live a q.test = true := by simpa [live,y] using e
      rw [ite_eq_left b,ite_eq_left y]
    · have b : ¬live a q.test = true := by
        have m : live a x = true := decide_eq_true y
        rw [m] at e
        intro h;rw [h] at e; contradiction
      rw [ite_eq_right b,ite_eq_right y]

def all (g : Facts) (p : Partition) (next : Facts → Tree → Bool) : Bool :=
  match resolved g p.t with
  | some true => next g p.hi
  | some false => next g p.lo
  | none => next (learn p.t true g) p.hi && next (learn p.t false g) p.lo

theorem covers (u : Trust a g) {p : Partition} {next} (ok : all g p next = true)
    {goal : Tree → Prop} (ih : ∀ {d j}, Trust a d → next d j = true → goal j) :
    goal (p.pick a) := by
  unfold all at ok
  cases h : resolved g p.t with
  | some b =>
    rw [Partition.pick,prediction u h]
    rw [h] at ok
    cases b
    · exact ih u ok
    · exact ih u ok
  | none =>
    rw [h] at ok
    obtain ⟨x,y⟩ := (Bool.and_eq_true _ _).mp ok
    rw [Partition.pick]
    cases eq : live a p.t
    · exact ih (learned eq u) y
    · exact ih (learned eq u) x
def equivalent (g : Facts) : Exit → Exit → Bool
  | .refuse,.refuse => true
  | .give xs,.give ys => decide (xs.map (reduce g) = ys.map (reduce g))
  | .panic x,.panic y => decide (reduce g x = reduce g y)
  | _,_ => false

theorem atoms (u : Trust a g) {x y} (ok : equivalent g x y = true) :
    Exit.outcome a x = Exit.outcome a y := by
  cases x <;> cases y <;> try contradiction
  · rfl
  · have t := congrArg (Signal.eval a) (of_decide_eq_true ok)
    simp only [safe u] at t
    simp only [Exit.outcome,t]
  · have t := congrArg (List.map (Signal.eval a)) (of_decide_eq_true ok)
    simp only [List.map_map,Function.comp_def,safe u] at t
    simp only [Exit.outcome,t]

def prove : Nat → Facts → Tree → Tree → Bool
  | 0,_,_,_ => false
  | n+1,g,.ask c x y,z => all g (atTest g c x y) (fun h p => prove n h p z)
  | n+1,g,.halt x,.ask c l r => all g (atTest g c l r) (fun h p => prove n h (.halt x) p)
  | _+1,g,.halt x,.halt y => equivalent g x y

theorem honest {n x y} (u : Trust a g) (ok : prove n g x y = true) :
    Tree.eval a x = Tree.eval a y := by
  induction n generalizing x y g with
  | zero => contradiction
  | succ n ih =>
    cases x with
    | ask c t e =>
      rw [←partition u c t e]
      rw [prove] at ok
      exact covers (goal:=fun j => j.eval a = y.eval a) u ok (fun h l => ih h l)
    | halt x =>
      cases y with
      | ask c t e =>
        rw [←partition u c t e]
        rw [prove] at ok
        exact covers (goal:=fun j => x.outcome a = j.eval a) u ok
          (fun h l => ih (x:=.halt x) h l)
      | halt y => exact atoms u ok

theorem universal {n x y} (ok : prove n [] x y = true) (a : Input) :
    Tree.eval a x = Tree.eval a y := honest (nil a) ok
end Solver
end Harvest

end

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! Certified normalization of solc-style product checks, including
    the zero divisor. The argument is over all 256-bit factors, not
    bounded integers or quotients assumed to divide exactly. -/
namespace Quotient

theorem divides (x y : Word) (nz : y ≠ 0) :
    Evm.div (Evm.mul x y) y = x ↔ ¬carryMul x y := by
  have pos : 0 < y.toNat := Nat.pos_of_ne_zero (fun e => nz (BitVec.eq_of_toNat_eq e))
  rw [BitVec.toNat_eq,divExact]
  constructor
  · intro hit wrap
    have lower := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_eq hit.symm)
    have high := (Evm.mul x y).isLt
    exact (Nat.not_le_of_lt high) (Nat.le_trans wrap lower)
  · intro ok
    rw [prodExact _ _ ok,Nat.mul_div_cancel _ pos]

theorem invert (p : Prop) [Decidable p] :
    Evm.iszero (flagWord p) = flagWord (¬p) := by
  by_cases h : p <;> simp [zeroTest,flagWord,h]

def formula (x y : Word) : Word :=
  Evm.mul (Evm.iszero (Evm.iszero y)) (Evm.gt x (Evm.div full y))

theorem nonzero (x y : Word) (nz : y ≠ 0) :
    Evm.eq (Evm.div (Evm.mul x y) y) x = Evm.iszero (formula x y) := by
  rw [eqTest,formula,mulOverflow,invert]
  exact flagCongr (divides x y nz)

theorem total (x y : Word) :
    Evm.or (Evm.eq (Evm.div (Evm.mul x y) y) x) (Evm.iszero y) =
       Evm.iszero (formula x y) := by
  by_cases h : y=0
  · subst y
    rw [formula,mulOverflow,eqTest]
    have ok : ¬carryMul x 0 := by simp [carryMul,limit]
    rw [Evm.or,zeroTest,zeroTest]
    by_cases e : Evm.div (Evm.mul x 0) 0 = x <;> simp only [flagWord,ok,e,ite_false,ite_true] <;> rfl
  · rw [nonzero _ _ h]
    have z : Evm.iszero y = 0 := by rw [zeroTest,flagWord,ite_eq_right h]
    rw [Evm.or,z];simp

theorem raise (x : Word) (n : Nat) (lo : n < 256) :
    Evm.mul (Series.w (2^n)) x = Evm.shl (Series.w n) x := by
  have a : (Series.w n).toNat=n := Nat.mod_eq_of_lt (by omega)
  have h : BitVec.ult (Series.w n) 256 = true := by rw [BitVec.ult_iff_toNat_lt,a];exact lo
  rw [Evm.mul,BitVec.mul_comm,Evm.shl,h]
  apply BitVec.eq_of_toNat_eq
  change (x*Series.w (2^n)).toNat = (x <<< (Series.w n).toNat).toNat
  have lt : 2^n < 2^256 := Nat.pow_lt_pow_right (by decide) lo
  have r : (Series.w (2^n)).toNat = 2^n := Nat.mod_eq_of_lt lt
  rw [BitVec.toNat_mul,r,a,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]

theorem shiftToZero (x n : Word) (too : 256 ≤ n.toNat) :
    Evm.shr n x = 0 := by
  have h : BitVec.ult n 256 ≠ true := fun z => Nat.not_lt_of_le too (BitVec.ult_iff_toNat_lt.mp z)
  rw [Evm.shr,Bool.eq_false_iff.mpr h];rfl

theorem bits (x : Word) (n : Nat) (lo : n < 256) :
    Evm.shr (Series.w n) x ≠ 0 ↔ Evm.lt (Series.w (2^n-1)) x ≠ 0 := by
  have a : (Series.w n).toNat=n := Nat.mod_eq_of_lt (by omega)
  have good : BitVec.ult (Series.w n) 256 = true := by rw [BitVec.ult_iff_toNat_lt,a];exact lo
  have lt : 2^n < 2^256 := Nat.pow_lt_pow_right (by decide) lo
  have pos : 0 < 2^n := Nat.two_pow_pos n
  have r : (Series.w (2^n-1)).toNat = 2^n-1 := Nat.mod_eq_of_lt (by omega)
  rw [Evm.shr,good,Bool.cond_true,ltTest,r]
  change x >>> (Series.w n).toNat ≠ 0 ↔ _
  rw [a,Ne,BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show (0:Word).toNat = 0 from rfl,flagWord]
  split
  · have g0 : 1 ≤ x.toNat / 2^n := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    exact iff_of_true (by omega) (by decide)
  · have hz : x.toNat / 2^n = 0 := Nat.div_eq_of_lt (by omega)
    simp [hz]

theorem clamp (w : Word) :
    Evm.iszero (Evm.iszero (Evm.iszero w)) = Evm.iszero w := by
  have x := (zeroTest w).trans rfl
  rw [x]
  by_cases h : w=0 <;> simp only [flagWord,h,ite_false,ite_true] <;> rfl

theorem either (x y : Word) : Evm.or x y = 0 ↔ x = 0 ∧ y = 0 := by
  simp [Evm.or,BitVec.or_eq_zero_iff]
/-! The recognizer is not trusted. Its certificate identifies the
    multiplied variable and divisor by syntax, not a runtime sample. -/
open Signal (literal unary binary)

def exceeds (x y : Signal) : Signal :=
  binary .mul (Signal.yes y) (binary .gt x (binary .div (.literal full) y))

def factor (x : Signal) : Signal → Option (Signal × Signal)
  | .binary .div (.binary .mul u v) y =>
      if x=u ∧ y=v ∨ x=v ∧ y=u then some (x,y) else none
  | _ => none

variable (a : Input)

theorem factored {x e l r} (h : factor x e = some (l,r)) :
    Evm.eq (e.eval a) (x.eval a) =
    Evm.eq (Evm.div (Evm.mul (l.eval a) (r.eval a)) (r.eval a)) (l.eval a) := by
  unfold factor at h
  split at h
  next u v y =>
    split at h
    next same =>
      cases h
      rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      simp only [Signal.eval,Binary.apply,Evm.mul,BitVec.mul_comm]
    contradiction
  contradiction

def detect : Signal → Option (Signal × Signal)
  | .binary .eq x y => factor x y <|> factor y x
  | _ => none

theorem detected {e x y} (h : detect e = some (x,y)) :
    e.eval a = Evm.eq (Evm.div (Evm.mul (x.eval a) (y.eval a)) (y.eval a)) (x.eval a) := by
  unfold detect at h
  split at h
  next u v =>
    cases f : factor u v with
    | none =>
      rw [f] at h
      exact factored a h
    | some t =>
      rw [f] at h
      cases h
      have q := factored a f
      rw [Signal.eval,Binary.apply,eqTest,flagCongr eq_comm,←eqTest]
      exact q
  contradiction

def grouped (x y : Signal) : Signal :=
  match detect x with
  | some (u,v) =>
     if y = .unary .isZero v then unary .isZero (exceeds u v) else binary .bor x y
  | none => binary .bor x y

theorem groupedEq (x y : Signal) :
    (grouped x y).eval a = Evm.or (x.eval a) (y.eval a) := by
  unfold grouped
  split
  next u v h =>
    split
    next same =>
      subst y
      rw [detected _ h,Signal.eval,Unary.apply,Signal.eval,Unary.apply,total]
      rfl
    rfl
  rfl

def checkedEq (x y : Signal) : Signal :=
  match detect (binary .eq x y) with
  | some (u,.literal v) =>
    if v ≠ 0 then unary .isZero (exceeds u (.literal v)) else binary .eq x y
  | _ => binary .eq x y

theorem checkedEq_ok (x y : Signal) :
    (checkedEq x y).eval a = (binary .eq x y).eval a := by
  unfold checkedEq
  split
  next u v h =>
    split
    next nz =>
      rw [detected _ h]
      change _ = Evm.eq (Evm.div (Evm.mul (u.eval a) v) v) (u.eval a)
      rw [nonzero _ v nz]
      rfl
    rfl
  rfl
def improve : Signal → Signal
  | .binary .eq x y => checkedEq x y
  | .binary .bor x y => grouped (improve x) (improve y)
  | .unary .isZero x => unary .isZero (improve x)
  | v => v

theorem improves (x : Signal) : (improve x).eval a = x.eval a := by
  induction x using improve.induct
  · exact checkedEq_ok _ _ _
  · rename_i x y hx hy
    rw [improve,groupedEq,hx,hy];rfl
  · rename_i x hx
    rw [improve,Signal.eval,hx,Signal.eval]
  · rw [improve] <;> assumption
end Quotient
end Harvest

end
