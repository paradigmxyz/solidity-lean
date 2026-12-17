import VerifiedCompiler.Arithmetic.Choices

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

/-! Checked publication across an independent compiler and three
external artifacts. The row carries the complete bytes, not their hashes.
The compiler fallback is a fourth product, never proof of a native run. -/

def exactEmission (m : Image) : Bool :=
   match baseline arithmetic m.source with
   | some result => Sealed.identical m result
   | none => false

def Emitted (m : Image) :=
   Domain arithmetic m.source ∧
   baseline arithmetic m.source = some m ∧
   Preserves sourceModel m ∧
   generateImage m.source [] = some (.emitted,m)

theorem emittedHere {m : Image} (yes : exactEmission m = true) : Emitted m := by
    unfold exactEmission at yes; split at yes
    next result ok =>
       have id := Sealed.exactBytes.mp yes
       subst result
       obtain ⟨domain,_,safe⟩ := issued arithmetic ok
       exact ⟨domain,ok,safe,by rw [generateImage,strict,ok];rfl⟩
    contradiction

structure Outputs where
    emitted : Image
    plain : Image
    gas : Image
    size : Image

def SameInput (q : Outputs) :=
    q.emitted.source = q.plain.source ∧ q.emitted.source = q.gas.source ∧
    q.emitted.source = q.size.source

def AllFour (q : Outputs) :=
    SameInput q ∧ Emitted q.emitted ∧ Earned q.plain ∧ Earned q.gas ∧ Earned q.size

def Matrix (rows : List Outputs) := ∀ q ∈ rows, AllFour q

theorem emptyMatrix : Matrix [] := by intro q h;cases h

theorem addRow {q : Outputs} {xs : List Outputs} (front : AllFour q) (rest : Matrix xs) :
     Matrix (q::xs) := by
   intro r mem
   rcases List.mem_cons.mp mem with rfl|tail
   · exact front
   exact rest r tail

theorem together {xs ys : List Outputs} (a : Matrix xs) (b : Matrix ys) :
     Matrix (xs ++ ys) := by
   intro r mem
   rcases List.mem_append.mp mem with l|h
   · exact a r l
   exact b r h

/-- Common source semantics, independent of gas schedule, producer
and choice of machine code. The gas *bound*, not the actual gas
spent, may vary between images. -/
def TiedTo (d : Model) (m : Image) : Prop :=
   ∀ c, Fees c → m.target.Creates c ∧
     Models d.layout m.reserve m.target.code c d.meaning ∧
     Complete c m d ∧ Booted d.layout m.reserve m.target c d.meaning ∧ Boot c m d

def Common (q : Outputs) := ∃ d, sourceModel q.emitted.source = some d ∧ d.Protocol ∧
    ∀ m ∈ [q.emitted,q.plain,q.gas,q.size], m.source = q.emitted.source ∧ TiedTo d m

theorem sameBehavior {s : Bytes} {d : Model} (h : sourceModel s = some d) {m : Image}
    (src : s = m.source) (yes : Preserves sourceModel m) :
    m.source = s ∧ TiedTo d m := by
   subst s
   refine ⟨rfl,?_⟩
   intro c fees
   obtain ⟨other,read,_,_,_,_,all⟩ := yes c fees
   cases Option.some.inj (h.symm.trans read)
   exact all

theorem commonLaw {q : Outputs} (good : AllFour q) : Common q := by
   obtain ⟨⟨a,b,c⟩,⟨_,_,direct,_⟩,⟨_,x⟩,⟨_,y⟩,⟨_,z⟩⟩ := good
   obtain ⟨d,read,protocol,_⟩ := direct (profile 55555) (realized _)
   refine ⟨d,read,protocol,?_⟩
   intro m mem
   simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
   rcases mem with rfl|rfl|rfl|rfl
   · exact sameBehavior read rfl direct
   · exact sameBehavior read a x
   · exact sameBehavior read b y
   exact sameBehavior read c z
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

/-! Recover a compact unsigned projection emitted as two constant
shifts. Unlike the spelling of the mask in the bytecode this statement
does not depend on a particular width or optimization mode. -/

theorem projector (k x : Word) :
    Evm.shr k (Evm.shl k x) = Evm.and (lowMask (256-k.toNat)) x := by
   apply BitVec.eq_of_toNat_eq
   rw [maskedNat (by omega),Evm.shl,Evm.shr]
   cases test : k.ult 256
   · have large : 256 ≤ k.toNat := by
       have bad : ¬ k.ult 256 = true := fun h => Bool.noConfusion (test.symm.trans h)
       rw [BitVec.ult_iff_toNat_lt] at bad
       exact Nat.le_of_not_lt bad
     rw [Nat.sub_eq_zero_of_le large,Nat.pow_zero,Nat.mod_one]
     rfl
   · have small : k.toNat < 256 := (BitVec.ult_iff_toNat_lt.mp test)
     change ((x <<< k.toNat) >>> k.toNat).toNat = _
     rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
         BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
     have base : 2^256 = 2^(256-k.toNat) * 2^k.toNat := by
        rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)]
     rw [base,Nat.mul_mod_mul_right,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-! Drop a widening mask on the *clamped* distance, never on the
original, unbounded argument. The sub-expression is recognized structurally. -/
def distance (k : Word) (x : Signal) : Signal :=
    .binary .add x (.binary .mul (.binary .sub (.literal k) x) (.binary .lt (.literal k) x))

theorem distanceSmall {k : Word} (h : k.toNat < 256) (x : Signal) (a : Input) :
     ((distance k x).eval a).toNat < 256 := by
    let y := x.eval a
    change (y+(k-y)*Evm.lt k y).toNat < 256
    rw [ltTest,flagWord]
    split
    · rw [show (k-y)*1 = k-y from BitVec.mul_one _,
       BitVec.add_comm,BitVec.sub_add_cancel];exact h
    rw [show (k-y)*0 = 0 from BitVec.mul_zero,show y+0=y from BitVec.add_zero _]
    omega

theorem keepsSmall {m v : Word} (h : m &&& lowMask 8 = lowMask 8)
    (fit : v.toNat < 256) : Evm.and m v = v := by
    have mh : lowMask 8 &&& v = v := masked (by decide) v fit
    rw [Evm.and,←mh,←BitVec.and_assoc,h]

def trim (m : Word) (y : Signal) :=
   match y with
   | .binary .add x (.binary .mul (.binary .sub (.literal k) _) _) =>
       if k.toNat < 256 ∧ m &&& lowMask 8 = lowMask 8 ∧ y = distance k x then y
       else .binary .band (.literal m) y
   | _ => .binary .band (.literal m) y

theorem trimLaw (a : Input) (m : Word) (y : Signal) :
    (trim m y).eval a = Evm.and m (y.eval a) := by
   unfold trim
   split
   next x k u v =>
     split
     next h => exact (keepsSmall h.2.1 (by rw [h.2.2];exact distanceSmall h.1 x a)).symm
     rfl
   rfl
def project (op : Binary) (u v : Signal) : Signal :=
   match op,u,v with
   | .shr,.literal k,.binary .shl (.literal j) x =>
      if k = j then trim (lowMask (256-k.toNat)) x else .binary op u v
   | .band,.literal m,y => trim m y
   | _,_,_ => .binary op u v

theorem projectLaw (op : Binary) (u v : Signal) (a : Input) :
    (project op u v).eval a = op.apply (u.eval a) (v.eval a) := by
   unfold project
   split
   next k j x =>
     split
     next eq => cases eq; exact (trimLaw _ _ _).trans (projector _ _).symm
     rfl
   next m y => exact trimLaw _ _ _
   rfl

structure RewriteBinary where
    transform : Binary → Signal → Signal → Signal
    law : ∀ op u v a, (transform op u v).eval a = op.apply (u.eval a) (v.eval a)

namespace RewriteBinary
variable (step : RewriteBinary)

def visit : Signal → Signal
   | .unary op v => .unary op (visit v)
   | .binary op x y => step.transform op (visit x) (visit y)
   | .triple op x y z => .triple op (visit x) (visit y) (visit z)
   | x => x

theorem visitLaw (a : Input) (x : Signal) : (step.visit x).eval a = x.eval a := by
    induction x
    case unary op x ih => rw [visit,Signal.eval,ih];rfl
    case binary k x y ix iy => rw [visit,step.law,ix,iy];rfl
    case triple k x y z ix iy iz => rw [visit,Signal.eval,ix,iy,iz];rfl
    all_goals rfl

def finish : Harvest.Exit → Harvest.Exit
    | .give xs => .give (xs.map step.visit)
    | .panic x => .panic (step.visit x)
    | .refuse => .refuse

def map : Tree → Tree
   | .halt x => .halt (step.finish x)
   | .ask t y n => .ask (step.visit t) (map y) (map n)

theorem mapLaw (a : Input) (t : Tree) : (step.map t).eval a = t.eval a := by
    induction t
    case halt x =>
      cases x <;> simp only [map,finish,Tree.eval,Harvest.Exit.outcome,
                 List.map_map,Function.comp_def,visitLaw]
    case ask t y n l r => rw [map,Tree.eval,visitLaw,l,r];rfl

def lift : Rewrite := ⟨step.map,step.mapLaw⟩

end RewriteBinary

def projectMask := RewriteBinary.lift ⟨project,projectLaw⟩
def projectedBoth (before sort : Bool) (hs : List Shape) (depth : Nat) (s t : Tree) :=
   let f := if sort then sortedRewrite else lite
   let g := if before then (projectMask.thenDo (preprocess hs)).thenDo f
            else ((preprocess hs).thenDo projectMask).thenDo f
   agrees depth ((projectMask.thenDo f).transform s) (g.transform t)

theorem lifted {p : Selection} {m : Image} {l : Layout} {x y : Tree}
    {hints : List Shape} {n j : Nat} {before sort : Bool}
    (src : sourceTree (target p) m.source l = some x)
    (code : nativeTree m l n = some y)
    (ok : projectedBoth before sort hints j x y = true) :
     Preserves sourceModel m := by
   let f := if sort then sortedRewrite else lite
   let g := if before then (projectMask.thenDo (preprocess hints)).thenDo f
            else ((preprocess hints).thenDo projectMask).thenDo f
   exact joined _ (projectMask.thenDo f) g src code ok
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

/-! Wide checked multiplications use two tests: the EVM's own
word-sized product must not wrap, and it must also fit the declared
Solidity type. An unchecked multiplication only needs its projection. -/

def backUnsigned (x y : Word) : Prop := y = 0 ∨ x = Evm.div (x*y) y

instance (x y : Word) : Decidable (backUnsigned x y) := by unfold backUnsigned;infer_instance

theorem unsignedProduct (x y : Word) :
   backUnsigned x y ↔ x.toNat * y.toNat < 2^256 := by
   by_cases z : y = 0
   · subst y
     exact iff_of_true (Or.inl rfl) (by rw [show (0 : Word).toNat = 0 from rfl,Nat.mul_zero];decide)
   have gt : 0 < y.toNat := Nat.pos_of_ne_zero (fun no =>
      z (BitVec.eq_of_toNat_eq (show y.toNat = (0:Word).toNat from no)))
   rw [backUnsigned,or_iff_right z,Evm.div]
   constructor
   · intro same
     have eq := congrArg BitVec.toNat same
     rw [BitVec.toNat_udiv,BitVec.toNat_mul] at eq
     have le : x.toNat * y.toNat ≤ x.toNat * y.toNat % (2^256) :=
       (Nat.le_div_iff_mul_le gt).mp (Nat.le_of_eq eq)
     exact Nat.lt_of_le_of_lt le (Nat.mod_lt _ (Nat.two_pow_pos _))
   intro fit
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.toNat_udiv,BitVec.toNat_mul,Nat.mod_eq_of_lt fit,Nat.mul_div_cancel _ gt]

def lostHigh (x y : Signal) : Signal :=
  Signal.no (.binary .bor y.no (.binary .eq x (.binary .div (.binary .mul x y) y)))

theorem needsHigh (x y : Signal) (a : Input) :
   (lostHigh x y).eval a = flagWord (¬ (x.eval a).toNat * (y.eval a).toNat < 2^256) := by
   change Evm.iszero (Evm.or (Evm.iszero (y.eval a)) (Evm.eq (x.eval a)
     (Evm.div (x.eval a * y.eval a) (y.eval a)))) = _
   rw [zeroTest,zeroTest,eqTest]
   apply flagCongr
   rw [←unsignedProduct]
   have gate (p q : Prop) [Decidable p] [Decidable q] :
     Evm.or (flagWord p) (flagWord q) = 0 ↔ ¬(p ∨ q) := by
      by_cases i : p <;> by_cases j : q <;>
        simp only [flagWord,i,j,ite_true,ite_false] <;> decide
   exact gate _ _

def multiplyChecked (pad : Bool) (n : Size) (x y : Signal) :=
   Instruction.trap (lostHigh x y) 17 (smallCheck pad n (.binary .mul x y))

theorem unsignedWide (pad : Bool) (n : Size) (x y : Signal) (a : Input) :
   (multiplyChecked pad n x y).run a =
      Math.unsigned n false (x.eval a).toNat (y.eval a).toNat .mul := by
   rw [Math.unsigned,multiplyChecked,trapCase (needsHigh x y a)]
   split
   next huge =>
      have bad : ¬ (x.eval a).toNat * (y.eval a).toNat < modulus n :=
        fun h => huge (Nat.lt_of_lt_of_le h (fits n))
      rw [finish,ite_eq_right (by simp [bad])]
   next ok =>
      exact smallCheckLaw a _ _ n pad (wordProduct (x.eval a) (y.eval a)).symm (Classical.not_not.mp ok)

theorem noBarrier {n : Size} (short : n.val < 31) {x : Word}
    (valid : canonical (.sint n) x) (y : Word) : ¬signBarrier x y := by
    have lo := ((signedRange n x).mp valid).1
    have lt : half n < half 31 :=
       Nat.pow_lt_pow_right (by decide) (show bits n - 1 < bits 31 - 1 by unfold bits;omega)
    rintro ⟨_,rfl⟩
    rw [lowInt] at lo
    omega

def multiplySigned (n : Size) (x y : Signal) :=
   Instruction.trap (badDivision x y) 17 (selectResult n false (.binary .mul x y))

theorem signedWide (n : Size) (x y : Signal) (a : Input) (short : n.val < 31)
    (ok : canonical (.sint n) (x.eval a)) :
    (multiplySigned n x y).run a =
      Math.integer n false (x.eval a).toInt (y.eval a).toInt .mul := by
    rw [←mulRule n false false x y a (by intro h;contradiction)]
    simp only [multiplySigned,mulInstruction,Bool.or_false,Bool.false_eq_true,ite_false]
    rw [trapCase (badDivisionLaw x y a),trapCase (badDivisionLaw x y a),
        trapCase (badSignLaw x y a),ite_eq_right (noBarrier short ok _)]
def mid (n : Size) : Bool := decide (16 ≤ n.val ∧ n.val < 31)

def wideProducts (pad : Bool) : Selection where
   attempt hs op x y := match op with
      | .uint n false .mul =>
        if mid n then some (multiplyChecked pad n x y) else none
      | .sint n false .mul =>
        if mid n && known hs (.sint n) x then some (multiplySigned n x y) else none
      | _ => none
   law a hs ok op x y p hit := by
      cases op <;> try contradiction
      case uint n wrap k =>
        cases k <;> cases wrap <;> try contradiction
        dsimp only at hit
        split at hit <;> try contradiction
        cases hit
        exact unsignedWide pad n x y a
      case sint n wrap k =>
        cases k <;> cases wrap <;> try contradiction
        dsimp only at hit
        split at hit <;> try contradiction
        next short =>
           cases hit
           simp only [mid,Bool.and_eq_true,decide_eq_true_eq] at short
           exact signedWide n x y a short.1.2 (verified ok short.2)

def allWidths (pad : Bool) : Selection := (wideProducts pad).orElse (routes pad)

theorem extended (pad : Bool) : Guarantee (target (allWidths pad)) := correctness _
end Path
end Width
end Language
end LedgerVM

end
