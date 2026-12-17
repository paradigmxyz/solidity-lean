import VerifiedCompiler.Arithmetic.Products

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

/-! The IR first forms a *saturating* shift distance, then casts it
    to uint8. This differs from truncating the original shift distance.
    For a full word 256 cannot be represented by uint8. -/
def shAmount (n : Size) (x : Signal) : Signal :=
    let k := Signal.literal (Series.w (bits n))
    .binary .band (.literal 255) (.binary .add x
       (.binary .mul (.binary .sub k x) (.binary .lt k x)))

theorem amountValue (n : Size) (lt : bits n < 256) (s : Signal) (a : Input) :
    (shAmount n s).eval a =
       if bits n < (s.eval a).toNat then Series.w (bits n) else s.eval a := by
   have small : (Series.w (bits n)).toNat = bits n := natWord _ (by omega)
   let k := Series.w (bits n)
   let x := s.eval a
   change Evm.and (lowMask 8) (x+(k-x)*Evm.lt k x) = if bits n < x.toNat then k else x
   have val : k.toNat = bits n := small
   rw [ltTest,flagWord,val]
   split
   · rw [show (k-x)*1 = k-x from BitVec.mul_one _,
         BitVec.add_comm,BitVec.sub_add_cancel]
     exact masked (by decide) _ (by rw [val];exact lt)
   rw [show (k-x)*0 = 0 from BitVec.mul_zero,show x+0=x from BitVec.add_zero _]
   apply masked (by decide)
   change x.toNat < 256
   omega

theorem clearHigh (n : Size) (v : Word) (small : v.toNat < modulus n) {k : Nat}
    (saturated : bits n ≤ k) : v >>> k = (0 : Word) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) saturated))

theorem highSigned (n : Size) (v : Word) (small : signed n v) {k : Nat} (saturated : bits n ≤ k) :
    v.sshiftRight k = if v.msb then BitVec.allOnes 256 else 0 := by
    have h := twice n
    cases atSign : v.msb
    · have ge := mt (negBit v).mpr (by rw [atSign];decide)
      have fixed := (signedRange n v).mp small
      have limit := v.isLt
      rw [BitVec.toInt_eq_toNat_cond] at fixed ge
      rw [BitVec.sshiftRight_eq_of_msb_false atSign]
      apply clearHigh n _ _ saturated
      split at ge <;> omega
    · have neg := (negBit v).mp atSign
      have valid := (signedRange n v).mp small
      have bound := v.isLt
      rw [BitVec.toInt_eq_toNat_cond] at valid neg
      have tiny : (~~~v).toNat < modulus n := by
         rw [BitVec.toNat_not];split at neg <;> omega
      rw [BitVec.sshiftRight_eq_of_msb_true atSign,clearHigh _ _ tiny saturated]
      rfl

theorem erased (n : Size) (v : Word) {k : Nat} (saturated : bits n ≤ k) :
    (v <<< k).setWidth (bits n) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
       Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (bitsFit n).1)]
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 saturated) (Nat.dvd_mul_left _ _)

def onType (signed : Bool) (n : Size) :=
   if signed then ScalarType.sint n else ScalarType.uint n

def rightOp (signed : Bool) := if signed then Shift.arith else Shift.logical

theorem sameLow (sg : Bool) (n : Size) {x y : Word}
    (h : x.setWidth (bits n) = y.setWidth (bits n)) :
    tidy (onType sg n) x = tidy (onType sg n) y := by
    cases sg
    · have p := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth] at p
      change clipped n x = clipped n y
      rw [clipped,clipped,modulus,p]
    change castInt n x = castInt n y
    rw [castInt,castInt,sextWidth,sextWidth,h]

theorem sameRight (sg : Bool) (n : Size) (x : Word)
    (ok : canonical (onType sg n) x) (u v : Word)
    (lu : bits n ≤ u.toNat) (lv : bits n ≤ v.toNat) :
    (rightOp sg).run x u = (rightOp sg).run x v := by
   cases sg
   · simp only [rightOp, Bool.false_eq_true,ite_false,capped,clearHigh _ _ (show x.toNat < modulus n from ok) lu,
        clearHigh _ _ (show x.toNat < modulus n from ok) lv]
   simp only [rightOp,ite_true,capped,highSigned _ _ (show signed n x from ok) lu,
       highSigned _ _ (show signed n x from ok) lv]

def direction (sg right : Bool) := if right then rightOp sg else Shift.left

theorem saturating (sg right : Bool) (n : Size) (a : Input) (x y : Signal)
   (lt : bits n < 256) (has : canonical (onType sg n) (x.eval a)) :
   tidy (onType sg n) ((direction sg right).run (x.eval a) ((shAmount n y).eval a)) =
   tidy (onType sg n) ((direction sg right).run (x.eval a) (y.eval a)) := by
   rw [amountValue n lt]
   split
   next long =>
     have t : bits n ≤ (Series.w (bits n)).toNat := by
       rw [natWord _ (by omega)]
       exact Nat.le_refl _
     cases right
     · apply sameLow
       simp only [direction,Bool.false_eq_true,ite_false,capped,erased n _ t,erased n _ (Nat.le_of_lt long)]
     rw [direction,ite_eq_left rfl,sameRight sg n _ has _ _ t (Nat.le_of_lt long)]
   rfl
def narrowShift (cleanRight sg right : Bool) (n : Size) (x y : Signal) :=
   let v := compactShift x (shAmount n y) (direction sg right)
   if cleanRight || sg || !right then cleaned (onType sg n) v else v

theorem rightSmall (n : Size) (x y : Word) (h : canonical (.uint n) x) :
   tidy (.uint n) (Shift.logical.run x y) = Shift.logical.run x y := by
   apply fixed
   simp only [canonical,capped,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
   exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

theorem shifted (a : Input) (pad sg right : Bool) (n : Size) (x y : Signal)
    (lt : bits n < 256) (ok : canonical (onType sg n) (x.eval a)) :
   (narrowShift pad sg right n x y).eval a =
    tidy (onType sg n) ((direction sg right).run (x.eval a) (y.eval a)) := by
   rw [←saturating sg right n a x y lt ok]
   unfold narrowShift
   split
   · rw [narrowedSignal,shiftedSignal]
   next h =>
     have noSign : sg = false := by cases sg <;> simp_all
     have isRight : right = true := by cases right <;> simp_all
     subst sg;subst right
     rw [shiftedSignal]
     exact (rightSmall n _ _ ok).symm

def smallShift (pad sg right : Bool) (hs : List Shape) (n : Size) (x y : Signal) :=
   if bits n < 256 && known hs (onType sg n) x then
       some (Instruction.done (narrowShift pad sg right n x y)) else none

theorem smallShiftLaw (pad sg right : Bool) {a : Input} {hs : List Shape}
   (safe : Admitted a hs) (n : Size) (x y : Signal) (p : Instruction)
   (ok : smallShift pad sg right hs n x y = some p) :
   p.run a = TwoOp.run (x.eval a) (y.eval a) (.shift (onType sg n) (direction sg right)) := by
   unfold smallShift at ok
   split at ok
   next hit =>
     cases ok
     simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
     exact congrArg Except.ok (shifted a _ _ _ _ _ _ hit.1 (verified safe hit.2))
   contradiction

def shiftOptions (pad : Bool) : Selection where
   attempt hs op x y :=
     match op with
     | .shift (.uint n) .left => smallShift pad false false hs n x y
     | .shift (.uint n) .logical => smallShift pad false true hs n x y
     | .shift (.sint n) .left => smallShift pad true false hs n x y
     | .shift (.sint n) .arith => smallShift pad true true hs n x y
     | _ => none
   law a hs ok op x y p hit := by
      cases op <;> try contradiction
      case shift t mode =>
        cases t <;> cases mode <;> try contradiction
        · exact smallShiftLaw pad false false ok _ x y p hit
        · exact smallShiftLaw pad false true ok _ x y p hit
        · exact smallShiftLaw pad true false ok _ x y p hit
        · exact smallShiftLaw pad true true ok _ x y p hit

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

/-! Bitwise operations commute with sign extension and with
    zero extension. Masking both inputs of equality is justified
    only when both words have the same canonical representation. -/
inductive BitOp where
    | band | bor | bxor
    deriving Repr

def BitOp.raw : BitOp → UIntOp
    | .band => .band
    | .bor => .bor
    | .bxor => .bxor

def BitOp.operate (x y : Word) : BitOp → Word
    | .band => x &&& y
    | .bor => x ||| y
    | .bxor => x ^^^ y

theorem castBack (n : Size) (v : Word) :
    clipped n v = (v.setWidth (bits n)).setWidth 256 := by
   apply BitVec.eq_of_toNat_eq
   rw [fillL,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
       Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos (bits n))) (fits n))]
   rfl

theorem commute (k : BitOp) (sg : Bool) (n : Size) (x y : Word) :
    tidy (onType sg n) (k.operate x y) =
      k.operate (tidy (onType sg n) x) (tidy (onType sg n) y) := by
   cases sg <;> cases k <;>
     simp only [onType,BitOp.operate,tidy,ite_true,Bool.false_eq_true,ite_false,castInt,
       sextWidth,castBack,BitVec.setWidth_and,BitVec.setWidth_or,BitVec.setWidth_xor,
       BitVec.signExtend_and,BitVec.signExtend_or,BitVec.signExtend_xor]

theorem projected (sg : Bool) (n : Size) (x : Word) :
    tidy (onType sg n) (clipped n x) = tidy (onType sg n) x := by
    apply sameLow
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,fillL,modulus,Nat.mod_mod,BitVec.toNat_setWidth]

def toBits (pad : Bool) (n : Size) (x : Signal) :=
    if pad then cleaned (.uint n) x else x

theorem unpadKnown (a : Input) (sg pad : Bool) (n : Size) (x : Signal)
    (good : canonical (onType sg n) (x.eval a)) :
    tidy (onType sg n) ((toBits pad n x).eval a) = x.eval a := by
   rw [toBits];split
   · rw [narrowedSignal,tidy,projected,fixed good]
   exact fixed good

theorem compactInjective (sg : Bool) (n : Size) {x y : Word}
    (a : canonical (onType sg n) x) (b : canonical (onType sg n) y) :
    clipped n x = clipped n y ↔ x = y := by
   constructor
   · intro eq
     have pin := congrArg (tidy (onType sg n)) eq
     rw [projected,projected,fixed a,fixed b] at pin
     exact pin
   intro eq;rw [eq]

def bitStep (pad sg : Bool) (n : Size) (k : BitOp) (x y : Signal) :=
    Instruction.done (cleaned (onType sg n)
       (k.raw.lower (toBits (pad && sg) n x) (toBits (pad && sg) n y)))

theorem bitLaw (pad sg : Bool) (a : Input) (n : Size) (k : BitOp) (x y : Signal)
    (u : canonical (onType sg n) (x.eval a)) (v : canonical (onType sg n) (y.eval a)) :
    (bitStep pad sg n k x y).run a =
      TwoOp.run (x.eval a) (y.eval a) (.word k.raw) := by
   rw [bitStep,Instruction.run,narrowedSignal,UIntOp.lowered]
   have eq (u v : Word) : k.raw.result u v = k.operate u v := by cases k <;> rfl
   rw [eq,commute,unpadKnown a _ _ _ _ u,unpadKnown a _ _ _ _ v]
   cases k <;> rfl

def compareLow (pair : Bool) (n : Size) (x y : Signal) : Signal :=
   if pair then .binary .eq (cleaned (.uint n) x) (cleaned (.uint n) y)
   else .unary .isZero (cleaned (.uint n) (.binary .bxor x y))

theorem lowComparison (pair sg : Bool) (n : Size) (x y : Signal) (a : Input)
    (u : canonical (onType sg n) (x.eval a)) (v : canonical (onType sg n) (y.eval a)) :
    (compareLow pair n x y).eval a = flagWord (x.eval a = y.eval a) := by
   have same := compactInjective sg n u v
   rw [compareLow];split
   · rw [Signal.eval,narrowedSignal,narrowedSignal]
     change Evm.eq (clipped _ _) (clipped _ _) = _
     rw [eqTest]
     exact flagCongr same
   rw [Signal.eval,narrowedSignal]
   have eq : clipped n ((x.eval a) ^^^ (y.eval a)) =
          (clipped n (x.eval a)) ^^^ (clipped n (y.eval a)) :=
        commute .bxor false n _ _
   change Evm.iszero (clipped n ((x.eval a) ^^^ (y.eval a))) = _
   rw [eq]
   change Evm.iszero (Evm.xor _ _) = _
   rw [eqXor,eqTest]
   exact flagCongr same

def bitsCode (pad sg : Bool) (n : Size) (x y : Signal) : UIntOp → Option Instruction
   | .band => some (bitStep pad sg n .band x y)
   | .bor => some (bitStep pad sg n .bor x y)
   | .bxor => some (bitStep pad sg n .bxor x y)
   | .eq => some (.done (compareLow pad n x y))
   | .ne => some (.done (compareLow pad n x y).no)
   | _ => none

theorem bitsProof (a : Input) (pad sg : Bool) (n : Size) (x y : Signal)
    (u : canonical (onType sg n) (x.eval a)) (v : canonical (onType sg n) (y.eval a))
    (k : UIntOp) (p : Instruction) (hit : bitsCode pad sg n x y k = some p) :
     p.run a = TwoOp.run (x.eval a) (y.eval a) (.word k) := by
   cases k <;> try contradiction
   case band => cases hit;exact bitLaw pad sg a n .band x y u v
   case bor => cases hit;exact bitLaw pad sg a n .bor x y u v
   case bxor => cases hit;exact bitLaw pad sg a n .bxor x y u v
   case eq =>
      cases hit; exact congrArg Except.ok (lowComparison pad sg n x y a u v)
   case ne =>
      cases hit
      rw [Instruction.run,Signal.negative,lowComparison pad sg n x y a u v]
      apply congrArg Except.ok
      apply flagCongr
      rw [flagWord];split
      next eq => exact iff_of_false (by decide) (fun ne => ne eq)
      next ne => exact iff_of_true rfl ne

def hint (hs : List Shape) (x : Signal) : Option (Bool × Size) := do
    let h ← hs.find? fun h => decide (h.x = x)
    match h.ty with
    | .sint n => return (true,n)
    | .uint n => return (false,n)
    | _ => none

def bothKnown (hs : List Shape) (sg : Bool) (n : Size) (x y : Signal) :=
    known hs (onType sg n) x && known hs (onType sg n) y

def bitOptions (pad : Bool) : Selection where
   attempt hs op x y := match op with
     | .word k => do
         let (sg,n) ← hint hs x
         guard (bothKnown hs sg n x y)
         bitsCode pad sg n x y k
     | _ => none
   law a hs ok op x y p hit := by
      cases op <;> try contradiction
      case word k =>
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard,bothKnown] at hit
        obtain ⟨⟨sg,n⟩,_,_,facts,h⟩ := hit
        dsimp only at facts h
        by_cases good : (known hs (onType sg n) x && known hs (onType sg n) y) = true
        · obtain ⟨u,v⟩ := (Bool.and_eq_true _ _).mp good
          exact bitsProof a pad sg n x y (verified ok u) (verified ok v) k _ h
        simp only [good] at facts
        contradiction

def routes (pad : Bool) := (numeric pad).orElse ((shiftOptions pad).orElse (bitOptions pad))

def pipeline (pad : Bool) := target (routes pad)
theorem routeLaw (pad : Bool) : Guarantee (pipeline pad) := correctness _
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

/-! Restrict opportunistic operand reordering to commutative word
    operators. Argument indices are hints, not semantic assumptions. -/

def symmetric : Binary → Bool
   | .eq | .band | .bor | .bxor => true
   | _ => false

theorem permutes {k : Binary} (ok : symmetric k = true) (x y : Word) :
    k.apply x y = k.apply y x := by
    cases k <;> try contradiction
    case eq =>
      rw [Binary.apply,eqTest,eqTest];exact flagCongr eq_comm
    case band => exact BitVec.and_comm x y
    case bor => exact BitVec.or_comm x y
    case bxor => exact BitVec.xor_comm x y

def refIndex : Signal → Option Nat
   | .arg i => some i.val
   | .binary _ (.literal _) (.arg i) => some i.val
   | .binary _ (.arg i) (.literal _) => some i.val
   | _ => none

def reversed (x y : Signal) :=
    match refIndex x, refIndex y with
    | some i,some j => decide (j < i)
    | _,_ => false

theorem repeated (k : Word) (x : Word) (ok : k.toNat < 32) :
    Evm.signextend k (Evm.signextend k x) = Evm.signextend k x := by
   let n : Size := ⟨k.toNat,ok⟩
   have eq : Series.w n.val = k := by
      change BitVec.ofNat 256 (BitVec.toNat k) = k
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
   rw [←eq,signedCanonical]
   exact (signedRange n _).mpr (castRange n _)

def collapse (k : Word) (x : Signal) : Signal :=
    match x with
    | .binary .signextend (.literal j) _ =>
       if k = j ∧ k.toNat < 32 then x else .binary .signextend (.literal k) x
    | _ => .binary .signextend (.literal k) x

theorem collapseLaw (k : Word) (x : Signal) (a : Input) :
    (collapse k x).eval a = Evm.signextend k (x.eval a) := by
   unfold collapse;split
   next j v =>
      split
      next p => obtain ⟨rfl,ok⟩ := p;exact (repeated _ _ ok).symm
      rfl
   rfl

def arrange (op : Binary) (x y : Signal) :=
   if symmetric op && reversed x y then Signal.binary op y x
   else match op,x with
   | .signextend,.literal k => collapse k y
   | _,_ => .binary op x y

theorem arrangeLaw (op : Binary) (x y : Signal) (a : Input) :
   (arrange op x y).eval a = op.apply (x.eval a) (y.eval a) := by
   unfold arrange
   split
   next ok => exact permutes (Bool.and_eq_true _ _ |>.mp ok).1 _ _
   split
   · exact collapseLaw _ _ _
   rfl

def arranged : Signal → Signal
   | .unary op v => .unary op (arranged v)
   | .binary op x y => arrange op (arranged x) (arranged y)
   | .triple op x y z => .triple op (arranged x) (arranged y) (arranged z)
   | x => x

theorem orderLaw (a : Input) (x : Signal) : (arranged x).eval a = x.eval a := by
    induction x
    case unary op x ih => rw [arranged,Signal.eval,ih];rfl
    case binary k x y ix iy => rw [arranged,arrangeLaw,ix,iy];rfl
    case triple k x y z ix iy iz => rw [arranged,Signal.eval,ix,iy,iz];rfl
    all_goals rfl

def orderedExit : Harvest.Exit → Harvest.Exit
   | .refuse => .refuse
   | .give xs => .give (xs.map arranged)
   | .panic x => .panic (arranged x)

def orderTree : Tree → Tree
   | .halt x => .halt (orderedExit x)
   | .ask t y n => .ask (arranged t) (orderTree y) (orderTree n)

theorem orderTreeLaw (a : Input) (t : Tree) : (orderTree t).eval a = t.eval a := by
   induction t
   case halt x =>
     cases x <;> simp only [orderTree,orderedExit,Tree.eval,Harvest.Exit.outcome,
             List.map_map,Function.comp_def,orderLaw]
   case ask t y n l r => rw [orderTree,Tree.eval,orderLaw,l,r];rfl

def sortedRewrite : Rewrite := lite.thenDo ⟨orderTree,orderTreeLaw⟩

def established (hs : List Shape) (budget : Nat) (s t : Tree) : Bool :=
   agrees budget (sortedRewrite.transform s) (((preprocess hs).thenDo sortedRewrite).transform t)

theorem orderCert (p : Selection) {m : Image} {slots : Layout} {steps depth : Nat}
    {hints : List Shape} {x y : Tree}
    (src : sourceTree (target p) m.source slots = some x)
    (trace : nativeTree m slots steps = some y)
    (equal : established hints depth x y = true) :
    Preserves sourceModel m := joined _ sortedRewrite ((preprocess hints).thenDo sortedRewrite) src trace equal
end Path
end Width
end Language
end LedgerVM

end
