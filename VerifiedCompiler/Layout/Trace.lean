import VerifiedCompiler.Layout.Read

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
open WordVM Width
namespace Packing

/-! A checked elaboration cut remains available to the same raw
bytecode validator and counterexample engine. For every native verdict
the conclusion still names the logical source, prior to slot merging. -/

def expanded (s : Bytes) := Item.toWidth <$> ingest s

def lowered := Width.lowered expanded

theorem transfer :
   (language lowered).read = source.read := by
    rw [lowered,Width.reads]
    funext s
    simp only [Front.read,Width.source,expanded,source,Functor.map,
       Option.map_map,Function.comp_def,Item.equivalent]

theorem negative {m e want got limit}
    (bad : conflict lowered m e want got limit = true) :
    Loss source.read m e want got := by
    rw [←transfer]
    exact refuted bad

theorem positive {m n j} (yes : assess lowered m n j = true) :
    Preserves source.read m := by
    rw [←transfer]
    exact correctOffer yes

def trial (op : Path.Selection) (left right : Rewrite) (m : Image)
    (slots : Layout) (n depth : Nat) :=
    match sourceTree (optimize op) m.source slots,nativeTree m slots n with
    | some x,some y => agrees depth (left.transform x) (right.transform y)
    | _,_ => false

theorem resolved {op l r m slots n depth} (h : trial op l r m slots n depth = true) :
    Preserves source.read m := by
    unfold trial at h
    split at h
    next a b front back => exact joined _ l r front back h
    contradiction

theorem strict {op l r m slots n depth expected}
   (pin : Sealed.identical expected m = true) (h : trial op l r m slots n depth = true) :
   m = expected ∧ Preserves source.read expected := by
   cases Sealed.exactBytes.mp pin
   exact ⟨rfl,resolved h⟩

theorem noCredit {m e want got} (bad : Loss source.read m e want got)
   (op l r slots n depth newInit newBudget) :
   trial op l r ⟨m.source,⟨newInit,m.target.code⟩,newBudget⟩ slots n depth = false := by
   cases h : trial op l r ⟨m.source,⟨newInit,m.target.code⟩,newBudget⟩ slots n depth
   · rfl
   exact False.elim (Language.disjoint bad (other:=⟨m.source,⟨newInit,m.target.code⟩,newBudget⟩)
       rfl (resolved h) rfl)

/-! Verify an exact deployment produced from the declaration, not
merely some graph that agrees with a list of example calls. -/
def emits (m : Image) : Bool :=
   match baseline small m.source with
   | some built => Sealed.identical built m
   | none => false

def Issued (m : Image) :=
   (∃ c, read m.source = some c ∧ Clean c.fields ∧
     (table c.fields).Nodup ∧ source.read m.source = some c.logical) ∧
   Domain small m.source ∧ baseline small m.source = some m ∧ Preserves source.read m

def layoutChecked (m : Image) := (read m.source).isSome && emits m

theorem producer {m : Image} (passed : layoutChecked m = true) : Issued m := by
   obtain ⟨literal,out⟩ := (Bool.and_eq_true _ _).mp passed
   obtain ⟨f,parsed⟩ := Option.isSome_iff_exists.mp literal
   obtain ⟨clean,distinct,_⟩ := checkedLayout parsed
   unfold emits at out
   split at out
   next x run =>
      cases Sealed.exactBytes.mp out
      obtain ⟨enough,_,proved⟩ := issued small run
      exact ⟨⟨f,parsed,clean,distinct,by simp [Front.read,source,ingest,parsed,Item.meaning]⟩,
         enough,run,proved⟩
   contradiction

theorem supplied {m : Image} (cert : layoutChecked m = true) (fuel depth : Nat) :
    Language.compile small m.source fuel depth [] = some m ∧ Preserves source.read m :=
    fromBaseline small (producer cert).2.2.1 rfl

def Bound (expected sent : Image) (op : Path.Selection) (l r : Rewrite) (slots : Layout) (n j : Nat) :=
   Sealed.identical expected sent && trial op l r sent slots n j

theorem binding {expected sent op l r slots n j} (ok : Bound expected sent op l r slots n j = true) :
    sent = expected ∧ Preserves source.read expected :=
   strict ((Bool.and_eq_true _ _).mp ok).1 ((Bool.and_eq_true _ _).mp ok).2

end Packing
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
open WordVM Width
namespace Packing

/-! A storage extraction can be written as BYTE or as a pair of
unequal shifts. Prove their common form without assuming the
unused bits are zero. -/

theorem keepMask (n : Nat) (fit : n ≤ 256) (i : Nat) :
    (lowMask n).getLsbD i = decide (i < n) := by
    rw [←BitVec.testBit_toNat,maskWidth fit,Nat.testBit_two_pow_sub_one]

theorem rightValue (w : Word) (n : Nat) (h : n < 256) :
    Evm.shr (Series.w n) w = w >>> n := by
   have x : (Series.w n).toNat = n := natWord _ (by omega)
   have y : (Series.w n).ult 256 = true :=
      BitVec.ult_iff_toNat_lt.mpr (show (Series.w n).toNat < 256 from x.symm ▸ h)
   rw [Evm.shr,y]
   change w >>> (Series.w n).toNat = _
   rw [x]

theorem pairShift (k j x : Word) (h : k.toNat < 256) (low : j.toNat ≤ k.toNat) :
   Evm.shr k (Evm.shl j x) =
     Evm.and (lowMask (256-k.toNat)) (Evm.shr (Series.w (k.toNat-j.toNat)) x) := by
   have a : k.ult 256 = true := BitVec.ult_iff_toNat_lt.mpr h
   have b : j.ult 256 = true :=
       BitVec.ult_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt low h)
   rw [rightValue _ _ (by omega),Evm.shr,Evm.shl,a,b]
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   change ((x <<< j.toNat) >>> k.toNat).getLsbD i = _
   rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,Evm.and,
       BitVec.getLsbD_and,keepMask _ (by omega),BitVec.getLsbD_ushiftRight,
       decide_eq_false (show ¬ k.toNat+i < j.toNat by omega),
       show k.toNat+i-j.toNat = k.toNat-j.toNat+i by omega]
   simp only [show k.toNat+i < 256 ↔ i < 256-k.toNat by omega,Bool.not_false,Bool.and_true]

theorem byteRead (k x : Word) (h : k.toNat < 32) :
   Evm.byte k x = Evm.and (lowMask 8) (Evm.shr (Series.w ((31-k.toNat)*8)) x) := by
   have a : k.ult 32 = true := BitVec.ult_iff_toNat_lt.mpr h
   have b : ((31-k)*8).toNat = (31-k.toNat)*8 := by
      rw [BitVec.toNat_mul,BitVec.toNat_sub_of_le, Nat.mod_eq_of_lt]
      · rfl
      · change (31-k.toNat)*8 < 2^256
        omega
      · exact BitVec.le_def.mpr (show k.toNat ≤ 31 by omega)
   rw [Evm.byte,a,rightValue _ _ (by omega)]
   change (x >>> ((31-k)*8 : Word).toNat) &&& 255 = (lowMask 8) &&& _
   rw [b,BitVec.and_comm];rfl

theorem leftForget (k m x : Word) (h : k.toNat < 256)
    (ok : m &&& lowMask (256-k.toNat) = lowMask (256-k.toNat)) :
    Evm.shl k (Evm.and m x) = Evm.shl k x := by
   have a : k.ult 256 = true := BitVec.ult_iff_toNat_lt.mpr h
   rw [Evm.and,Evm.shl,Evm.shl,a]
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   change ((m &&& x) <<< k.toNat).getLsbD i = (x <<< k.toNat).getLsbD i
   rw [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and]
   have mb := congrArg (fun w : Word => w.getLsbD (i-k.toNat)) ok
   simp only [BitVec.getLsbD_and,keepMask (256-k.toNat) (by omega),
     decide_eq_true (show i-k.toNat < 256-k.toNat by omega), Bool.and_true] at mb
   rw [mb,Bool.true_and]

def peel (op : Binary) (u v : Signal) : Signal :=
   match op,u,v with
   | .byte,.literal k,x =>
     if k.toNat < 32 then
        .binary .band (.literal (lowMask 8)) (.binary .shr (.literal (Series.w ((31-k.toNat)*8))) x)
     else .binary op u v
   | .shr,.literal k,.binary .shl (.literal j) x =>
     if k.toNat < 256 ∧ j.toNat < k.toNat then
        .binary .band (.literal (lowMask (256-k.toNat)))
           (.binary .shr (.literal (Series.w (k.toNat-j.toNat))) x)
     else .binary op u v
   | .shl,.literal k,.binary .band (.literal m) x =>
     if k.toNat < 256 ∧ m &&& lowMask (256-k.toNat) = lowMask (256-k.toNat) then
        .binary .shl (.literal k) x else .binary op u v
   | _,_,_ => .binary op u v

theorem peelLaw (op : Binary) (u v : Signal) (a : Input) :
    (peel op u v).eval a = op.apply (u.eval a) (v.eval a) := by
   unfold peel
   split
   next _ k =>
     split
     next h => exact (byteRead k (v.eval a) h).symm
     rfl
   next k j x =>
     split
     next h => exact (pairShift k j (x.eval a) h.1 (Nat.le_of_lt h.2)).symm
     rfl
   next k m x =>
     split
     next h => exact (leftForget k m (x.eval a) h.1 h.2).symm
     rfl
   rfl

def slices := Path.RewriteBinary.lift ⟨peel,peelLaw⟩

end Packing
end Language
end LedgerVM

end
