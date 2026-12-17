import VerifiedCompiler.Control.Check

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Flow
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

/-! Within an explicit unsigned cap, all alternatives are known.
Use the final alternative without a residual impossible branch. -/
def listed (x : Signal) (t : Tree) : Nat → Tree
   | 0 => assumeBit x 0 t
   | n+1 => .ask (.binary .eq (.literal (Series.w (n+1))) x)
        (assumeBit x (Series.w (n+1)) t) (listed x t n)

theorem listedLaw (a : Input) (x : Signal) (t : Tree) (n : Nat)
    (small : (x.eval a).toNat ≤ n) : (listed x t n).eval a = t.eval a := by
  induction n with
  | zero => exact assumed _ _ _ _ (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero small))
  | succ n prev =>
      simp only [listed,Tree.eval,Signal.eval,Binary.apply,eqTest,flagWord]
      by_cases eq : Series.w (n+1) = x.eval a
      · simp only [ite_eq_left eq]
        exact assumed _ _ _ _ eq.symm
      simp only [ite_eq_right eq]
      apply prev
      have ne : (x.eval a).toNat ≠ n+1 := by
          intro h
          apply eq
          simp only [Series.w,←h,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      omega

def exactTest (t : Signal) (yes no : Tree) : Tree :=
   match t with
   | .binary .lt x (.literal k) =>
       .ask t (if k.toNat < 9 then listed x yes (k.toNat-1) else yes) no
   | _ => .ask t yes no

theorem exactLaw (a : Input) (t : Signal) (yes no : Tree) :
    (exactTest t yes no).eval a = (Tree.ask t yes no).eval a := by
  unfold exactTest
  split
  next x k =>
     rw [Tree.eval,Tree.eval]
     split
     · rfl
     next nz =>
        split
        · change Evm.lt (x.eval a) k ≠ 0 at nz
          rw [ltTest,flagWord] at nz
          split at nz
          next cond => exact listedLaw _ _ _ _ (by omega)
          contradiction
        rfl
  rfl

def exactTests : Tree → Tree
  | .ask t yes no => exactTest t (exactTests yes) (exactTests no)
  | .halt v => .halt v

def finiteChoices : Rewrite where
   transform := exactTests
   law a t := by induction t <;> simp_all only [exactTests,exactLaw,Tree.eval]

def covered (hints : List Shape) (small : Bool) : Adjustment :=
    let post := ((lastPass hints).thenDo compacted).thenDo guarded
    prefixCut (installPass hints)
      (if small then post.thenDo finiteChoices else post)

end Flow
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
namespace Flow
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

def polar (t : Signal) (yes no : Tree) : Tree :=
   match t with
   | .unary .isZero x => .ask x no yes
   | other => .ask other yes no

theorem polarLaw (a : Input) (t : Signal) (yes no : Tree) :
    (polar t yes no).eval a = (Tree.ask t yes no).eval a := by
   unfold polar
   split
   next x =>
     simp only [Tree.eval,Signal.eval,Unary.apply,zeroTest,flagWord]
     by_cases h : x.eval a = 0 <;> simp [h]
   rfl

def polarized : Tree → Tree
  | .ask t yes no => polar t (polarized yes) (polarized no)
  | .halt v => .halt v

def normal : Rewrite where
   transform := polarized
   law a t := by induction t <;> simp_all only [polarized,polarLaw,Tree.eval]

def optimized (hints : List Shape) (small : Bool) : Adjustment :=
    let post := ((lastPass hints).thenDo compacted).thenDo guarded
    prefixCut (installPass hints)
      (if small then (post.thenDo normal).thenDo finiteChoices else post)

end Flow
end Language
end LedgerVM

end
