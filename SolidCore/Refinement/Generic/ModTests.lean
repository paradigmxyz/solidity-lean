import SolidCore.Refinement.Generic.CanonCmp
import SolidCore.Refinement.Generic.MirRun

/-!
# `mod` in the generic stage: kernel checks of `Tree.agree` and the MIR run

The source's tree of UnsafeMath.divRoundingUp's `z := add(div(x, y), gt(mod(x, y), 0))`, as the
Yul erasure gives it, agrees with the same word from solar's MIR. Refusing controls: the same tree
with `mod` replaced by `div`, `mod`'s operands swapped (not commutative), and `mod` by a divisor
other than the source's stay apart, so a MIR `mod` whose source erases to something else is
refused. `mod` by 0 is 0 at every valuation, as the EVM's MOD is (`mod_toNat_eval`).
-/

namespace SolidCore.Refinement.Generic

/-- `add(div(x, y), gt(mod(x, y), 0))` over the call's arguments `x` and `y`. -/
def divUpWord (m : BinOp) (a b : WExpr) : WExpr :=
  .bin .add (.bin .div (.arg 0) (.arg 1)) (.bin .gt (.bin m a b) (.lit 0))

def divUp (m : BinOp) (a b : WExpr) : Tree := .halt true [] [(.lit 1, divUpWord m a b)] []

/-- The source's tree and the MIR's agree. -/
theorem modUp_agree : Tree.agree (divUp .mod (.arg 0) (.arg 1)) (divUp .mod (.arg 0) (.arg 1)) = true := by
  decide +kernel

/-- Solar's MIR spells `gt(mod(x, y), 0)` as `iszero(eq(mod(x, y), 0))` (the first certify run of
divRoundingUp): the two agree. -/
def divUpMir : Tree :=
  .halt true [] [(.lit 1, .bin .add (.bin .div (.arg 0) (.arg 1))
    (.un .iszero (.bin .eq (.bin .mod (.arg 0) (.arg 1)) (.lit 0))))] []

theorem modUp_mir_agree : Tree.agree (divUp .mod (.arg 0) (.arg 1)) divUpMir = true := by
  decide +kernel

/-- The MIR spelling with `iszero(eq(·, 1))` is not `gt(·, 0)`: it stays apart. -/
theorem modUp_eq_one_apart :
    Tree.agree (divUp .mod (.arg 0) (.arg 1))
      (.halt true [] [(.lit 1, .bin .add (.bin .div (.arg 0) (.arg 1))
        (.un .iszero (.bin .eq (.bin .mod (.arg 0) (.arg 1)) (.lit 1))))] []) = false := by
  decide +kernel

/-- A MIR `div` where the source has `mod` is refused. -/
theorem mod_as_div_apart :
    Tree.agree (divUp .mod (.arg 0) (.arg 1)) (divUp .div (.arg 0) (.arg 1)) = false := by
  decide +kernel

/-- `mod` is not commutative: its swapped operands do not agree. -/
theorem mod_swapped_apart :
    Tree.agree (divUp .mod (.arg 0) (.arg 1)) (divUp .mod (.arg 1) (.arg 0)) = false := by
  decide +kernel

/-- A MIR `mod` by another divisor is refused. -/
theorem mod_other_divisor_apart :
    Tree.agree (divUp .mod (.arg 0) (.arg 1)) (divUp .mod (.arg 0) (.lit 7)) = false := by
  decide +kernel

/-- `mod` by 0 is 0 at every valuation. -/
theorem mod_zero_eval (ρ : Val) (a : WExpr) : (WExpr.bin .mod a (.lit 0)).eval ρ = 0 := by
  simp [WExpr.eval, BinOp.eval]

/-- info: 'SolidCore.Refinement.Generic.mod_toNat_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mod_toNat_eval

/-- info: 'SolidCore.Refinement.Generic.mod_zero_eval' depends on axioms: [propext] -/
#guard_msgs in #print axioms mod_zero_eval

end SolidCore.Refinement.Generic
