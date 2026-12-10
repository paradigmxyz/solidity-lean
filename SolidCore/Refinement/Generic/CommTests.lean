import SolidCore.Refinement.Generic.CanonCmp

/-!
# Commutative operands: kernel checks of `Tree.agree`

The trees of `setWord(uint256)` of lane 275's exercise `YulMap` (results/275-runs/ex2), the
source's from `sstore(word.slot, xor(v, shl(8, and(v, 0xff))))` and solar's MIR with `xor`'s
operands swapped: the canonical forms differ, and `Tree.agree` accepts them once commutative
operands are in one order. A non-commutative operation with its operands swapped stays apart.
-/

namespace SolidCore.Refinement.Generic

/-- The source's word: `xor(v, shl(8, and(v, 0xff)))`. -/
def commSrcWord : WExpr := .bin .xor (.arg 0) (.bin .shl (.lit 8) (.bin .and (.arg 0) (.lit 255)))

/-- Solar's MIR's word: the same with `xor`'s operands swapped. -/
def commMirWord : WExpr := .bin .xor (.bin .shl (.lit 8) (.bin .and (.arg 0) (.lit 255))) (.arg 0)

def commSrc : Tree := .halt true [] [(.lit 1, commSrcWord)] []
def commMir : Tree := .halt true [] [(.lit 1, commMirWord)] []

/-- The canonical forms alone differ. -/
theorem comm_canon_differs : commSrc.canon.beq commMir.canon = false := by decide +kernel

/-- The forms with commutative operands in one order agree. -/
theorem comm_agree : Tree.agree commSrc commMir = true := by decide +kernel

/-- `sub` is not commutative: its swapped operands do not agree. -/
theorem sub_swapped_apart :
    Tree.agree (.halt true [] [(.lit 1, .bin .sub (.arg 0) (.arg 1))] [])
      (.halt true [] [(.lit 1, .bin .sub (.arg 1) (.arg 0))] []) = false := by decide +kernel

/-- So the two trees give every call the same result. -/
theorem comm_eval (ρ : Val) : commSrc.eval ρ = commMir.eval ρ := Tree.eval_of_agree comm_agree ρ

/-- info: 'SolidCore.Refinement.Generic.comm_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms comm_eval

end SolidCore.Refinement.Generic
