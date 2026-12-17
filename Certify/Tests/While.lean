import Certify.Translation.Invariants

/-!
# Regression checks for loop exits and invariant discovery

These are equations about the checker, not examples admitted as source programs.
In particular a missing comparison (`none`) requires an unreachable-path proof.
-/

namespace Certify.Tests.While
open SolidCore.Refinement.Generic Verify.LoopSource.Equiv
open Verify.LoopSource.Equiv.Inv Certify.Translation.Cyclic

private def x := WExpr.arg 0
private def y := WExpr.arg 1
private def z := WExpr.arg 2
private def zero := WExpr.lit 0

private def out (v : WExpr) : Tree :=
  .halt true (wordOBytes v) [(.hash x zero, v)] [⟨[v], wordOBytes v⟩]

-- The same word in the return value, log and a computed slot needs one equality.
example : exitGoals (out x) (out y) = some [.eq x y] := by decide +kernel

example : exitGoals (.halt true [.byteOf x 1] [] []) (.halt true [.byteOf y 0] [] []) =
    none := by decide +kernel

example : exitGoals (.halt true [] [] []) (.halt true (wordOBytes x) [] []) =
    none := by decide +kernel

-- Never zip-truncate a topic, event, or update at an unknown slot.
example : exitGoals (.halt true [] [] [⟨[x, y], []⟩]) (.halt true [] [] [⟨[x], []⟩]) =
    none := by decide +kernel

example : exitGoals (.halt true [] [] [⟨[], []⟩]) (.halt true [] [] []) =
    none := by decide +kernel

example : exitGoals (.halt true [] [(x, z)] []) (.halt true [] [] []) =
    none := by decide +kernel

-- Writes roll back, but a revert's bytes remain visible.
example : exitGoals (.halt false (wordOBytes x) [(x, z)] [])
    (.halt false (wordOBytes y) [] []) = some [.eq x y] := by decide +kernel

-- Swapping aliased writes cannot be justified by comparing unordered sets.
example : exitGoals (.halt true [] [(x, y), (x, z)] []) (.halt true [] [(x, z), (x, y)] []) =
    some [.eq y z, .eq z y] := by decide +kernel

-- A transfer conserves the sum over naturals and ranks by the decreasing word.
example : directions 1 2 [([], .back [x, zero])]
    [([], .back [.bin .sub y (.lit 1), .bin .add z (.lit 1)])] =
    ([.lin z zero x y], [y]) := by decide +kernel

-- A second back-edge that does not decrease rules out the proposal.
example : directions 1 2 [([], .back [x, zero])]
    [([], .back [.bin .sub y (.lit 1), .bin .add z (.lit 1)]), ([], .back [y, z])] =
    ([], []) := by decide +kernel

end Certify.Tests.While
