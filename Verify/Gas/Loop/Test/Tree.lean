import Verify.Gas.Loop.Tree
import Verify.Gas.Loop.Test.Bump

/-!
# The loop tree on bump, and the tree's gas for loops in sequence and nested

* `resources_tree`: bump's final EVM IR resources through the tree route, the tree
  `seq (leaf 2) (loop (iters call) (leaf 2) 3)` of the generated bridge at the call's own limit; its gas is
  the per-call `iters call * 1414400 + 3536012` (`tree_gas`).
* `gas_seq`, `gas_nested`: the tree's gas for two loops in sequence and for a loop nested in a loop,
  by evaluation; the inner loop's `K' * pi' + ex'` sits inside the outer per-iteration gas.
* `fit_nested`: a call's bounds below the largest ones fit when the largest fit.
-/

namespace Verify.Gas.Loop.Test.Tree

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Generic Verify.Gas.FixedFuel
open Verify.Gas.Loop
open Verify.Gas.Loop.Test.Bump (iters per_iter exit_eq)

/-- Bump's tree at a call: two entry blocks, the call's own count of two-block iterations, three to
leave. -/
def tree (call : Call) : LTree := .seq (.leaf 2) (.loop (iters call) (.leaf 2) 3)

theorem tree_gas (call : Call) :
    (tree call).gas (blockCost Gen.Counter.cert) + EthLib.Execution.Evm.memoryGasCost Gen.Counter.cert.top =
      callGas 1414400 3536012 (iters call) := by
  rw [tree, gasBoundL_single, per_iter, exit_eq]; rfl

/-- **Bump's resources through the tree**, at the call's own gas. -/
theorem resources_tree :
    Shapes.Resources (evmirSem Shapes.oracle) SolarTV.Export.Counter.evm7 Gen.Counter.code
      (fun call => Gen.Counter.Valid (iters call) call ∧ callGas 1414400 3536012 (iters call) < 2 ^ 64)
      (fun call => callGas 1414400 3536012 (iters call)) := by
  have h := resources_of_tree (t := tree)
    (Valid := fun call => Gen.Counter.Valid (iters call) call ∧
      callGas 1414400 3536012 (iters call) < 2 ^ 64)
    Gen.Counter.check_ok Shapes.oracle (fun _ => Shapes.oracle_ok.1) (fun _ => Shapes.oracle_ok.2)
    (total_of_tree (t := tree) fun call hv => treeRuns_of_loops (Gen.Counter.loops Shapes.oracle _ call hv.1))
    (Stage.refl _ _ _) (fun call hv => treeRuns_of_loops (Gen.Counter.loops Shapes.oracle _ call hv.1))
    (fun call hv => by rw [tree_gas]; exact hv.2)
  simp only [tree_gas] at h
  exact h

/-- **Two loops in sequence**: their gases add. -/
theorem gas_seq (w E K1 B1 X1 K2 B2 X2 : Nat) :
    (LTree.seq (.leaf E) (.seq (.loop K1 (.leaf B1) X1) (.loop K2 (.leaf B2) X2))).gas w =
      w * E + ((K1 * (w * B1) + w * X1) + (K2 * (w * B2) + w * X2)) := by
  simp only [LTree.gas]

/-- **A loop nested in a loop**: the inner loop's gas is part of each outer iteration. -/
theorem gas_nested (w E K a K' b x' X : Nat) :
    (LTree.seq (.leaf E) (.loop K (.seq (.leaf a) (.loop K' (.leaf b) x')) X)).gas w =
      w * E + (K * (w * a + (K' * (w * b) + w * x')) + w * X) := by
  simp only [LTree.gas]

/-- **Fit at the largest bounds is fit at a call's**, for the nested tree. -/
theorem fit_nested {c : SolidCore.Refinement.Solar.Assemble.Cert} {E K Kmax a K' Kmax' b x' X : Nat}
    (hK : K ≤ Kmax) (hK' : K' ≤ Kmax')
    (hfit : (LTree.seq (.leaf E) (.loop Kmax (.seq (.leaf a) (.loop Kmax' (.leaf b) x')) X)).gas
      (blockCost c) + EthLib.Execution.Evm.memoryGasCost c.top < 2 ^ 64) :
    (LTree.seq (.leaf E) (.loop K (.seq (.leaf a) (.loop K' (.leaf b) x')) X)).gas
      (blockCost c) + EthLib.Execution.Evm.memoryGasCost c.top < 2 ^ 64 :=
  fit_of_le (.seq (.leaf E) (.loop hK (.seq (.leaf a) (.loop hK' (.leaf b))))) hfit

end Verify.Gas.Loop.Test.Tree
