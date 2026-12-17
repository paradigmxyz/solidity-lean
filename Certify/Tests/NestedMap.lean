import Certify.SpecConnect.NestedFootprint
import Certify.SpecConnect.Tactic
import Certify.Audit.NonVacuity
import Verify.Spec.HashScope

/-! # Tests of nested-mapping separation: the driver's term, its refutation, the footprint route

A Lean-built function over a mapping of mappings, `approve(spender, value)` of OpenZeppelin's ERC20
(`allowance[msg.sender][spender] = value`, the allowance mapping at slot 0, the stage's caller
`0x2000`), its tree as the generic source stage erases that shape, and a spec with succeeds-if
`msg.value == 0 && spender != 0` and ensures `result == true` and
`allowance[msg.sender][spender] == value`.

1. **The spec connection's text elaborates.** `meets0_driver`, `succeeds_driver` and
   `meets_driver` are what solar's spec connection writes for such a function under its premise
   `hsep : NestedSlotsSeparated [] [0]` (`tree_meets_map2` on the spec without its succeeds-if
   conditions, `NestedSlotsSeparated.map` and `tree_succeeds_map` on them); `meets0_vc` and
   `succeeds_vc` are the same goals by `certify_vc`.
2. **That premise is refuted, so the statement is vacuous and refused.** `driver_premise_refuted`:
   `¬ NestedSlotsSeparated [] [0]`. The premise audit refuses the driver-shaped statement `S1`
   (no theorem proves its instance), and its non-vacuity instance `s1.Sat` (what check-final asks
   the companion to prove) is itself refuted (`s1.unsat`), so no companion can exist.
3. **The footprint premise in its place.** `fp_meets` proves the spec of the same tree on every
   call whose footprint is separated (`NestedFootprintSep 0x2000 [0] [] [0]`), by
   `tree_meets_footprint2`; the audit accepts a statement assuming that premise with its witness
   (`S2`), and `s2.sat` proves its non-vacuity instance from the kernel-checked witness. The
   tactic refuses a spec mutant (`allowance[msg.sender][spender] == value + 1`). -/

namespace Certify.Tests.NestedMap

open Lean Meta Certify.Audit.Premises
open SolidCore.Spec SolidCore.Refinement SolidCore.Refinement.Generic

/-- `approve`'s spec. -/
def B : Bundle where
  fuel := 0
  spec :=
  { name := "TokApprove", fns := [], invariants := [], ghosts := [],
    specs := [
    { name := "TokApprove.approve", selector := 0x095ea7b3, params := [.address, (.uint 256)],
      rets := [.bool], payable := false, requires := [],
      ensures := [(.bin .eq (.ret 0) (.lit 1)),
        (.bin .eq (.load (.entry (.entry (.slot 0) (.env .sender)) (.arg 0)) (.lit 0) 32 (.uint 256)) (.arg 1))],
      succeedsIf := [(.bin .and (.bin .eq (.env .value) (.lit 0)) (.bin .ne (.arg 0) (.lit 0)))] }] }

/-- The bundle, as the spec connection names it. -/
abbrev spec : Bundle := B

/-- The stage's call context. -/
def ctx : Ctx := { sender := 0x2000, value := 0, timestamp := 1, self := 0x1000 }

/-- `approve`'s erased tree: a dirty address reverts, a zero spender reverts with
`ERC20InvalidSpender(address(0))`, otherwise `allowance[0x2000][spender] = value`, the `Approval`
log behind the hoisted `true`, and `true`. -/
def approve_tree : Tree :=
  Tree.ite (WExpr.bin BinOp.gt (WExpr.arg 0) (WExpr.lit 1461501637330902918203684832716283019655932542975)) (Tree.halt false [] [] [])
    (Tree.ite (WExpr.bin BinOp.eq (WExpr.arg 0) (WExpr.lit 0)) (Tree.halt false [OByte.lit 148, OByte.lit 40, OByte.lit 13, OByte.lit 98, OByte.byteOf (WExpr.lit 0) 0, OByte.byteOf (WExpr.lit 0) 1, OByte.byteOf (WExpr.lit 0) 2, OByte.byteOf (WExpr.lit 0) 3, OByte.byteOf (WExpr.lit 0) 4, OByte.byteOf (WExpr.lit 0) 5, OByte.byteOf (WExpr.lit 0) 6, OByte.byteOf (WExpr.lit 0) 7, OByte.byteOf (WExpr.lit 0) 8, OByte.byteOf (WExpr.lit 0) 9, OByte.byteOf (WExpr.lit 0) 10, OByte.byteOf (WExpr.lit 0) 11, OByte.byteOf (WExpr.lit 0) 12, OByte.byteOf (WExpr.lit 0) 13, OByte.byteOf (WExpr.lit 0) 14, OByte.byteOf (WExpr.lit 0) 15, OByte.byteOf (WExpr.lit 0) 16, OByte.byteOf (WExpr.lit 0) 17, OByte.byteOf (WExpr.lit 0) 18, OByte.byteOf (WExpr.lit 0) 19, OByte.byteOf (WExpr.lit 0) 20, OByte.byteOf (WExpr.lit 0) 21, OByte.byteOf (WExpr.lit 0) 22, OByte.byteOf (WExpr.lit 0) 23, OByte.byteOf (WExpr.lit 0) 24, OByte.byteOf (WExpr.lit 0) 25, OByte.byteOf (WExpr.lit 0) 26, OByte.byteOf (WExpr.lit 0) 27, OByte.byteOf (WExpr.lit 0) 28, OByte.byteOf (WExpr.lit 0) 29, OByte.byteOf (WExpr.lit 0) 30, OByte.byteOf (WExpr.lit 0) 31] [] [])
      (Tree.ite (WExpr.lit 1) (Tree.halt true [OByte.byteOf (WExpr.lit 1) 0, OByte.byteOf (WExpr.lit 1) 1, OByte.byteOf (WExpr.lit 1) 2, OByte.byteOf (WExpr.lit 1) 3, OByte.byteOf (WExpr.lit 1) 4, OByte.byteOf (WExpr.lit 1) 5, OByte.byteOf (WExpr.lit 1) 6, OByte.byteOf (WExpr.lit 1) 7, OByte.byteOf (WExpr.lit 1) 8, OByte.byteOf (WExpr.lit 1) 9, OByte.byteOf (WExpr.lit 1) 10, OByte.byteOf (WExpr.lit 1) 11, OByte.byteOf (WExpr.lit 1) 12, OByte.byteOf (WExpr.lit 1) 13, OByte.byteOf (WExpr.lit 1) 14, OByte.byteOf (WExpr.lit 1) 15, OByte.byteOf (WExpr.lit 1) 16, OByte.byteOf (WExpr.lit 1) 17, OByte.byteOf (WExpr.lit 1) 18, OByte.byteOf (WExpr.lit 1) 19, OByte.byteOf (WExpr.lit 1) 20, OByte.byteOf (WExpr.lit 1) 21, OByte.byteOf (WExpr.lit 1) 22, OByte.byteOf (WExpr.lit 1) 23, OByte.byteOf (WExpr.lit 1) 24, OByte.byteOf (WExpr.lit 1) 25, OByte.byteOf (WExpr.lit 1) 26, OByte.byteOf (WExpr.lit 1) 27, OByte.byteOf (WExpr.lit 1) 28, OByte.byteOf (WExpr.lit 1) 29, OByte.byteOf (WExpr.lit 1) 30, OByte.byteOf (WExpr.lit 1) 31] [(WExpr.hash (WExpr.arg 0) (WExpr.hash (WExpr.lit 8192) (WExpr.lit 0)), WExpr.arg 1)] [{ topics := [WExpr.lit 63486140976153616755203102783360879283472101686154884697241723088393386309925, WExpr.lit 8192, WExpr.arg 0], data := [OByte.byteOf (WExpr.arg 1) 0, OByte.byteOf (WExpr.arg 1) 1, OByte.byteOf (WExpr.arg 1) 2, OByte.byteOf (WExpr.arg 1) 3, OByte.byteOf (WExpr.arg 1) 4, OByte.byteOf (WExpr.arg 1) 5, OByte.byteOf (WExpr.arg 1) 6, OByte.byteOf (WExpr.arg 1) 7, OByte.byteOf (WExpr.arg 1) 8, OByte.byteOf (WExpr.arg 1) 9, OByte.byteOf (WExpr.arg 1) 10, OByte.byteOf (WExpr.arg 1) 11, OByte.byteOf (WExpr.arg 1) 12, OByte.byteOf (WExpr.arg 1) 13, OByte.byteOf (WExpr.arg 1) 14, OByte.byteOf (WExpr.arg 1) 15, OByte.byteOf (WExpr.arg 1) 16, OByte.byteOf (WExpr.arg 1) 17, OByte.byteOf (WExpr.arg 1) 18, OByte.byteOf (WExpr.arg 1) 19, OByte.byteOf (WExpr.arg 1) 20, OByte.byteOf (WExpr.arg 1) 21, OByte.byteOf (WExpr.arg 1) 22, OByte.byteOf (WExpr.arg 1) 23, OByte.byteOf (WExpr.arg 1) 24, OByte.byteOf (WExpr.arg 1) 25, OByte.byteOf (WExpr.arg 1) 26, OByte.byteOf (WExpr.arg 1) 27, OByte.byteOf (WExpr.arg 1) 28, OByte.byteOf (WExpr.arg 1) 29, OByte.byteOf (WExpr.arg 1) 30, OByte.byteOf (WExpr.arg 1) 31] }])
        (Tree.halt true [OByte.byteOf (WExpr.lit 1) 0, OByte.byteOf (WExpr.lit 1) 1, OByte.byteOf (WExpr.lit 1) 2, OByte.byteOf (WExpr.lit 1) 3, OByte.byteOf (WExpr.lit 1) 4, OByte.byteOf (WExpr.lit 1) 5, OByte.byteOf (WExpr.lit 1) 6, OByte.byteOf (WExpr.lit 1) 7, OByte.byteOf (WExpr.lit 1) 8, OByte.byteOf (WExpr.lit 1) 9, OByte.byteOf (WExpr.lit 1) 10, OByte.byteOf (WExpr.lit 1) 11, OByte.byteOf (WExpr.lit 1) 12, OByte.byteOf (WExpr.lit 1) 13, OByte.byteOf (WExpr.lit 1) 14, OByte.byteOf (WExpr.lit 1) 15, OByte.byteOf (WExpr.lit 1) 16, OByte.byteOf (WExpr.lit 1) 17, OByte.byteOf (WExpr.lit 1) 18, OByte.byteOf (WExpr.lit 1) 19, OByte.byteOf (WExpr.lit 1) 20, OByte.byteOf (WExpr.lit 1) 21, OByte.byteOf (WExpr.lit 1) 22, OByte.byteOf (WExpr.lit 1) 23, OByte.byteOf (WExpr.lit 1) 24, OByte.byteOf (WExpr.lit 1) 25, OByte.byteOf (WExpr.lit 1) 26, OByte.byteOf (WExpr.lit 1) 27, OByte.byteOf (WExpr.lit 1) 28, OByte.byteOf (WExpr.lit 1) 29, OByte.byteOf (WExpr.lit 1) 30, OByte.byteOf (WExpr.lit 1) 31] [(WExpr.hash (WExpr.arg 0) (WExpr.hash (WExpr.lit 8192) (WExpr.lit 0)), WExpr.arg 1)] [])))

/-- `approve`'s spec in the bundle. -/
def approve_spec : FnSpec := spec.spec.specs[0]'(by decide)

/-! ## 1. The spec connection's text under the driver's premise -/

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
theorem meets0_driver (hsep : NestedSlotsSeparated [] [0]) :
    TreeMeetsFixed spec approve_spec.noSucc ctx 2 approve_tree := by
  tree_meets_map2 [approve_tree, approve_spec, SolidCore.Spec.FnSpec.noSucc, Certify.Tests.NestedMap.spec, Certify.Tests.NestedMap.B, Certify.Tests.NestedMap.ctx] hsep

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
theorem succeeds_driver (hsep : NestedSlotsSeparated [] [0]) :
    TreeSucceeds spec approve_spec ctx 2 approve_tree := by
  have hsep' := NestedSlotsSeparated.map hsep
  tree_succeeds_map [approve_tree, approve_spec, Certify.Tests.NestedMap.spec, Certify.Tests.NestedMap.B, Certify.Tests.NestedMap.ctx] hsep'

theorem meets_driver (hsep : NestedSlotsSeparated [] [0]) :
    TreeMeetsFixed spec approve_spec ctx 2 approve_tree :=
  treeMeetsFixed_of_succeeds (meets0_driver hsep) (succeeds_driver hsep)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
theorem meets0_vc (hsep : NestedSlotsSeparated [] [0]) :
    TreeMeetsFixed spec approve_spec.noSucc ctx 2 approve_tree := by
  certify_vc

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
theorem succeeds_vc (hsep : NestedSlotsSeparated [] [0]) :
    TreeSucceeds spec approve_spec ctx 2 approve_tree := by
  certify_vc

/-- info: 'Certify.Tests.NestedMap.meets_driver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms meets_driver

/-! ## 2. The driver's premise is refuted, and the audit refuses it -/

/-- **The premise the spec connection assumes for this function is false.** -/
theorem driver_premise_refuted : ¬ NestedSlotsSeparated [] [0] :=
  not_nestedSlotsSeparated (n := 0) (by decide) (by decide)

/-- The audit of NAME's value, with the theorems of NAME's namespace as candidate witnesses:
refused or not, and a word its reason must contain (as Certify/Tests/Premises.lean's `expect`). -/
def expect (n : Name) (refused : Bool) (needle : String := "") : MetaM Unit := do
  let env ← getEnv
  let some ci := env.find? n | throwError "no constant {n}"
  let stmt := match ci with | .defnInfo d => d.value | _ => ci.type
  let ns := n.getPrefix
  let cands := env.constants.fold (init := #[]) fun acc k v =>
    match v with
    | .thmInfo t => if ns.isPrefixOf k then acc.push (k, t.type) else acc
    | _ => acc
  let (fs, err?) ← audit stmt cands
  let why := err?.getD ""
  let all := "; ".intercalate (fs.toList.map (·.describe))
  if err?.isSome != refused then
    throwError "{n}: expected refused = {refused}, got {err?.isSome}: {why} [{all}]"
  unless needle.isEmpty || ((why ++ all).splitOn needle).length > 1 do
    throwError "{n}: the reason does not say {needle}: {why} [{all}]"

namespace s1
/-- The driver-shaped statement: the spec of the tree under the global nested premise. -/
def S : Prop := NestedSlotsSeparated [] [0] → TreeMeetsFixed spec approve_spec ctx 2 approve_tree
/-- Its instance, as check-final's non-vacuity rule builds it. -/
def Sat : Prop := certify_sat% S
/-- **No companion can exist**: the instance's first conjunct is the refuted premise. -/
theorem unsat : ¬ Sat := fun h => driver_premise_refuted h.1
end s1
#eval expect ``s1.S true "no theorem of the run proves its satisfiable instance"

/-! ## 3. The footprint premise -/

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
theorem fp_meets0 : TreeMeetsFixedOn (fun ρ => NestedFootprintSep 0x2000 [0] [] [0] ρ.args) spec
    approve_spec.noSucc ctx 2 approve_tree := by
  tree_meets_footprint2 [approve_tree, approve_spec, SolidCore.Spec.FnSpec.noSucc, Certify.Tests.NestedMap.spec, Certify.Tests.NestedMap.B, Certify.Tests.NestedMap.ctx]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
theorem fp_succeeds : TreeSucceeds spec approve_spec ctx 2 approve_tree := by
  tree_succeeds_map [approve_tree, approve_spec, Certify.Tests.NestedMap.spec, Certify.Tests.NestedMap.B, Certify.Tests.NestedMap.ctx] mapSlotsSeparated_nil

/-- **`approve`'s spec holds of its tree on every call whose footprint is separated.** -/
theorem fp_meets : TreeMeetsFixedOn (fun ρ => NestedFootprintSep 0x2000 [0] [] [0] ρ.args) spec
    approve_spec ctx 2 approve_tree :=
  treeMeetsFixedOn_of_succeeds fp_meets0 fp_succeeds

/-- info: 'Certify.Tests.NestedMap.fp_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fp_meets

/-- The spec mutant: `allowance[msg.sender][spender] == value + 1`. -/
def M : Bundle where
  fuel := 0
  spec :=
  { name := "TokApprove", fns := [], invariants := [], ghosts := [],
    specs := [
    { name := "TokApprove.approve", selector := 0x095ea7b3, params := [.address, (.uint 256)],
      rets := [.bool], payable := false, requires := [],
      ensures := [(.bin .eq (.load (.entry (.entry (.slot 0) (.env .sender)) (.arg 0)) (.lit 0) 32 (.uint 256))
        (.bin .add (.arg 1) (.lit 1)))],
      succeedsIf := [] }] }

/-- The mutant's spec in its bundle. -/
def mut_spec : FnSpec := M.spec.specs[0]'(by decide)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
/-- **Control: the footprint tactic refuses the spec mutant**; it fails rather than leave a goal. -/
example : TreeMeetsFixedOn (fun ρ => NestedFootprintSep 0x2000 [0] [] [0] ρ.args) M mut_spec.noSucc ctx 2
    approve_tree ∨ True := by
  fail_if_success (left; tree_meets_footprint2 [approve_tree, mut_spec, SolidCore.Spec.FnSpec.noSucc, Certify.Tests.NestedMap.M, Certify.Tests.NestedMap.ctx])
  exact Or.inr trivial

namespace s2
/-- A statement assuming the footprint premise of a call's argument words. -/
def S : Prop := ∀ args : List Nat, NestedFootprintSep 0x2000 [0] [] [0] args → args.length ≤ 8
theorem inst : ∃ args : List Nat, NestedFootprintSep 0x2000 [0] [] [0] args :=
  ⟨[1, 5], nestedFootprintSep_witness⟩
def Sat : Prop := certify_sat% S
/-- Its non-vacuity instance, from the kernel-checked witness. -/
theorem sat : Sat := ⟨[1, 5], nestedFootprintSep_witness⟩
end s2
#eval expect ``s2.S false "proved by Certify.Tests.NestedMap.s2.inst"

end Certify.Tests.NestedMap
