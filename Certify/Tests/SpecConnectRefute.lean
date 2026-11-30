import SolidCore.Refinement.Solar.Events.Lowering
import Verify.Spec.Tree
import Verify.Spec.TreeMap
import Verify.Spec.TreeMapNested
import Verify.Spec.TreeIn
import Verify.Spec.TreeSucceeds
import Verify.Spec.TreeSucceedsTry
import Verify.VC.KernelIdx
import SolidCore.Refinement.KernelRfl
import Certify.SpecConnect.Command

/-!
# `certify_spec` refutes a false spec in the kernel

`Events`'s exported spec with a false ensures clause: the search proposes a call, and the command
states the negation of `transfer_meets0` on it, which the kernel checks, then rejects the module.
The failure is expected here, so its errors are dropped and the refutation and the verdict checked.
-/

open SolidCore.Spec in
/-- `Events`'s spec with the ensures clause `0` (false). -/
def Certify.Tests.badEvents : Bundle where
  fuel := 0
  spec :=
  { name := "Events",
    fns := [],
    invariants := [],
    ghosts := [],
    specs := [
    { name := "Events.transfer",
      selector := 0x0cf79e0a,
      params := [(.uint 256), (.uint 256)],
      rets := [],
      payable := false,
      requires := [],
      ensures := [(.lit 0)],
      succeedsIf := [(.bin .eq (.env .value) (.lit 0))] }] }

-- The limits the proofs need: the command lowers them for a proof and never raises them.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
#guard_msgs (drop error) in
certify_spec Certify.Tests.BadEvents from
  { «namespace» := `SolidCore.Refinement.Solar.Events,
    bundle := `Certify.Tests.badEvents,
    «using» := #[`SolidCore.Refinement.Solar.Events.digest_eq],
    ghostFixed := true,
    output := some ".lake/certify-spec-refute.json" }

/-- info: 'Certify.Tests.BadEvents.transfer_meets0_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certify.Tests.BadEvents.transfer_meets0_refuted

-- The refutation's statement: the spec without its succeeds-if condition is false of the tree.
example : ¬ SolidCore.Spec.TreeMeetsFixed Certify.Tests.BadEvents.spec Certify.Tests.BadEvents.transfer_spec.noSucc
    Certify.Tests.BadEvents.ctx 2 Certify.Tests.BadEvents.transfer_tree :=
  Certify.Tests.BadEvents.transfer_meets0_refuted

-- No _holds was stated, and the verdict rejects with the refutation.
#eval show Lean.MetaM Unit from do
  if (← Lean.getEnv).contains `Certify.Tests.BadEvents.transfer_holds then
    throwError "a refuted function's _holds was stated"
  let v ← IO.FS.readFile ".lake/certify-spec-refute.json"
  match Lean.Json.parse v with
  | .error e => throwError e
  | .ok j =>
    unless j.getObjValD "ok" == Lean.Json.bool false && ((j.getObjValD "refuted").getArrVal? 0).toBool do
      throwError "the verdict does not reject with a refutation: {v}"

open SolidCore.Spec in
/-- `Events`'s spec with a false invariant and a false requires clause. -/
def Certify.Tests.badEvents2 : Bundle where
  fuel := 0
  spec :=
  { name := "Events",
    fns := [],
    invariants := [(.lit 0)],
    ghosts := [],
    specs := [
    { name := "Events.transfer",
      selector := 0x0cf79e0a,
      params := [(.uint 256), (.uint 256)],
      rets := [],
      payable := false,
      requires := [(.lit 0)],
      ensures := [],
      succeedsIf := [(.bin .eq (.env .value) (.lit 0))] }] }

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
#guard_msgs (drop error) in
certify_spec Certify.Tests.BadEvents2 from
  { «namespace» := `SolidCore.Refinement.Solar.Events,
    bundle := `Certify.Tests.badEvents2,
    «using» := #[`SolidCore.Refinement.Solar.Events.digest_eq],
    ghostFixed := true }

-- The invariants are false of the deployed storage, and the requires clauses admit no call, in the kernel.
example : ¬ Certify.Tests.BadEvents2.spec.satAll Certify.Tests.BadEvents2.spec.spec.invariants
    (SolidCore.Spec.mkEnv Certify.Tests.BadEvents2.ctx [] []
      ⟨fun k => (Certify.Tests.BadEvents2.deployed.lookup k).getD 0 % 2 ^ 256, SolidCore.Spec.Ghost.zero, Certify.Tests.BadEvents2.ctx.timestamp⟩
      ⟨fun k => (Certify.Tests.BadEvents2.deployed.lookup k).getD 0 % 2 ^ 256, SolidCore.Spec.Ghost.zero, Certify.Tests.BadEvents2.ctx.timestamp⟩) :=
  Certify.Tests.BadEvents2.invariants_initial_refuted
example : ∀ (c : SolidCore.Spec.Ctx) (iargs : List Int) (pre : SolidCore.Spec.State),
    ¬ Certify.Tests.BadEvents2.spec.satAll Certify.Tests.BadEvents2.transfer_spec.requires (SolidCore.Spec.mkEnv c iargs [] pre pre) :=
  Certify.Tests.BadEvents2.transfer_requires_unsat
