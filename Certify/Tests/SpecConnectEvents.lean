import SolidCore.Refinement.Solar.Events.Lowering
import events.gen.Events.Spec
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
# `certify_spec` on the committed `events` contract

The declarations tools/certify/spec_connect.py wrote in Certified/events/SpecConnect.lean (without
--ghost-fixed), from a `Config` term: the erased tree and its kernel check, the deployment, the spec on
the tree with its succeeds-if condition apart, and the spec of SolidCore's contract.

Regression test of `certify_vc`'s unfold set: this module's root (`Certify`) is neither the core
module's (`SolidCore`) nor the exported spec's (`events`), and the bundle must still be unfolded.
-/

-- The limits the proofs need: the command lowers them for a proof and never raises them.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
certify_spec Certify.Tests.EventsSpec from
  { «namespace» := `SolidCore.Refinement.Solar.Events,
    bundle := `Certified.events.gen.Events.Spec.Events,
    «using» := #[`SolidCore.Refinement.Solar.Events.digest_eq],
    specSlots := false }

/-- info: 'Certify.Tests.EventsSpec.transfer_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certify.Tests.EventsSpec.transfer_holds

/-- info: 'Certify.Tests.EventsSpec.transfer_holds_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certify.Tests.EventsSpec.transfer_holds_in

-- The statement spec_connect.py wrote for `_holds`.
example : ∀ {c : SolidCore.Solidity.TypeCheck.CheckedContract},
    SolidCore.Refinement.Solar.Events.contract? = .ok c → ∀ (step : SolidCore.Spec.GhostStep),
    SolidCore.Spec.HoldsFn (SolidCore.Refinement.solidCore SolidCore.Refinement.Solar.Events.fuel) c
      (SolidCore.Verify.VC.stageScope Certify.Tests.EventsSpec.fn_transfer Certify.Tests.EventsSpec.deployed)
      Certify.Tests.EventsSpec.spec Certify.Tests.EventsSpec.ctxOf step Certify.Tests.EventsSpec.transfer_spec :=
  fun hc step => Certify.Tests.EventsSpec.transfer_holds hc step
