-- The stage module of Evm1 with its cut-point declarations added by certify_rec_cuts.
import W1Proofs.Segment
import W1Proofs.Stage
import W1Proofs.Axioms
import SolarTV.Termination
import Verify.Phase3.RecSeg
import Certify.Rec.Cuts.Emit
import Verify.Phase3.RecSum.gen.RecSum.Stage0
import Verify.Phase3.RecSum.gen.RecSum.Evm1
import Verify.Phase3.RecSum.gen.RecSum.Sched

/-! `cfg-simplify-early`: its input and output simulated through cut points on every call: from every pair of configurations the relations derived from the compiler relate, the two loop-free segments end alike (`sym_seg`), so their runs end in agreeing results for any number of loop iterations, both ways. -/

namespace SolarTV.Milestone.RecSum

open Machine SolarTV.Export.RecSum SolarTV.Milestone.W1

open SolarTV.CutPoint (seg SegRel)

-- The segment proofs of this stage need more heartbeats than the default: the test gives them
-- its own limit (the proofs never raise one).
set_option maxHeartbeats 2000000

certify_rec_cuts sched evm1 stage0 "Certify/Tests/Rec/Cuts/RecSum/input.json"

/-- Every end of `sched` on a call is matched by an agreeing end of `evm1`. -/
theorem evm1_certified (o : Oracle) :
    Certified EVM.Program.layer EVM.Program.layer o sched evm1 anyCall :=
  (evm1_sim o).certified

/-- Every end of `evm1` on a call is matched by an agreeing end of `sched`. -/
theorem evm1_certified_back (o : Oracle) :
    Certified EVM.Program.layer EVM.Program.layer o evm1 sched anyCall :=
  (evm1_sim o).certified_back

/-- info: 'SolarTV.Milestone.RecSum.evm1_certified' depends on axioms within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#axioms_within evm1_certified

/-- info: 'SolarTV.Milestone.RecSum.evm1_certified_back' depends on axioms within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#axioms_within evm1_certified_back

end SolarTV.Milestone.RecSum
