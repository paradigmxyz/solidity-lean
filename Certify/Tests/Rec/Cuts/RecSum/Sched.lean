-- The stage module of Sched with its cut-point declarations added by certify_rec_cuts.
import W1Proofs.Segment
import W1Proofs.Stage
import W1Proofs.Axioms
import SolarTV.Termination
import Verify.Phase3.RecSeg
import Certify.Rec.Cuts.Emit
import Verify.Phase3.RecSum.gen.RecSum.Stage0
import Verify.Phase3.RecSum.gen.RecSum.Sched
import Verify.Phase3.RecSum.gen.RecSum.Mir1

/-! Stack scheduling: the last lowered MIR and the scheduled EVM IR simulated through cut points on every call: from every pair of configurations the relations derived from the compiler relate, the two loop-free segments end alike (`sym_seg`), so their runs end in agreeing results for any number of loop iterations, both ways. -/

namespace SolarTV.Milestone.RecSum

open Machine SolarTV.Export.RecSum SolarTV.Milestone.W1

open SolarTV.CutPoint (seg SegRel)

certify_rec_cuts mir1 sched stage0 "Certify/Tests/Rec/Cuts/RecSum/input.json"

/-- Every end of `mir1` on a call is matched by an agreeing end of `sched`. -/
theorem sched_certified (o : Oracle) :
    Certified MIR.Lowered.moduleLayer EVM.Program.layer o mir1 sched anyCall :=
  (sched_sim o).certified

/-- Every end of `sched` on a call is matched by an agreeing end of `mir1`. -/
theorem sched_certified_back (o : Oracle) :
    Certified EVM.Program.layer MIR.Lowered.moduleLayer o sched mir1 anyCall :=
  (sched_sim o).certified_back

/-- info: 'SolarTV.Milestone.RecSum.sched_certified' depends on axioms within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#axioms_within sched_certified

/-- info: 'SolarTV.Milestone.RecSum.sched_certified_back' depends on axioms within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#axioms_within sched_certified_back

end SolarTV.Milestone.RecSum
