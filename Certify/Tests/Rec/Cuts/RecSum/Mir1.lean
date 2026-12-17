-- The stage module of Mir1 with its cut-point declarations added by certify_rec_cuts.
import W1Proofs.Segment
import W1Proofs.Stage
import W1Proofs.Axioms
import SolarTV.Termination
import Verify.Phase3.RecSeg
import Certify.Rec.Cuts.Emit
import Verify.Phase3.RecSum.gen.RecSum.Mir1
import Verify.Phase3.RecSum.gen.RecSum.Stage0

/-! `place-reads`: its input and output simulated through cut points on every call: from every pair of configurations the relations derived from the compiler relate, the two loop-free segments end alike (`sym_seg`), so their runs end in agreeing results for any number of loop iterations, both ways. -/

namespace SolarTV.Milestone.RecSum

open Machine SolarTV.Export.RecSum SolarTV.Milestone.W1

open SolarTV.CutPoint (seg SegRel)

certify_rec_cuts stage0 mir1 stage0 "Certify/Tests/Rec/Cuts/RecSum/input.json"

/-- Every end of `stage0` on a call is matched by an agreeing end of `mir1`. -/
theorem mir1_certified (o : Oracle) :
    Certified MIR.Lowered.moduleLayer MIR.Lowered.moduleLayer o stage0 mir1 anyCall :=
  (mir1_sim o).certified

/-- Every end of `mir1` on a call is matched by an agreeing end of `stage0`. -/
theorem mir1_certified_back (o : Oracle) :
    Certified MIR.Lowered.moduleLayer MIR.Lowered.moduleLayer o mir1 stage0 anyCall :=
  (mir1_sim o).certified_back

/-- info: 'SolarTV.Milestone.RecSum.mir1_certified' depends on axioms within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#axioms_within mir1_certified

/-- info: 'SolarTV.Milestone.RecSum.mir1_certified_back' depends on axioms within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#axioms_within mir1_certified_back

end SolarTV.Milestone.RecSum
