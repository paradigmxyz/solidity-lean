-- The stage module of Sched with its cut-point declarations added by #certify rec_cuts, from the request's documents.
import W1Proofs.Segment
import W1Proofs.Stage
import W1Proofs.Axioms
import SolarTV.Termination
import Verify.Phase3.RecSeg
import Certify.Rec.Part
import Verify.Phase3.RecSum.gen.RecSum.Stage0
import Verify.Phase3.RecSum.gen.RecSum.Sched
import Verify.Phase3.RecSum.gen.RecSum.Mir1

-- The part's report goes under the build directory, not beside the request in the source tree.
set_option certify.reportDir ".lake/build/certify-tests/reports"

#certify rec_cuts "Certify/Tests/Rec/Part/req/request.json"
