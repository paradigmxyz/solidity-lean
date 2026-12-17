import Verify.Phase3.RecSource.Ast
import Verify.Phase3.RecSource.Source
import Verify.Phase3.RecSource.Runs
import Verify.Phase3.RecSource.Total
import Verify.Phase3.RecSource.Join
import Verify.Phase3.RecSum.Proofs.Stages
import Verify.Phase3.RecSum.Proofs.Execution
import SolidCore.Refinement.Solar.AssembleRecWithin
import Verify.Phase3.RecSource.Gas
import Verify.Phase3.RecSource.CertSpec
import Verify.Phase3.RecSource.Certified
import Verify.Phase3.RecSum.gen.RecSum.Bytecode
import Certify.Rec.Part
import Certify.Tests.Rec.Part.Satisfiable

-- The part's report goes under the build directory, not beside the request in the source tree.
set_option certify.reportDir ".lake/build/certify-tests/reports"


/-! #certify rec_final on RecSum: the source_facts document routes RecSum.sum to its program, whose
table checks, and the run's headline has its non-vacuity companion (Tests/Rec/Part/Satisfiable). -/

theorem Certified.rec_sum.Final.satisfiable : Certified.rec_sum.Final.Satisfiable := trivial

#guard_msgs (drop info) in
#certify rec_final "Certify/Tests/Rec/Part/req/request.json"
