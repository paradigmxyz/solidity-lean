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
import Certify.Tests.Rec.NvSat

-- The part's report goes under the build directory, not beside the request in the source tree.
set_option certify.reportDir ".lake/build/certify-tests/reports"

/-! `#certify rec_final` records RecSum's theorem only once the run's headline has its non-vacuity
companion (`Certify.Audit.NonVacuity.holds` on `<module>.Final`), as check-final, whose report
lists the capability nonvacuity, requires of every headline. Each request below is bound to RecSum
(contract, source and bytecode), so only the companion decides. `rec_bind_nv`'s headline is the
recursion theorem's own statement and its `Satisfiable` (Tests/Rec/NvSat, a module apart) is the
instance of its hypotheses: refused before `satisfiable` is declared, recorded once it proves it.
`rec_bind_nvbad`'s `Satisfiable` is `False`, not its headline's instance: refused. Tests/Rec/Bind
checks a bound request with no companion at all. -/

/-- error: {"ok":false,"reason":"rec_final: no theorem Certified.rec_bind_nv.Final.satisfiable proves Certified.rec_bind_nv.Final.Satisfiable: the headline is refused without its companion","step":"nonvacuity_missing"} -/
#guard_msgs (error, drop info) in
#certify rec_final "Certify/Tests/Rec/Bind/nv/request.json"

theorem Certified.rec_bind_nv.Final.satisfiable : Certified.rec_bind_nv.Final.Satisfiable := trivial

#guard_msgs (drop info) in
#certify rec_final "Certify/Tests/Rec/Bind/nv/request.json"

/-- error: {"ok":false,"reason":"rec_final: Certified.rec_bind_nvbad.Final.Satisfiable is not the instance of the hypotheses of Certified.rec_bind_nvbad.Final.Statement, which is True","step":"nonvacuity_failed"} -/
#guard_msgs (error, drop info) in
#certify rec_final "Certify/Tests/Rec/Bind/nvbad/request.json"
