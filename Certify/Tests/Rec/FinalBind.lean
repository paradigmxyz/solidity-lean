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
import Certify.Rec.FinalCheck

/-! `rec_final_check` binds the table's pinned bytes and non-vacuity theorem into what it checks:
the joined theorem must prove the shape's statement on exactly the pinned bytes, and `nonvacuous`
must be a theorem of the non-vacuity proposition about the shape's `valid`, `post` and `allowed`.
Declared constants of another kind or proposition in either place are refused, as is an AST
module whose recorded source is not the table's. -/

namespace Certify.Tests.Rec.FinalBind

open Certify.Rec.Final

def otherBytes : List Nat := [0]

def nvIntro : Program := { recSum with shape := { recSum.shape with nonvacuous := `True.intro } }
def nvZero : Program := { recSum with shape := { recSum.shape with nonvacuous := `Nat.zero } }
def nvOther : Program := { recSum with shape := { recSum.shape with nonvacuous := `Verify.Phase3.RecSource.Cert.gas_le } }
def bytesZero : Program := { recSum with pinnedBytes := `Nat.zero }
def bytesOther : Program := { recSum with pinnedBytes := `Certify.Tests.Rec.FinalBind.otherBytes }
def otherSource : Program := { recSum with sourceSha256 := "0000000000000000000000000000000000000000000000000000000000000000" }

/-- error: {"ok":false,"reason":"True.intro is not a theorem","step":"program"} -/
#guard_msgs in rec_final_check_program nvIntro

/-- error: {"ok":false,"reason":"Nat.zero is not a theorem","step":"program"} -/
#guard_msgs in rec_final_check_program nvZero

/-- error: {"ok":false,"reason":"Verify.Phase3.RecSource.Cert.gas_le does not state that Verify.Phase3.RecSource.Cert.Valid, Verify.Phase3.RecSource.Cert.Post and Verify.Phase3.RecSource.Cert.Allowed are not vacuous","step":"program"} -/
#guard_msgs in rec_final_check_program nvOther

/-- error: {"ok":false,"reason":"Verify.Phase3.RecSource.Cert.shape_ok does not prove the shape's statement on the pinned bytes Nat.zero","step":"program"} -/
#guard_msgs in rec_final_check_program bytesZero

/-- error: {"ok":false,"reason":"Verify.Phase3.RecSource.Cert.shape_ok does not prove the shape's statement on the pinned bytes Certify.Tests.Rec.FinalBind.otherBytes","step":"program"} -/
#guard_msgs in rec_final_check_program bytesOther

/-- error: {"ok":false,"reason":"Verify.Phase3.RecSource.Ast is not the AST of the source 0000000000000000000000000000000000000000000000000000000000000000: its source is /tmp/solar-certify-src/81875f1d08f1829ddbf64f0ecf48a2c9a33d2a3f887ec4ec22e351fbea57297f/recsum_81875f1d.sol","step":"program"} -/
#guard_msgs in rec_final_check_program otherSource

#guard_msgs (drop info) in rec_final_check_program recSum

end Certify.Tests.Rec.FinalBind
