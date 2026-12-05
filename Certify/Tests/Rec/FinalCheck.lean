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

/-!
# Tests of `rec_final_check`

RecSum's program names the modules and constants of `Verify/Phase3/RecSource` and its joined
theorem proves the shape's statement; another recursive function has no program; a program whose
postcondition, gas bound or contract is not the joined theorem's, or that names a constant that does
not exist, is refused.
-/

open Certify.Rec.Final

#guard_msgs (drop info) in
rec_final_check "RecSum" "sum"

/-- error: {"ok":false,"reason":"no source proof for D.f: the recursion route has the measure-induction proofs of RecSum.sum only (Verify/Phase3/RecSource); a generator for other bodies is open","step":"program"} -/
#guard_msgs in
rec_final_check "D" "f"

def wrongPost : Program := { recSum with shape := { recSum.shape with post := `Verify.Phase3.RecSource.Cert.Allowed } }
def wrongGas : Program := { recSum with shape := { recSum.shape with gasFn := `Verify.Phase3.RecSource.fuel } }
def wrongFuel : Program := { recSum with shape := { recSum.shape with fuel := `Verify.Phase3.RecSource.Cert.gas } }
def missing : Program := { recSum with shape := { recSum.shape with nonvacuous := `Verify.Phase3.RecSource.Cert.nonvacuous' } }

/-- error: {"ok":false,"reason":"Verify.Phase3.RecSource.Cert.shape_ok does not prove the shape's statement on the pinned bytes SolarTV.Export.RecSum.bytecode","step":"program"} -/
#guard_msgs in rec_final_check_program wrongPost

#guard_msgs (drop error) in rec_final_check_program wrongGas

#guard_msgs (drop error) in rec_final_check_program wrongFuel

/-- error: {"ok":false,"reason":"Verify.Phase3.RecSource.Cert.nonvacuous' is not declared","step":"program"} -/
#guard_msgs in rec_final_check_program missing

#guard_msgs (drop info) in rec_final_check_program recSum
