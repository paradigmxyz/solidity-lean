import Certify.Statement.Companion
import Verify.Shapes
import Verify.ShapeGeneric

/-! # A headline whose hypotheses cannot hold is refused (Certify/Statement/Command.lean)

The run's statement has the environment premise `False` and an error-valued contract, so its
proof (`False.elim`) checks in the kernel with only the three axioms. `certify_final` refuses it
without its companion, and `#certify companion` refuses a namesake `Satisfiable` that is not the
instance of the headline's hypotheses (`True`), and the headline's own instance when the module
that elaborates the proof declares it. Neither the final nor the companion is declared. -/

def ReviewVacuousInput.contract :
    Except String (SolidCore.Refinement.solidCore 1).Prog :=
  .error "no contract"

namespace ReviewVacuousExport
def bytecode : List Nat := [0]
end ReviewVacuousExport

certify_statement r#"{"name":"ReviewVacuous","contract":"Counter","hex":"00","shape":{"kind":"compiled","contract":"ReviewVacuousInput.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"ReviewVacuous.Shape","proof":"False.elim","env":["False"],"export_ns":"ReviewVacuousExport"}}"#

-- No companion: no final.
/-- error: {"kind":"nonvacuity_missing","message":"certify_final: Certified.ReviewVacuous.Final.Satisfiable is not defined: the headline's hypotheses have no satisfiable instance (certify_sat% Certified.ReviewVacuous.Final.Statement)","ok":false} -/
#guard_msgs in
certify_final r#"{"name":"ReviewVacuous","contract":"Counter","hex":"00","shape":{"kind":"compiled","contract":"ReviewVacuousInput.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"ReviewVacuous.Shape","proof":"False.elim","env":["False"],"export_ns":"ReviewVacuousExport"}}"#

-- A namesake proposition is not the headline's companion.
def Certified.ReviewVacuous.Final.Satisfiable : Prop := True

/-- error: {"kind":"nonvacuity_failed","message":"certify_final: Certified.ReviewVacuous.Final.Satisfiable is not the instance of the hypotheses of Certified.ReviewVacuous.Final.Statement, which is False","ok":false} -/
#guard_msgs in
certify_final r#"{"name":"ReviewVacuous","contract":"Counter","hex":"00","shape":{"kind":"compiled","contract":"ReviewVacuousInput.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"ReviewVacuous.Shape","proof":"False.elim","env":["False"],"export_ns":"ReviewVacuousExport"}}"#

/-- error: Certified.ReviewVacuous.Final.Satisfiable is not the instance of the hypotheses of Certified.ReviewVacuous.Final.Statement, which is False -/
#guard_msgs in
certify_companion r#"{"name":"ReviewVacuous","contract":"Counter","hex":"00","shape":{"kind":"compiled","contract":"ReviewVacuousInput.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"ReviewVacuous.Shape","proof":"False.elim","env":["False"],"export_ns":"ReviewVacuousExport"}}"#

open Lean in
run_cmd do
  for n in [`Certified.ReviewVacuous.Final.final, `Certified.ReviewVacuous.Final.satisfiable] do
    if (← getEnv).contains n then throwError "{n} is declared for a headline conditional on False"

-- The headline's own instance, declared beside the proof instead of in a module apart.
certify_statement r#"{"name":"ReviewVacuousTwo","contract":"Counter","hex":"00","shape":{"kind":"compiled","contract":"ReviewVacuousInput.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"ReviewVacuousTwo.Shape","proof":"False.elim","env":["False"],"export_ns":"ReviewVacuousExport"}}"#

def Certified.ReviewVacuousTwo.Final.Satisfiable : Prop :=
  certify_sat% Certified.ReviewVacuousTwo.Final.Statement

/-- error: Certified.ReviewVacuousTwo.Final.Satisfiable is declared by this module, not by a module apart from the proof -/
#guard_msgs in
certify_companion r#"{"name":"ReviewVacuousTwo","contract":"Counter","hex":"00","shape":{"kind":"compiled","contract":"ReviewVacuousInput.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"ReviewVacuousTwo.Shape","proof":"False.elim","env":["False"],"export_ns":"ReviewVacuousExport"}}"#

/-- error: {"kind":"nonvacuity_failed","message":"certify_final: Certified.ReviewVacuousTwo.Final.Satisfiable is declared by this module, not by a module apart from the proof","ok":false} -/
#guard_msgs in
certify_final r#"{"name":"ReviewVacuousTwo","contract":"Counter","hex":"00","shape":{"kind":"compiled","contract":"ReviewVacuousInput.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"ReviewVacuousTwo.Shape","proof":"False.elim","env":["False"],"export_ns":"ReviewVacuousExport"}}"#

open Lean in
run_cmd do
  for n in [`Certified.ReviewVacuousTwo.Final.final, `Certified.ReviewVacuousTwo.Final.satisfiable] do
    if (← getEnv).contains n then throwError "{n} is declared for a headline conditional on False"

-- Why each was refused, as the generating commands say it.
/-- info: nonvacuity_failed: Certified.ReviewVacuous.Final.Satisfiable is not the instance of the hypotheses of Certified.ReviewVacuous.Final.Statement, which is False
---
info: nonvacuity_failed: Certified.ReviewVacuousTwo.Final.Satisfiable is declared by this module, not by a module apart from the proof -/
#guard_msgs in
open Lean Elab Command in
#eval show CommandElabM Unit from do
  for ns in [`Certified.ReviewVacuous.Final, `Certified.ReviewVacuousTwo.Final] do
    match ← liftTermElabM (Certify.Audit.NonVacuity.holds ns) with
    | .ok _ => throwError "{ns}: the companion holds for a headline conditional on False"
    | .error (cls, why) => logInfo m!"{cls}: {why}"
