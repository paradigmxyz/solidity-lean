import Verify.Phase3.RecSource.Certified
import Certify.Audit.NonVacuity

/-! The headline of the Tests/Rec/Part run (`rec_sum`) and its non-vacuity instance, in a module
apart from the part that checks the companion: the statement is the recursion theorem's own type. -/

def Certified.rec_sum.Final.Statement : Prop :=
  type_of% Verify.Phase3.RecSource.Cert.shape_ok

def Certified.rec_sum.Final.Satisfiable : Prop :=
  certify_sat% Certified.rec_sum.Final.Statement
