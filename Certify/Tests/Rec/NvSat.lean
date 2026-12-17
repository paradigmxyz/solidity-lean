import Verify.Phase3.RecSource.Certified
import Certify.Audit.NonVacuity

/-! Two recursion headlines for Tests/Rec/NvBind, in a module apart from the part that checks
their companions. Both state the recursion theorem's own type. `rec_bind_nv`'s `Satisfiable` is
the instance of its hypotheses (`True`: the certified shape is an atom of the walk, which carries
its own non-vacuity field); `rec_bind_nvbad`'s is `False`, not its headline's instance. -/

def Certified.rec_bind_nv.Final.Statement : Prop :=
  type_of% Verify.Phase3.RecSource.Cert.shape_ok

def Certified.rec_bind_nv.Final.Satisfiable : Prop :=
  certify_sat% Certified.rec_bind_nv.Final.Statement

def Certified.rec_bind_nvbad.Final.Statement : Prop :=
  type_of% Verify.Phase3.RecSource.Cert.shape_ok

def Certified.rec_bind_nvbad.Final.Satisfiable : Prop := False
