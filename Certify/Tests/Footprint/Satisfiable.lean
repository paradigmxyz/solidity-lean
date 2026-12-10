import Certify.Tests.Footprint.Statement
import Certify.Audit.NonVacuity

/-! # The companions' instances of the footprint statements, in a module apart from their proofs

As a run's `NAME.Satisfiable`: `certify_sat%` of each statement of
Certify/Tests/Footprint/Statement.lean. -/

def Certified.TokFlat.Final.Satisfiable : Prop := certify_sat% Certified.TokFlat.Final.Statement
def Certified.TokNested.Final.Satisfiable : Prop := certify_sat% Certified.TokNested.Final.Statement
def Certified.TokPing.Final.Satisfiable : Prop := certify_sat% Certified.TokPing.Final.Statement
