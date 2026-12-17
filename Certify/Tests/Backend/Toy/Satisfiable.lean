import Certify.Tests.Backend.Toy.Statement
import Certify.Audit.NonVacuity

/-! # The toy run's instances: each statement's, as the run's plan writes
them, in a module that sees only the statements; and a namesake (`True`) for a refusal. -/

def Certified.toy.Final.Satisfiable : Prop := certify_sat% Certified.toy.Final.Statement
def ToyCertificate.spec_to_bytecode.Satisfiable : Prop := certify_sat% ToyCertificate.spec_to_bytecode.Statement
def ToyCertificate.Satisfiable : Prop := certify_sat% ToyCertificate.Statement
def ToyCertificate.Vacuous.Satisfiable : Prop := certify_sat% ToyCertificate.Vacuous.Statement
def ToyCertificate.Contradictory.Satisfiable : Prop := certify_sat% ToyCertificate.Contradictory.Statement
def ToyCertificate.Namesake.Satisfiable : Prop := True
