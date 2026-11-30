import Certify.SpecConnect.Part
import Certify.Tests.SpecConnectRefute

/-!
# The spec connection's report

The report of a run with a refutation (the false-ensures `Events` bundle of
Certify/Tests/SpecConnectRefute.lean) names the refutation's declaration, which exists, with its
statement and axioms.
-/

open Lean Elab Command Certify.Schema Certify.SpecConnect

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
#eval show CommandElabM Unit from do
  let cfg : Config :=
    { «namespace» := `SolidCore.Refinement.Solar.Events, bundle := `Certify.Tests.badEvents,
      «using» := #[`SolidCore.Refinement.Solar.Events.digest_eq], ghostFixed := true }
  let mod := `Certify.Tests.BadEventsReport
  let (_, s) ← (runSpec mod cfg).run { log := false }
  let ts := (← reportOf mod s).filter (·.status == .refuted)
  unless ts.size == 1 do throwError "expected one refutation, got {ts.map (·.name)}"
  for t in ts do
    unless t.name == "Certify.Tests.BadEventsReport.transfer_meets0_refuted" && (← getEnv).contains t.name.toName do
      throwError "the report names {t.name}"
    unless t.axioms == #["propext", "Classical.choice", "Quot.sound"] && t.statement.isSome do
      throwError "the report gives {t.name} the axioms {t.axioms} and the statement {t.statement}"
