import Certify.Tests.Backend.Toy.Receipt

/-! Tests of the generated toy receipt (`Certify.Tests.Backend.Toy.Receipt`): `receipt` proves
exactly `Receipt`, the receipt's `Statement`; its companion `satisfiable` proves exactly
`Satisfiable`, which is linked to that statement (`NonVacuity.holds`), as the closure replay
requires it beside the receipt; and the receipt's instance is its own, not the driver's companion
alone. -/

open Lean Elab Command Meta

namespace Certify.Tests.Backend.Receipt

/-- info: receipt : Receipt true, satisfiable : Satisfiable true -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let isOf (t s : Name) : Bool := match env.find? t with
    | some (.thmInfo i) => i.type == .const s []
    | _ => false
  logInfo m!"receipt : Receipt {isOf `ToyCertificate.receipt `ToyCertificate.Receipt}, satisfiable : Satisfiable {isOf `ToyCertificate.satisfiable `ToyCertificate.Satisfiable}"

-- The replayed statement states the receipt's proposition itself (its digest is the proposition's),
-- and it is the one the companion's instance is computed from.
/-- info: Receipt is Statement's proposition: true -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let some (.defnInfo r) := env.find? `ToyCertificate.Receipt | throwError "no Receipt"
  let some (.defnInfo st) := env.find? `ToyCertificate.Statement | throwError "no Statement"
  logInfo m!"Receipt is Statement's proposition: {r.value == st.value && !r.value.isConstOf `ToyCertificate.Statement}"

/-- info: holds, axioms within the three true -/
#guard_msgs in
run_cmd do
  match ← liftTermElabM (Certify.Audit.NonVacuity.holds `ToyCertificate) with
  | .ok axs => logInfo m!"holds, axioms within the three {axs.toList.all Certify.Audit.NonVacuity.threeAxioms.contains}"
  | .error (cls, why) => logInfo m!"{cls}: {why}"

-- The receipt's instance holds the published statement's, the stage match's binders and the
-- composition's: it is not the driver's companion alone.
/-- info: true -/
#guard_msgs in
run_cmd do
  let some (.defnInfo d) := (← getEnv).find? `ToyCertificate.Satisfiable | throwError "no Satisfiable"
  let consts := d.value.getUsedConstants
  logInfo m!"{consts.contains `EthLib.Execution.Evm.Message && consts.contains `LE.le}"

end Certify.Tests.Backend.Receipt
