import Certify.Tests.Backend.Toy.Certificate

/-! Tests of the backend's companions (`Certify.Backend.Companion`, `Certify.Backend.Inhabit`) on
the Lean-built toy run (`Certify.Tests.Backend.Toy`), through `proveCompanion`, the function the
backend parts call before they record any checked row:

* the toy composition's companion, declared by the prover in `Toy.Certificate`, holds: linked to
  its statement, with the three axioms at most;
* a statement whose hypothesis is `False`, and one whose hypotheses contradict each other, are
  refused as `nonvacuity_missing`, and nothing is declared;
* a namesake instance (`True`) is refused as `nonvacuity_failed` before any proof is tried, and a
  missing one as `nonvacuity_missing`;
* a proof with a `sorry` is refused, and nothing is declared;
* `certify_inhabitant%` builds a message of EthLib's, and refuses a proposition and an empty type. -/

open Lean Elab Command Meta EthLib.Base EthLib.Execution.Evm

namespace Certify.Tests.Backend.Companion

/-- `proveCompanion ns proof` in the toy certificate's scope: `ok`, or the refusal's class; and
whether `ns.satisfiable` is declared after it. -/
def attempt (ns : Name) (proof : Term) : CommandElabM Unit := do
  let r ← withScope Certify.Tests.Backend.Toy.scope (Certify.Backend.proveCompanion ns proof)
  let declared := (← getEnv).contains (ns ++ `satisfiable)
  match r with
  | .ok axs =>
    let bad := axs.toList.filter (!Certify.Audit.NonVacuity.threeAxioms.contains ·)
    logInfo m!"ok, declared {declared}, axioms within the three {bad.isEmpty}"
  | .error (cls, _) => logInfo m!"{cls}, declared {declared}"

/-- info: ok, axioms within the three true -/
#guard_msgs in
run_cmd do
  match ← liftTermElabM (Certify.Audit.NonVacuity.holds `ToyCertificate.spec_to_bytecode) with
  | .ok axs => logInfo m!"ok, axioms within the three {axs.toList.all Certify.Audit.NonVacuity.threeAxioms.contains}"
  | .error (cls, why) => logInfo m!"{cls}: {why}"

/-- info: nonvacuity_missing, declared false -/
#guard_msgs in
run_cmd do
  attempt `ToyCertificate.Vacuous (← `(by
    delta _root_.ToyCertificate.Vacuous.Satisfiable
    obtain ⟨msg, hcode⟩ : ∃ msg : Message .fusaka, msg.code = ToyAdapter.runtime :=
      ⟨{ (certify_inhabitant% (Message .fusaka)) with code := ToyAdapter.runtime }, rfl⟩
    certify_backend_sat [hcode] with [msg]))

/-- info: nonvacuity_missing, declared false -/
#guard_msgs in
run_cmd do
  attempt `ToyCertificate.Contradictory (← `(by
    delta _root_.ToyCertificate.Contradictory.Satisfiable
    certify_backend_sat [Nat.le_refl 0] with [(0 : Nat), (1 : Nat)]))

/-- info: nonvacuity_failed, declared false -/
#guard_msgs in
run_cmd do
  attempt `ToyCertificate.Namesake (← `(trivial))

/-- info: nonvacuity_missing, declared false -/
#guard_msgs in
run_cmd do
  attempt `ToyCertificate.Missing (← `(by exact ⟨0, by decide⟩))

-- A proof with a sorry: refused before anything is declared.
/-- info: nonvacuity_missing, declared false -/
#guard_msgs(info) in
run_cmd do
  attempt `ToyCertificate.Contradictory (← `(by sorry))

/-! ## `certify_inhabitant%` -/

/-- info: 0 -/
#guard_msgs in
#eval ({ (certify_inhabitant% (Message .fusaka)) with code := ToyAdapter.runtime } : Message .fusaka).gas

/-- error: certify_inhabitant%: False is a proposition -/
#guard_msgs in
example : Unit := (fun (_ : False) => ()) (certify_inhabitant% False)

/-- error: certify_inhabitant%: no value of Empty is built from an instance or a constructor -/
#guard_msgs in
example : Empty := certify_inhabitant% Empty

end Certify.Tests.Backend.Companion
