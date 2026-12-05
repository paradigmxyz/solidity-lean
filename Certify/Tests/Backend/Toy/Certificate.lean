import Certify.Tests.Backend.Toy.Final
import Certify.Backend.Certificate

/-! # The toy run's composition and its companion, through the part's prover

The composition is proved by hand (the toy has no backend to compose with); its companion is
`Certify.Backend.proveCompanion`'s, as `backend_certificate` declares it: linked to its statement,
proved at a message built by `certify_inhabitant%` whose code is the runtime bytes, and holding with
the three axioms. -/

open EthLib.Base EthLib.Execution.Evm

namespace ToyCertificate

def oracle : Nat := 0

def journal0 : Nat := 0

theorem runtime_bytes : ToyAdapter.runtime.data.toList.map (·.toNat) = Certified.toy.Final.runtimeBytes := by
  decide

theorem spec_to_bytecode : spec_to_bytecode.Statement := fun _ _ _ gas _ => ⟨gas, rfl⟩

end ToyCertificate

/-- The toy composition's companion proof, as the part's: a message whose code is the runtime
bytes, a gas within a limit, closed by `certify_backend_sat`. -/
def Certify.Tests.Backend.Toy.mainProof : Lean.Elab.Command.CommandElabM Lean.Term :=
  `(by
      delta _root_.ToyCertificate.spec_to_bytecode.Satisfiable
      obtain ⟨msg, hcode⟩ : ∃ msg : Message .fusaka, msg.code = ToyAdapter.runtime :=
        ⟨{ (certify_inhabitant% (Message .fusaka)) with code := ToyAdapter.runtime }, rfl⟩
      certify_backend_sat [hcode, Nat.le_refl 0] with [msg, (0 : Nat)])

open Lean Elab Command in
run_cmd do
  let r ← withScope Certify.Tests.Backend.Toy.scope do
    Certify.Backend.proveCompanion `ToyCertificate.spec_to_bytecode (← Certify.Tests.Backend.Toy.mainProof)
  if let .error (cls, why) := r then throwError "{cls}: {why}"
