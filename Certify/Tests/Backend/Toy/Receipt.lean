import Certify.Tests.Backend.Toy.Certificate

/-! # The toy run's receipt, generated

`Receipt`, `receipt` and the receipt's companion `satisfiable : Satisfiable`, each from the generator
`backend_receipt` runs (`Certify.Backend.receiptCommands`, `receiptSatProof`, `proveCompanion`): the
module the closure replay of a generated receipt replays (`Certify.Tests.Backend.ReceiptReplay`). -/

open Lean Elab Command in
run_cmd do
  let n := Certify.Tests.Backend.Toy.names
  withScope Certify.Tests.Backend.Toy.scope do
    for cmd in ← Certify.Backend.receiptCommands n `spec_to_bytecode do
      elabCommand cmd
    match ← Certify.Backend.proveCompanion `ToyCertificate
        (← Certify.Backend.receiptSatProof n `ToyCertificate `spec_to_bytecode) with
    | .ok _ => pure ()
    | .error (cls, why) => throwError "{cls}: {why}"
