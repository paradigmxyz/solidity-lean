import Certify.Tests.Backend.Toy.Certificate

/-! # The toy run's receipt without its companion

What `backend_receipt` generated before the receipt had a companion of its own: `Receipt` and
`receipt` only, beside the instance `Satisfiable`. The closure replay refuses it
(`Certify.Tests.Backend.ReceiptReplay`). Never imported beside `Toy.Receipt`. -/

open Lean Elab Command in
run_cmd do
  withScope Certify.Tests.Backend.Toy.scope do
    for cmd in ← Certify.Backend.receiptCommands Certify.Tests.Backend.Toy.names `spec_to_bytecode do
      elabCommand cmd
