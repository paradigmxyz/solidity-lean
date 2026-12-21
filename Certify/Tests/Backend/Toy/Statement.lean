import EthLib.Execution.Evm.Machine.Frame
import Certify.Backend.Statement

/-! # A run with a backend, built in Lean: the propositions

A stand-in for a run whose backend proof composes with its published statement, small enough for
the tests of the backend's companions (`Certify.Tests.Backend.Companion`) and for the closure replay
of a generated receipt (`Certify.Tests.Backend.ReceiptReplay`): the driver's published statement and
runtime bytes (`Certified.toy.Final`), an adapter namespace with its runtime and `stage_match`
(`ToyAdapter`), and the composition's proposition `ToyCertificate.spec_to_bytecode.Statement`, whose
hypotheses are a message of EthLib's (its code the runtime bytes) and a gas within a limit. The
receipt's proposition `ToyCertificate.Statement` is the generator's (`Certify.Backend.receiptStatement`).
Beside them, propositions whose hypotheses cannot all hold, for the refusals. -/

open EthLib.Base EthLib.Execution.Evm

namespace Certified.toy.Final

def runtimeBytes : List Nat := [96, 0]

def Statement : Prop := ∀ n : Nat, n < 3 → n + 0 = n

end Certified.toy.Final

namespace ToyAdapter

def runtime : ByteArray := ⟨#[96, 0]⟩

theorem stage_match (msg : Message .fusaka) (oracle : Nat) (storage : List (Nat × Nat)) (journal : Nat) :
    msg.code.size + oracle * 0 + storage.length * 0 + journal * 0 = msg.code.size := by
  simp

end ToyAdapter

namespace ToyCertificate

/-- The composition: a message whose code is the runtime bytes, and a gas within a limit. -/
def spec_to_bytecode.Statement : Prop :=
  ∀ (msg : Message .fusaka), msg.code = ToyAdapter.runtime → ∀ (limit gas : Nat), gas ≤ limit →
    ∃ o : Nat, o = gas

/-- A hypothesis that never holds. -/
def Vacuous.Statement : Prop :=
  ∀ (msg : Message .fusaka), msg.code = ToyAdapter.runtime → False → msg.code.size = 2

/-- Hypotheses that never hold together. -/
def Contradictory.Statement : Prop :=
  ∀ (limit gas : Nat), gas ≤ limit → limit < gas → gas = gas

/-- The same, with a namesake companion (`True`). -/
def Namesake.Statement : Prop :=
  ∀ (limit gas : Nat), gas ≤ limit → limit < gas → gas = gas

/-- A statement whose companion's instance is never defined. -/
def Missing.Statement : Prop := ∀ n : Nat, n < 2 → n = n

end ToyCertificate

/-- The names the toy run gives the generator. -/
def Certify.Tests.Backend.Toy.names : Certify.Backend.CertNames :=
  { final := `Certified.toy.Final, lowering := `Certified.toy.Lowering, adapter := `ToyAdapter,
    fork := `EthLib.Base.Fork.fusaka }

/-- The scope the toy's generated commands are elaborated in: the certificate's namespace and the
adapter's opens, as the backend parts' (`Certify.Backend.certOpens`). -/
def Certify.Tests.Backend.Toy.scope (sc : Lean.Elab.Command.Scope) : Lean.Elab.Command.Scope :=
  { sc with currNamespace := `ToyCertificate, openDecls := Certify.Backend.certOpens `ToyAdapter }

open Lean Elab Command in
run_cmd do
  let cmd ← Certify.Backend.receiptStatement Certify.Tests.Backend.Toy.names `spec_to_bytecode
  withScope Certify.Tests.Backend.Toy.scope (elabCommand cmd)
