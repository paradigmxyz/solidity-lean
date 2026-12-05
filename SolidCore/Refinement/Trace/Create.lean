import SolidCore.Refinement.Trace.World
import SolidCore.Refinement.Generic.CreateNode

/-!
# Call traces: the reply laws of creations

`World.ReplyOk` holds vacuously for CREATE and CREATE2 entries; `CreateReplyOk` is what every
creation outcome obeys, and `LawfulCreate` a strategy whose every creation outcome does. A statement
quantifies over strategies that are `Lawful` and `LawfulCreate`.

For a creation sent from `sent`, with `self` the creator's address as a word:

* no child (`noChild`): admissible anywhere; it changes nothing by construction. EthLib runs none when
  the creator lacks the value, holds the greatest nonce or is at the greatest depth.
* a child: its return data fits a word's size; it succeeds exactly when it created an address; on
  success the creator sees no return data; a CREATE2 that created `a` created EIP-1014's address of
  `self`, the salt and the init code (`CreateNode.create2Word`); on failure the creator's storage,
  transient storage and balance, every account's code and the logs are as sent, and its nonce is as
  sent or one more.

Why the failure law allows both nonces: EthLib raises the creator's nonce before it sends the message
(`launchCreate`), so a creation whose init code fails keeps the raise
(`AssembleTraceCreateMsg.processCreateMessage_outcome`: the state is the starting state, taken after
the raise), and so does a collision, which sends no message but answers 0. The run's strategy answers
off the run's prefix with the failed child that changes nothing (`TOut.fail`, nonce as sent), so the law
admits both. A weaker law only widens the strategies a statement covers.

Not stated here, and not used by any statement yet: that the created account holds the init code's
output as code (`AssembleTraceCreate.codeHash_of_deposit` on the bytes side), and anything of the
creator's state after a successful creation, which a reentrant constructor may change arbitrarily.
-/

namespace SolidCore.Refinement.Trace

open SolidCore.Solidity SolidCore.Solidity.Source EvmCompiler.Simulation SolidCore.Refinement

/-- **The reply laws of a creation** sent from `sent` by the contract at address word `self`. -/
def CreateReplyOk (self : Nat) (r : TReq) (sent : World') (o : TOut) : Prop :=
  r.kind.isCreate = true →
  match o with
  | .noChild _ => True
  | .child ok data post created =>
    data.length < 2 ^ 256 ∧
    (ok = true ↔ created.isSome = true) ∧
    (ok = true → data = []) ∧
    (∀ a s, created = some a → r.kind = .create2 → r.salt = some s →
      a = CreateNode.create2Word self s (bytesToByteArray r.input)) ∧
    (ok = false →
      (AccountState.of post).storage = (AccountState.of sent).storage ∧
      (AccountState.of post).transient = (AccountState.of sent).transient ∧
      (AccountState.of post).balance = (AccountState.of sent).balance ∧
      ((AccountState.of post).nonce = (AccountState.of sent).nonce ∨
        (AccountState.of post).nonce = (AccountState.of sent).nonce + 1) ∧
      CodeView.of post = CodeView.of sent ∧ logsOf post = logsOf sent)

/-- A strategy whose every creation outcome meets the creation laws. -/
def LawfulCreate (self : Nat) (σ : Strategy) : Prop :=
  ∀ h r sent, CreateReplyOk self r sent (σ h r sent)

/-- **The failed-child default meets the creation laws.** -/
theorem default_create_ok (self : Nat) (r : TReq) (sent : World') :
    CreateReplyOk self r sent (TOut.fail sent) := by
  intro _
  refine ⟨by simp, by simp, by simp, by simp, fun _ => ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩⟩

/-- A no-child outcome meets the creation laws. -/
theorem noChild_create_ok (self : Nat) (r : TReq) (sent : World') (why : NoChild) :
    CreateReplyOk self r sent (.noChild why) := fun _ => trivial

theorem σFail_lawfulCreate (self : Nat) : LawfulCreate self σFail :=
  fun _ r sent => default_create_ok self r sent

/-- Calls are outside the creation laws: every outcome of a call meets them. -/
theorem call_create_ok (self : Nat) {r : TReq} (hr : r.kind.isCreate = false) (sent : World')
    (o : TOut) : CreateReplyOk self r sent o := by
  intro h
  simp [hr] at h

/-- info: 'SolidCore.Refinement.Trace.default_create_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_create_ok

/-- info: 'SolidCore.Refinement.Trace.σFail_lawfulCreate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms σFail_lawfulCreate

/-- info: 'SolidCore.Refinement.Trace.call_create_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_create_ok

end SolidCore.Refinement.Trace
