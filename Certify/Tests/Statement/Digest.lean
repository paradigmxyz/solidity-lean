import Certify.Statement.Command

/-! # The statement part's `statement_sha256`

The digest `certify_statement`'s report probes and `statement-record` prints is the digest of the
canonical printing of the statement's value (`Certify.Audit.Canon`), the one the replay receipt's
and check-final's `statement_sha256` carry: equal for one statement, different for another, and
refused for a run whose `Statement` is not a definition. -/

namespace Certified.digestA.Final
def Statement : Prop := ∀ p : Prop, p ∨ ¬p
end Certified.digestA.Final

namespace Certified.digestB.Final
def Statement : Prop := ∀ p : Prop, p → p
end Certified.digestB.Final

namespace Certified.digestC.Final
theorem Statement : True := trivial
end Certified.digestC.Final

namespace Certify.Tests.Statement.Digest

open Lean Elab Command Certify.Statement

run_cmd do
  let env ← getEnv
  let some (.defnInfo d) := env.find? ``Certified.digestA.Final.Statement | throwError "no statement"
  let .ok a := statementSha256 env `Certified.digestA.Final | throwError "no digest of digestA"
  let .ok b := statementSha256 env `Certified.digestB.Final | throwError "no digest of digestB"
  unless a == Certify.Audit.digest (Certify.Audit.canon false d.value) do
    throwError "the probe is not the canonical printing's digest"
  unless some a == Certify.Audit.statementSha256? env `Certified.digestA.Final.Statement do
    throwError "the probe is not the replay receipt's and check-final's digest"
  unless a.length == 64 && a != b do throwError "one digest for two statements: {a} {b}"
  if (statementSha256 env `Certified.digestC.Final).toBool then
    throwError "a digest of a Statement that is not a definition"
  if (statementSha256 env `Certified.digestD.Final).toBool then
    throwError "a digest of a run without a Statement"

end Certify.Tests.Statement.Digest
