import Certify.Translation.Entry

/-! Discovery is optional; a supplied proposal is not. Keep its query,
solver provenance and values distinct from the proposition to be proved. -/

namespace Certify.Tests.Advice
open Lean Certify.Translation Certify.Translation.Advice

private def digest := Certify.Sha256.hexDigest "test".toUTF8
private def answer : Answer :=
  { query := digest, solver := digest, proposer := digest, engine := "spacer",
    invariant := ⟨#[.le (.arg 1) (.arg 0)], .bin .sub (.arg 0) (.arg 1)⟩ }

#guard (answer.check "test").isOk
#guard !(answer.check "other").isOk
#guard !(({ answer with engine := "trusted" } : Answer).check "test").isOk
#guard !(({ answer with solver := "/bin/sh" } : Answer).check "test").isOk
#guard !(({ answer with proposer := "" } : Answer).check "test").isOk

private def input (a : Answer) : Request := ⟨"origin", digest, some [⟨42, a⟩], false, none⟩
private def saved := Store.inputList [input answer]
private def changed := { answer with invariant := { answer.invariant with measure := .arg 1 } }
private def reopen : Except String (List Request) := do
  Request.batch (← Certify.Schema.parseDocument (String.fromUTF8! saved))

#guard saved != Store.inputList [input changed]
#guard saved != Store.inputList [⟨"origin", digest, none, false, none⟩]
#guard (reopen.map Store.inputList).toOption == some saved
#guard ((prepared "prepared-input: {\"file\":\"staged\",\"sha256\":\"x\"}\nPREPARED: ok\n").map
  (·.hints.isNone)).toOption == some true

private def findDef (name : Name) (value : Expr) : Binding.Lookup := fun n =>
  if n == name then
    some (.defnInfo {
      name, levelParams := [], value, type := mkConst ``Nat,
      safety := .safe, hints := .abbrev })
  else none

-- Proof producers may change their candidates, but cannot
-- re-label a proof of one invariant as a proof of another.
#guard (check [(`lhs, toExpr 3)] (findDef `lhs (toExpr 3))).isOk
#guard !(check [(`lhs, toExpr 3)] (findDef `lhs (toExpr 4))).isOk
#guard !(check [(`lhs, toExpr 3)] (findDef `rhs (toExpr 3))).isOk

end Certify.Tests.Advice
