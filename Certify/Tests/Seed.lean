import Certify.Translation.Seed
import Verify.Spec.TreeFrom

/-! Regression tests for untrusted witness search. Only the rechecked
witness, not the search trace or these tests, is used in a proof. -/

namespace Certify.Tests.Seed

open SolarTV SolidCore.Spec Certify.Translation

private def sample (types : List Ty) (terms : List Term) : Option Seed :=
  Seed.find? (ctxAt 0x2000 0) types terms

private def balance : Term := .load (.slot 1) (.lit 0) 32 (.uint 256)
private def constraints : List Term :=
  [.bin .ge (.arg 0) (.lit 10000), .bin .eq (.arg 1) (.lit 25),
   .bin .ge balance (.bin .add (.arg 0) (.arg 1))]
private def debit := sample [.uint 256, .uint 256]

#guard debit constraints == some ⟨[10000, 25], [(1, 10025)]⟩
#guard debit constraints.reverse == some ⟨[10000, 25], [(1, 10025)]⟩
#guard debit [.bin .and (.bin .gt (.arg 0) (.lit 42)) (.bin .lt (.arg 0) (.lit 43))] == none
#guard debit [.bin .lt (.arg 0) (.arg 1)] == some ⟨[0, 1], []⟩
#guard debit [.bin .eq (.bin .sub (.arg 1) (.lit 2)) (.lit 433)] == some ⟨[0, 435], []⟩

-- Both repairs must survive in the single packed slot.
private def field (i : Int) : Term := .load (.slot 7) (.lit i) 1 (.uint 8)
#guard sample [] [.bin .eq (field 1) (.lit 41), .bin .eq (field 0) (.lit 67)] ==
  some ⟨[], [(7, 41 * 256 + 67)]⟩
#guard sample [] [.bin .eq (field 0) (.lit 256)] == none
#guard sample [.uint 8] [.bin .gt (.arg 0) (.lit 255)] == none
#guard sample [.fixedBytes 1] [.bin .eq (.arg 0) (.lit 187)] ==
  some ⟨[187 * 2 ^ 248], []⟩
#guard sample [.int 16] [.bin .eq (.arg 0) (.lit (-7))] == some ⟨[2 ^ 256 - 7], []⟩

end Certify.Tests.Seed
