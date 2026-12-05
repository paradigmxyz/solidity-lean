import Certify.SpecConnect.FootprintMemo

/-! # `footprint_sep`: the footprint premise one keccak256 evaluation per kernel check

* `approveZero`: `approve(0, 0)`'s premise from the fixed caller with the allowance mapping of mappings
  at slot 1, by `footprint_sep`: its proof is `callFootprintSep_of_memo` (a table of the
  footprint's images, each a `decide +kernel` lemma of its own, and the check at the table), not
  `callFootprintSep_of_check`, and it rests on the three axioms.
* Controls: a table with an image that is not keccak256's has no `MemoOk` (the kernel refuses it, so
  `callFootprintSep_of_memo` cannot take it); `keccakMemo` of such a table is not keccak256; and
  `footprint_sep` refuses a call that is not closed, and a goal that is not a footprint premise.
-/

namespace Certify.Tests.FootprintMemo

open SolidCore.Spec

/-- `approve(0, 0)` (selector 0x095ea7b3). -/
def approveZero : SolarTV.Call :=
  { calldata := SolidCore.Refinement.Abi.calldata 157198259 (List.replicate 2 0), callvalue := 0, storage := [] }

set_option maxHeartbeats 4000000 in
theorem approveZero_sep : CallFootprintSep 8192 [(157198259, [0], [], [1])] approveZero := by
  footprint_sep

/-- info: 'Certify.Tests.FootprintMemo.approveZero_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms approveZero_sep

open Lean in
-- The proof is the table's, not one kernel evaluation of the whole check.
#eval show MetaM Unit from do
  let some (.thmInfo t) := (← getEnv).find? ``approveZero_sep | throwError "no approveZero_sep"
  let used := t.value.getUsedConstants
  unless used.contains ``callFootprintSep_of_memo do
    throwError "approveZero_sep is not proved by callFootprintSep_of_memo: {used}"
  if used.contains ``callFootprintSep_of_check then
    throwError "approveZero_sep is proved by callFootprintSep_of_check"

/-- Control: an image that is not keccak256's has no `MemoOk`. -/
theorem not_memoOk_wrong : ¬ MemoOk [([0], 0)] := fun h => absurd h.1 (by decide +kernel)

/-- Control: `keccakMemo` of a wrong table is not keccak256, so the check at it says nothing of
keccak256 without `MemoOk`. -/
theorem keccakMemo_wrong_ne : keccakMemo [([0], 0)] ≠ keccakWord := fun h =>
  absurd (congrFun h [0]) (by decide +kernel)

/-- error: footprint_sep: the call is not closed: CallFootprintSep 8192 [] c -/
#guard_msgs in
example (c : SolarTV.Call) : CallFootprintSep 8192 [] c := by footprint_sep

/-- error: footprint_sep: the goal is not CallFootprintSep a tbl call: True -/
#guard_msgs in
example : True := by footprint_sep

end Certify.Tests.FootprintMemo
