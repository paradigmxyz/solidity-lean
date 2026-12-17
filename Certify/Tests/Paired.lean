import Certify.Translation.PairSpecProof

/-!
An exit guess must not imply termination or bypass a failed guard. Check
the difference between (a) a concrete live witness and (b) a postcondition
that must hold for all initial values and arbitrary header words.
-/

namespace Certify.Tests.Paired
open Certify.Translation.Paired Certify.Translation.Policy
open SolidCore.Refinement.Generic Verify.LoopSource.Invariant
open SolidCore.Spec

private def localWord (x : WExpr) : SymState :=
  { scopes := [[("i", x)]], writes := [], logs := [] }

private def inc : WExpr := .bin .add (.arg 1) (.lit 1)
private def overflow : WExpr := .bin .lt inc (.arg 1)
private def rise : WhileData :=
  { S1 := localWord (.arg 0), slots := [], k := 1
    c := .bin .lt (.arg 1) (.lit 7), gs := [overflow], S2 := localWord inc, exit := [] }

private def call (i : Nat) : Val := ⟨[i], fun _ => 0, fun _ _ => 0, 0⟩
private def ok : Tree := .halt true [] [] []
private def fail : Tree := .halt false [] [] []

#guard trends 1 rise == [.le (.arg 0) (.arg 1)]
#guard (trends 1 { rise with gs := [] }).isEmpty
#guard (trends 1 { rise with gs := [.bin .lt inc (.lit 1)] }).isEmpty
#guard trends 1 { rise with S2 := localWord (.arg 1) } == [.eq (.arg 1) (.arg 0)]
#guard (invariantGoals 1 rise (trends 1 rise)).length == 2

-- Ending on the last header needs a positive budget. There is no
-- success when the witness is unfinished or the exit itself reverts.
#guard !succeeds rise 1 ok 0 (call 7)
#guard succeeds rise 1 ok 1 (call 7)
#guard !succeeds rise 1 ok 3 (call 4)
#guard succeeds rise 1 ok 4 (call 4)
#guard !succeeds rise 1 fail 4 (call 4)

private def wraps : WhileData := { rise with c := .lit 1 }
private def finish : Tree := .ite overflow fail ok
#guard !succeeds wraps 1 finish 4 (call (2^256 - 2))

open Verify.LoopSource.Equiv

private def spec : FnSpec :=
  { name := "C.run", selector := 10, params := [.uint 256], rets := [],
    payable := false, requires := [], succeedsIf := [],
    ensures := [.bin .ge (.load (.slot 0) (.lit 0) 32 (.uint 256)) (.arg 0)] }

private def bundle : Bundle :=
  ⟨{ name := "C", fns := [], ghosts := [], invariants := [], specs := [spec] }, 0⟩

private def bounds : List Inv.F := [.le (.arg 0) (.arg 1)]
private def result : Tree := .halt true [] [(.lit 0, .arg 1)] []

-- The caller supplied one word, not two. Slot zero receives the first extra
-- header word. Its bound, rather than any particular exit value, suffices.
set_option maxHeartbeats 1200000 in
theorem post : MeetsExit bundle spec 1 bounds result := by
  certify_exit [result, bounds, spec, bundle, SolidCore.Spec.ctxAt]

/-- info: 'Certify.Tests.Paired.post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms post

private def untilZero : Tree := .ite (.arg 1) fail result
private def same : List Inv.F := [.eq (.arg 1) (.arg 0)]
private def zero : FnSpec := { spec with succeedsIf := [.bin .eq (.arg 0) (.lit 0)] }

-- A success promise needs its own proof. The very same tree can fail
-- at any nonzero input. The header fact cannot be dropped.
set_option maxHeartbeats 1200000 in
theorem live : SucceedsExit bundle zero 1 same untilZero := by
  certify_exit_success [untilZero, result, fail, zero, spec, same, bundle, SolidCore.Spec.ctxAt]

/-- info: 'Certify.Tests.Paired.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms live

end Certify.Tests.Paired
