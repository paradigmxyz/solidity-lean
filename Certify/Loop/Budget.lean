import Lean

/-!
# The budgets of the loop and recursion proofs

A command that states a proof may give it a budget of its own (heartbeats, recursion depth), but
only below the limit in force: the request's `lean` limits, which `Certify.runPart` sets for
every part, or Lean's options outside a part. A budget never raises a limit; a proof that needs
more is given it by its request (or, in a test, by the test module's own options).
-/

namespace Certify.Loop

open Lean Elab Command

/-- A proof's heartbeat budget: its own, never above the limit in force `cur`. A limit of 0 is
none, for the limit in force and for the proof's own budget alike, so the budget is then the other
one: a proof's own 0 under a finite limit is that limit, never no limit. -/
def heartbeatBudgetOf (own cur : Nat) : Nat :=
  if cur == 0 then own else if own == 0 then cur else min own cur

/-- A proof's heartbeat budget under the limit in force (`heartbeatBudgetOf`). -/
def heartbeatBudget (own : Nat) : CommandElabM Nat := do
  return heartbeatBudgetOf own (maxHeartbeats.get (← getOptions))

/-- A proof's recursion-depth budget: its own, never above the depth in force. -/
def recDepthBudget (own : Nat) : CommandElabM Nat := do
  return min own (maxRecDepth.get (← getOptions))

/-! ## The loop command lines' budget -/

/-- A loop command line's heartbeats (in thousands, as `maxHeartbeats` and a request's `lean.heartbeats`)
when it gives no `--heartbeats N`: the default of a request's stage proofs. -/
def cliHeartbeatsDefault : Nat := 2000000

/-- The value of `--heartbeats N`: a positive decimal, in thousands. `0`, which Lean reads as no limit,
is refused. -/
def cliHeartbeatsOf (n : String) : Except String Nat :=
  match n.toNat? with
  | some 0 => .error "--heartbeats takes a positive number (thousands of heartbeats), not 0"
  | some k => .ok k
  | none => .error s!"--heartbeats takes a positive number (thousands of heartbeats), not {n}"

/-- Takes `--heartbeats N` out of a command line: its value (or `cliHeartbeatsDefault`) and the other
arguments, in order. -/
def cliHeartbeats (args : List String) : Except String (Nat × List String) :=
  go args none #[]
where
  go : List String → Option Nat → Array String → Except String (Nat × List String)
  | [], hb, acc => .ok (hb.getD cliHeartbeatsDefault, acc.toList)
  | ["--heartbeats"], _, _ => .error "--heartbeats takes a positive number (thousands of heartbeats)"
  | "--heartbeats" :: n :: r, _, acc => do go r (some (← cliHeartbeatsOf n)) acc
  | a :: r, hb, acc => go r hb (acc.push a)

/-- The context a loop command line evaluates its entry in: at most `hb` thousand heartbeats, counted
from now, so the modules it imported before do not count. A command line has no enclosing limit:
this is its only one. -/
def cliContext (fileName : String) (hb : Nat) : IO Core.Context := do
  return { fileName, fileMap := default, maxHeartbeats := hb * 1000,
           initHeartbeats := ← IO.getNumHeartbeats }


end Certify.Loop
