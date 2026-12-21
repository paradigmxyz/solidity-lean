import Verify.LoopSource.Invariant.Seqs

/-!
# Propose the header, step and exit of a source loop

Shared by the source invariant generator and the checked compiler. These
functions suggest data only. No finite sample, timeout or failure can
establish a source equation or discharge a sequent.
-/

namespace Verify.LoopSource.Invariant.GenWhile
open SolidCore.Solidity.Source SolidCore.Refinement.Generic SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Equiv

/-! ## Proposing the loop's data -/

/-- The state, condition and body at the first `while` loop, walking the statements as
`eraseWhile` does (a block pushes a scope and pops it after; a statement before the loop must erase
by `eraseStep` to guards before one normal end); `.inr S`: the list ends normally in `S`. -/
def findLoop (E : EraseEnv) (k : Nat) : Nat → List Stmt → SymState →
    Option (Sum (SymState × Expr × Stmt) SymState)
  | 0, _, _ => none
  | _ + 1, [], S => some (.inr S)
  | n + 1, s :: rest, S =>
    match s with
    | .whileLoop c b => some (.inl (S, c, b))
    | .block ss =>
      match findLoop E k n ss S.push with
      | some (.inl x) => some (.inl x)
      | some (.inr S') => findLoop E k n rest S'.pop
      | none => none
    | s => do
      let b ← eraseStep E k s S
      let (_, S') ← splitG b
      findLoop E k n rest S'

/-- The words fresh word `j` steps to and holds before the loop, as lists. -/
def stepsOf (wd : WhileData) : List WExpr := (List.range wd.len).map wd.step
def initsOf (wd : WhileData) : List WExpr := (List.range wd.len).map wd.θ0

/-- The data the statement gives at the state `S1`, with no exit words yet. -/
def dataOf (E : EraseEnv) (S1 : SymState) (cnd : Expr) (body : Stmt) : Except String WhileData := do
  let wd0 : WhileData := { S1, slots := [], k := 0, c := .lit 0, gs := [], S2 := S1, exit := [] }
  let H := wd0.H E
  let c ← match eraseExpr E.fields H cnd with
    | some ([], c) => pure c
    | some (_ :: _, _) => throw "the loop's condition has overflow guards: the while route takes a condition that erases with none"
    | none => throw "the loop's condition does not erase at the header"
  let some (k, gs, S2) := (List.range 65).findSome? fun k => do
      let b ← eraseStep E k body H
      let (gs, S2) ← splitG b
      pure (k, gs, S2)
    | throw "the loop's body does not erase at the header to overflow guards before one normal end (eraseStep: x++, x--, assignments, no nested loop, break, continue, return or revert)"
  let wd := { wd0 with k, c, gs, S2 }
  if S2 != instS (wd.base E) wd.len wd.step H then
    throw "the body's end is not the header with its own words (the loop writes storage or declares a local outside a block)"
  pure wd

/-- The header words after at most `m` concrete iterations from the words `v`. -/
def iter (E : EraseEnv) (wd : WhileData) (ρ : Val) : Nat → List Nat → Option (List Nat)
  | 0, _ => none
  | m + 1, v =>
    let σ := extV ρ (wd.base E) wd.len (fun j => v.getD j 0)
    if wd.c.eval σ = 0 then some v
    else if wd.gs.any (fun g => g.eval σ != 0) then none
    else iter E wd ρ m (stepsOf wd |>.map (·.eval σ))

/-- The header words the loop ends with from the call `ρ`: `none` when a guard fires or the loop
runs longer than `fuel`. -/
def simulate (E : EraseEnv) (wd : WhileData) (ρ : Val) (fuel : Nat) : Option (List Nat) :=
  iter E wd ρ fuel (initsOf wd |>.map (·.eval ρ))

/-- The header words after exactly `m` steps from the call `ρ` (stopping at the exit). -/
def stepN (E : EraseEnv) (wd : WhileData) (ρ : Val) : Nat → List Nat → List Nat
  | 0, v => v
  | m + 1, v =>
    let σ := extV ρ (wd.base E) wd.len (fun j => v.getD j 0)
    if wd.c.eval σ = 0 || wd.gs.any (fun g => g.eval σ != 0) then v
    else stepN E wd ρ m (stepsOf wd |>.map (·.eval σ))

/-- Small calls of `n` argument words. For larger interfaces vary one
coordinate at a time instead of constructing a Cartesian power. -/
def smallCalls (n : Nat) : List Val :=
  let ws : List Nat := [0, 1, 2, 3, 5, 9]
  let argss := if n ≤ 2 then
      (List.range n).foldr (fun _ acc => ws.flatMap fun w => acc.map (w :: ·)) [[]]
    else ws.flatMap fun w => List.replicate n w ::
      (List.range n).map fun j => (List.replicate n 0).set j w
  argss.map fun as => { args := as, store := fun _ => 0, hash := fun _ _ => 0, caller := 0 }

/-- **The exit words**, fitted to concrete runs: for each fresh word, the first candidate (its word
before the loop, the other words before the loop, `0`, `1`, the call's words) that every
terminating run ends with. -/
def exitOf (E : EraseEnv) (wd : WhileData) : Except String (List WExpr) := do
  let calls := smallCalls (wd.base E)
  let runs := calls.filterMap fun ρ =>
    (simulate E wd ρ 64).map fun v => (ρ, v)
  if runs.length < min 3 calls.length then
    throw s!"only {runs.length} small calls end the loop within 64 iterations: no exit words to fit"
  let cands (j : Nat) : List WExpr :=
    [wd.θ0 j] ++ initsOf wd ++ [.lit 0, .lit 1] ++ (List.range (wd.base E)).map WExpr.arg
  (List.range wd.len).mapM fun j =>
    match (cands j).find? fun e => runs.all fun (ρ, v) => e.eval ρ == v.getD j 0 with
    | some e => pure e
    | none => throw s!"no candidate exit word fits header word {j} on every concrete run"

end Verify.LoopSource.Invariant.GenWhile
