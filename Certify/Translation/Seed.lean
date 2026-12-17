import Certify.SpecConnect.Search

/-!
# Joint arguments and initial storage for a policy

Enumerating small words misses preconditions that tie several arguments
to one another and to a stored balance. Project a violated comparison
onto either side, recomputing dependent expressions after every change.
This is bounded discovery, not an unsatisfiability test. Neither the
projection nor the evaluator here belongs to the checked proposition.
-/

namespace Certify.Translation

open SolarTV SolidCore.Spec SpecConnectSearch

structure Seed where
  args : List Nat
  storage : List (Nat × Nat)
  deriving BEq, Inhabited

namespace Seed

def environment (ctx : Ctx) (types : List Ty) (x : Seed) : Option Env := do
  let decoded ← decodeWords types x.args
  let pre : State := ⟨slotValue x.storage, Ghost.zero, 0⟩
  return mkEnv ctx decoded [] pre pre

private def replace (types : List Ty) (x : Seed) (e : Env) : Term → Int → Option Seed
  | .arg i, value => do
    let ty ← types[i]?
    let word := match ty with
      | .fixedBytes n => toWord value * 2 ^ (8 * (32 - n))
      | _ => toWord value
    guard (ty.ofWord word == some value)
    return {x with args := x.args.set i word}
  | .load p off n ty, value => do
    let k ← slot e p
    let i ← ev e off
    guard (0 < n && 0 ≤ i && i.toNat + n ≤ 32)
    let low := 2 ^ (8 * i.toNat)
    let width := 2 ^ (8 * n)
    let raw := toWord value % width
    guard (ty.ofBits raw == value)
    let old := slotValue x.storage k
    let word := old % low + low * (raw + width * (old / low / width))
    return {x with storage := (k, word) :: x.storage.filter (fun kv => kv.1 != k)}
  | .old t, v => replace types x {e with inOld := true} t v
  | .un .neg t, v => replace types x e t (-v)
  | .bin .add a (.lit k), v => replace types x e a (v - k)
  | .bin .sub a (.lit k), v => replace types x e a (v + k)
  | _, _ => none

private def boundaries (op : BinOp) (y : Int) : List Int :=
  match op with
  | .eq | .le | .ge => [y]
  | .lt => [y - 1]
  | .gt => [y + 1]
  | .ne => [y + 1, y - 1]
  | _ => []

private def swap : BinOp → BinOp
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | op => op

private def edits (types : List Ty) (x : Seed) (e : Env) : Term → List Seed
  | .bin .and a b =>
    if ev e a == some 0 then edits types x e a else edits types x e b
  | .bin .or a b => edits types x e a ++ edits types x e b
  | .bin op a b =>
    let trySide := fun (lhs rhs : Term) (cmp : BinOp) =>
      match ev e rhs with
      | some y => (boundaries cmp y).filterMap (replace types x e lhs)
      | none => []
    trySide a b op ++ trySide b a (swap op)
  | t => (replace types x e t 1).toList

/-- Try both repairs before following a longer chain. A bounded queue
also stops contradictory predicates from cycling between assignments. -/
def find? (ctx : Ctx) (types : List Ty) (tests : List Term) : Option Seed := Id.run do
  let mut seen := []
  let mut queue := [Seed.mk (List.replicate types.length 0) []]
  for _ in [:64] do
    let x :: rest := queue | break
    queue := rest
    if seen.contains x then continue
    seen := x :: seen
    let some e := environment ctx types x | continue
    if allC e tests == some true then return some x
    let some failed := tests.find? (fun t => ev e t == some 0) | continue
    let next := (edits types x e failed).filter fun y => !seen.contains y && !queue.contains y
    queue := (queue ++ next).take 64
  return none

end Seed
end Certify.Translation
