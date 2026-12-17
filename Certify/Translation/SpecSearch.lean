import Certify.Translation.SpecVC
import Certify.Translation.Seed

/-!
# Propose non-vacuity witnesses

Bounded search over concrete inputs and hypothetical bad outputs. A
candidate must independently reduce to true under `Witness.check`. Failing
to find one does not prove that a precondition is unsatisfiable.
-/

namespace Certify.Translation.Policy
open SolarTV SolidCore.Refinement SolidCore.Spec SpecConnectSearch

/-- Pick the comparison boundaries occurring in the policy as well as
the small generic examples. In particular, a live region need not contain
a small integer. These candidates play no part in checking a witness. -/
private def constants : Term → List Nat
  | .lit v => [toWord v]
  | .bin _ x y => constants x ++ constants y
  | .ite c x y => constants c ++ constants x ++ constants y
  | .un _ x | .old x | .shl x _ | .shr x _ => constants x
  | _ => []

private def examples (n : Nat) (bounds : List Nat) : List (List Nat) :=
  if n == 0 then [[]] else
  let zero := List.replicate n 0
  let extra := bounds.flatMap fun k =>
    (List.replicate n k) :: (List.range (min n 8)).map fun i => zero.set i k
  argCands n ++ extra

/-- Look for a call satisfying the requirements, invariants and success
condition, and an ABI-typed post-state falsifying at least one guarantee. -/
def suggestBy (b : Bundle) (f : FnSpec) (accept : Witness → Bool) : Option Witness := Id.run do
  if f.ensures.isEmpty then return none
  let ctx := ctxAt callerAddress 0
  let tests := f.requires ++ b.spec.invariants ++ f.succeedsIf
  let bounds := (((tests.flatMap constants).take 16).flatMap fun v =>
    [v, (v + 1) % wordMod, (v + wordMod - 1) % wordMod]).eraseDups.filter (· ∉ vals)
  let states := (stores []).eraseDups ++ (bounds.take 12).map (fun v => [(0, v)])
  let args := examples f.params.length bounds
  let outs := argCands f.rets.length
  let mut remaining := 32768
  let joint := (Seed.find? ctx f.params tests).toList.map fun x => (x.storage, [x.args])
  for (before, candidates) in joint ++ states.map (fun σ => (σ, args)) do
    let pre : State := ⟨slotValue before, Ghost.zero, 0⟩
    for xs in candidates do
      if let some decoded := decodeWords f.params xs then
        let env := mkEnv ctx decoded [] pre pre
        if allC env f.requires != some true || allC env b.spec.invariants != some true ||
            allC env f.succeedsIf != some true then continue
        unless accept ⟨xs, before, [], []⟩ do continue
        for after in states do
          let post : State := ⟨slotValue after, Ghost.zero, ctx.timestamp⟩
          for bad in outs do
            if remaining == 0 then return none
            remaining := remaining - 1
            if let some result := decodeWords f.rets bad then
              if allC (mkEnv ctx decoded result pre post) f.ensures == some false then
                return some ⟨xs, before, bad, after⟩
  return none

def suggest (b : Bundle) (f : FnSpec) (t : Generic.Tree) : Option Witness :=
  suggestBy b f (·.succeeds t)

end Certify.Translation.Policy
