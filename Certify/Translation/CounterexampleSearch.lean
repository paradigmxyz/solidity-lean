import Certify.Translation.Counterexample
import Certify.Translation.Seed

/-!
# Bounded discovery of a policy violation

Look on the actual final EVM IR. The source translation may itself use
cut points. A concrete call needs no symbolic exit formula. Neither a
failed search, an exhausted budget nor an unknown term is a violation.
The proof checks the proposed data using the original spec semantics.
-/

namespace Certify.Translation.Counterexample
open SolarTV SolidCore.Spec SolidCore.Refinement SpecConnectSearch

private def falsifies (b : Bundle) (f : FnSpec) (env : Env) (o : Observable) : Bool := Id.run do
  if !o.success then
    return !f.succeedsIf.isEmpty && allC env f.succeedsIf == some true
  let some rets := decodeWords f.rets (words o.output) | return true
  let post : State := ⟨o.storage, Ghost.zero, env.ctx.timestamp⟩
  return allC { env with rets, post } f.ensures == some false ||
    allC { env with rets, pre := post, post } b.spec.invariants == some false

/-- Exercise all coordinate positions before a Cartesian prefix. In
particular, a zero in the last position may hide every overflow. -/
private def samples (n : Nat) : List (List Nat) :=
  let all := fun k => List.replicate n k
  let edges := (List.range (min n 8)).flatMap fun j =>
    [(all 1).set j (wordMod - 1), (all 1).set j 0, (all 0).set j 1]
  ([all 0, all 1] ++ edges ++ (argCands n).take 32).eraseDups.take 32

/-- Candidate arguments include the extremes of the word domain.
Keep the cap independent of the solver and proof budgets. -/
def find? (s : Subject) (b : Bundle) : Option Counterexample := Id.run do
  let mut left := 1024
  let contexts := [(callerAddress, 0), (0, 0), (callerAddress, 1)]
  for f in b.spec.specs, i in [:b.spec.specs.length] do
    let mut allowance := min left 256
    let args := samples f.params.length
    let tests := f.requires ++ b.spec.invariants
    let seeds := contexts.flatMap fun (a, value) =>
      let frame := ctxAt a value
      [Seed.find? frame f.params tests, Seed.find? frame f.params (tests ++ f.succeedsIf)]
    let joint := (seeds.filterMap id).eraseDups.map fun x => (x.storage, [x.args])
    let simple := (stores []).eraseDups.map fun σ => (σ, args)
    for (storage, candidates) in joint ++ simple do
      let pre : State := ⟨slotValue storage, Ghost.zero, 0⟩
      if allowance == 0 then break
      for xs in candidates do
        if allowance == 0 then break
        let some values := decodeWords f.params xs | continue
        for (a, value) in contexts do
          if allowance == 0 then break
          allowance := allowance - 1
          left := left - 1
          let env := mkEnv (ctxAt a value) values [] pre pre
          unless allC env f.requires == some true && allC env b.spec.invariants == some true do continue
          let input : Invocation := ⟨a, f.selector, value, xs, storage⟩
          let some o := input.run s 128 | continue
          if falsifies b f env o then
            let some out := input.inspect s 128 (List.range 4) | continue
            return some ⟨i, input, out⟩
    if left == 0 then break
  return none

end Certify.Translation.Counterexample
