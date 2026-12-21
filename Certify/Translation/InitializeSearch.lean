import Certify.Translation.InitializeVC
import Certify.SpecConnect.Search

/-!
# Propose constructor evidence

Use the existing untrusted evaluator to distinguish a failed requirement
from a false guarantee and to look for a storage that falsifies the
guarantee. A candidate is useful only if the checked predicate recomputes
both outcomes. A search failure is not a refutation.
-/

namespace Certify.Translation.Policy
open SolidCore.Spec SpecConnectSearch

structure InitialWitness where
  init : CreationInput
  actual : List (Nat × Nat)
  bad : List (Nat × Nat)

def suggestStart (s : Subject) (creation : Option CreationInput) (b : Bundle) :
    Except String (Option InitialWitness) := do
  unless needsCheck creation b do return none
  let some init := creation | throw "constructor policy needs an actual deployment"
  let some actual := initialSlots s init | throw "constructor did not return"
  if allC (startingEnv [] actual) b.spec.invariants == some false then
    throw "constructor: invariant not established"
  let some cs := b.spec.ctor | return some ⟨init, actual, []⟩
  let some args := decodeWords cs.params init.words | throw "constructor: policy ABI mismatch"
  let env := startingEnv args actual
  unless allC env cs.requires == some true do
    throw "constructor: required conditions not established for these arguments"
  unless allC env cs.ensures == some true do
    throw "constructor: postcondition not established"
  let other := actual.map fun (k, v) => actual ++ [(k, (v + 1) % 2 ^ 256)]
  let some bad := (stores actual ++ other).find? fun σ =>
      allC (startingEnv args σ) cs.requires == some true &&
        allC (startingEnv args σ) cs.ensures == some false
    | throw "constructor: no distinguishing post-state found"
  return some ⟨init, actual, bad⟩

end Certify.Translation.Policy
