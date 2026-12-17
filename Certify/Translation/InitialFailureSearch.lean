import Certify.Translation.InitialFailure
import Certify.Translation.InitializeSearch
import Certify.Translation.CounterexampleSearch

/-!
# Find the first actual policy violation

Check the selected deployment before sampling runtime calls. Do not turn
a missing term evaluation, violated requirement, or failed search for a
distinguishing state into evidence. The kernel repeats the check against
the exact deployment and the original, noncomputable semantics.
-/

namespace Certify.Translation
open Policy SolidCore.Spec SpecConnectSearch

def InitialFailure.find? (s : Subject) (init : CreationInput) (b : Bundle) :
    Option InitialFailure := do
  guard (needsCheck (some init) b)
  let slots ← initialSlots s init
  if let some cs := b.spec.ctor then
    let args ← decodeWords cs.params init.words
    let env := startingEnv args slots
    guard (allC env cs.requires == some true)
    if allC env cs.ensures == some false then return ⟨.postcondition, slots⟩
  guard (allC (startingEnv [] slots) b.spec.invariants == some false)
  return ⟨.invariant, slots⟩

def Violation.find? (s : Subject) (creation : Option CreationInput) (b : Bundle) :
    Option Violation :=
  (creation.bind fun init => Violation.creation <$> InitialFailure.find? s init b) <|>
    (Violation.call <$> Counterexample.find? s b)

end Certify.Translation
