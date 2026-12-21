import Verify.Generic.Headline

/-!
The template a driver writes for a generic run, Certified/NAME/Headline.lean, against a stand-in
for the published statement of a run with the any-caller conjuncts (`bytes ∧ Expected ∧ any ∧
spec`) and one with the fixed caller (`bytes ∧ Expected`), and the failures it must show.
-/

namespace SolidCore.Verify.Generic.HeadlineTests

open SolidCore.Verify.Generic SolidCore.Refinement

section
variable {ws : List Nat} (src : Source ws) (bytes : List Nat) (code : ByteArray)
  (P Q : Prop) (e : String × (Context → Call → Prop)) (es : List (String × (Context → Call → Prop)))

def spec (sp : Spec) : Spec := { sp with entries := e :: es, assumptions := [] }

/-- The any-caller statement's shape. -/
def StatementAny (sp : Spec) : Prop :=
  code.data.toList.map (·.toNat) = bytes ∧ Expected src (spec e es sp) bytes ∧ P ∧ Q

/-- The fixed-caller statement's shape. -/
def StatementFixed (sp : Spec) : Prop :=
  code.data.toList.map (·.toNat) = bytes ∧ Expected src (spec e es sp) bytes

theorem any_holds (sp : Spec) (final : StatementAny src bytes code P Q e es sp) :
    Headline src (spec e es sp) code :=
  headline_of_expected final.1 final.2.1 (Spec.assumed_of_nil rfl)

theorem any_nonvacuous (sp : Spec) (final : StatementAny src bytes code P Q e es sp) :
    Headline.NonVacuous (spec e es sp) code :=
  nonVacuous_of_expected final.1 final.2.1 (Spec.assumed_of_nil rfl) (List.cons_ne_nil _ _)

theorem any_wrong_post_fails (sp : Spec) (final : StatementAny src bytes code P Q e es sp) :
    ¬ Headline src ((spec e es sp).withPost fun _ _ _ => False) code :=
  Headline.not_of_false_post final.2.1.validCall

theorem fixed_holds (sp : Spec) (final : StatementFixed src bytes code e es sp) :
    Headline src (spec e es sp) code :=
  headline_of_expected final.1 final.2 (Spec.assumed_of_nil rfl)

theorem fixed_nonvacuous (sp : Spec) (final : StatementFixed src bytes code e es sp) :
    Headline.NonVacuous (spec e es sp) code :=
  nonVacuous_of_expected final.1 final.2 (Spec.assumed_of_nil rfl) (List.cons_ne_nil _ _)
end

/-! The bridge needs every input: it fails without the binding of the code to the bytes, with a
spec whose assumptions are not discharged, and at the wrong projection of the statement. -/

/--
error: Application type mismatch: The argument
  hE
has type
  Expected src sp bytes
but is expected to have type
  Expected src sp (List.map (fun x => x.toNat) code.data.toList)
in the application
  headline_of_expected rfl hE
-/
#guard_msgs (error) in
example {src : Source} {sp : Spec} {bytes : List Nat} {code : ByteArray}
    (hE : Expected src sp bytes) (ha : sp.Assumed) : Headline src sp code :=
  headline_of_expected rfl hE ha

/-- A spec with one false assumption. -/
def unassumed : Spec where
  Contexts _ := True
  entries := []
  Valid _ _ := True
  Allowed _ _ _ := True
  Post _ _ _ := True
  gas _ _ := 0
  assumptions := [False]

/-- An unassumed spec: no proof of `Assumed` for a spec with a false assumption. -/
example : ¬ unassumed.Assumed :=
  fun h => h False (List.mem_singleton.mpr rfl)

/-- A spec with no entries has no non-vacuity companion. -/
example (sp : Spec) (h : sp.entries = []) (code : ByteArray) : ¬ Headline.NonVacuous sp code :=
  fun hn => hn.entries_ne h

/-- The vacuous headline: an uncovered spec makes `Headline` hold of any code, which is why the
companion is required. -/
example (src : Source) (sp : Spec) (code : ByteArray) {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : src.checked = .ok c)
    (hu : ∀ ctx, ¬ sp.Contexts ctx) : Headline src sp code ∧ ¬ Headline.NonVacuous sp code :=
  ⟨⟨c, hc, fun ctx h => (hu ctx h).elim⟩, fun hn => by obtain ⟨ctx, h⟩ := hn.covered; exact hu ctx h⟩

end SolidCore.Verify.Generic.HeadlineTests
