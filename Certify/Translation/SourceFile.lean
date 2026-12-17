import Mathlib.Data.List.Sort
import Verify.SourceText.Members
import Certify.Translation.Specification

/-!
# From the literal Solidity file and its NatSpec to the runtime

This is a strict, opt-in extension of a policy proof. The kernel must parse
the actual bytes with the reference reader and reproduce the selected
source unit, contract, selector/arity pairs and complete policy. There is no
weaker fallback. G0 and the word extension define small source languages,
not all of Solidity.

The final consequence `Correct` mentions only the two byte strings. The
stronger statement keeps every stage, creation and resource conclusion as
well. A change to the file is a change to the proposition, even when the
ordinary Solidity import, the policy and the runtime would all be identical.
-/

namespace Certify.Translation.SourceFile

open SolidCore.Solidity SolidCore.Solidity.TypeCheck SolidCore.Spec SolarTV
open SolidCore.Refinement SolidCore.Refinement.Universal SolidCore.Verify.AnyCaller
open SolidCore.Verify.SourceText

structure Contents where
  unit : SourceUnit
  contract : String
  interface : List (Nat × Nat)
  policy : Bundle

/-- G0 orders the ABI by signature. The export is ordered by selector.
Compare the full sorted lists, not a subset or a set of selector names. -/
def order (keys : List (Nat × Nat)) := keys.insertionSort (fun a b => a.1 ≤ b.1)

def contents (r : Reading) : Contents :=
  ⟨r.unit, r.contract, order (r.abi.map (fun (_, f) => (f.sel, f.params.length))), r.bundle⟩

def expected (s : Subject) (b : Bundle) : Contents :=
  ⟨s.unit, s.contract, order s.abi, b⟩

/-- Refuse embedded or repeated tags and ambiguous line endings. G0
does not read contract annotations. The word reader consumes them. -/
-- The wire language resolves these names before storage. Refuse a file
-- declaring them, rather than prove a statement about a different slot.
-- G0 has no result variables. The word reader checks their lexical scope.
private def admissibleName (words : Bool) (x : List Nat) : Bool :=
  match x with
  | 95 :: 95 :: _ =>
    !["__time", "__call_success", "__returndatasize", "__returndataword"].contains (str x)
  | _ => x != [116, 104, 105, 115] && (words || x != Words.kwResult)

private def clearDocs (bytes : List Nat) (contractTags : Bool) : Bool := Id.run do
  unless bytes.all (fun c => c == 10 || c == 9 || (32 ≤ c && c < 127)) do return false
  let some ts := Words.tokens bytes | return false
  let (header, _) := takeDocs (ts.dropWhile fun | .pragma .. => true | _ => false)
  unless contractTags || header.all (fun line => !line.contains 64) do return false
  return ts.all fun
    | .ident x => admissibleName contractTags x
    | .doc line => !line.contains 64 ||
        ((dropSpaces line).head? == some 64 && !(dropSpaces line).tail.contains 64)
    | _ => true

def clear (bytes : List Nat) : Bool := clearDocs bytes false

def parse (bytes : List Nat) : Option Contents :=
  if clear bytes then (read bytes).map contents else none

/-- An extension, not a choice of meanings. A G0 reading takes precedence,
even if it disagrees with the imported source or policy. The second reader
can only handle a file the first reader did not parse. Both are independent
of the supplied AST, specification and compiler output. -/
def resolve (bytes : List Nat) : Option Contents := do
  if let some r := read bytes then
    guard (clear bytes)
    return contents r
  guard (clearDocs bytes true)
  let p ← Words.read bytes
  return ⟨p.unit, p.contract, order (p.abi.map (fun (_, f) => (f.sel, f.params.length))), p.bundle⟩

theorem preserve {bytes : List Nat} {r : Contents} (h : parse bytes = some r) :
    resolve bytes = some r := by
  unfold parse at h
  split at h
  · rename_i ok
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [resolve, ok, hv]
  · contradiction

def Implements (r : Contents) (code : ByteArray) : Prop :=
  ∃ c, CheckedInput.contract r.unit r.contract = .ok c ∧
    Policy.Coverage c r.policy ∧
    OnCalls c fun a call => ∃ o, SourceResult c a call o ∧
      (∃ gas, ∀ g ≥ gas, Final.Target.runWithFrom a g code call = some o) ∧
      (∀ g out, Final.Target.runWithFrom a g code call = some out →
        out = o ∨ Shapes.Inert call out) ∧
      ∀ f ∈ r.policy.spec.specs, ∀ args pre,
        Pre r.policy f (ctxOfCallFrom a call) pre call args →
          Post r.policy f (ctxOfCallFrom a call) pre pre.ghost o args

/-- A consequence without a proof-search budget, AST, spec export, IR,
or even a contract name as a parameter. Successful and reverting calls
are both in scope. The preconditions apply only to the property. -/
def Correct (bytes : List Nat) (code : ByteArray) : Prop :=
  ∃ r, resolve bytes = some r ∧ Implements r code

/-- For every file with a G0 reading, recover the guarantee over that same
reading. No assumption of agreement between the two parsers is needed. -/
theorem Correct.original {bytes : List Nat} {code : ByteArray} {r : Reading}
    (h : Correct bytes code) (g0 : read bytes = some r) : Implements (contents r) code := by
  obtain ⟨v, hv, ok⟩ := h
  by_cases c : clear bytes = true
  · have old : parse bytes = some (contents r) := by simp [parse, c, g0]
    exact Option.some.inj (hv.symm.trans (preserve old)) ▸ ok
  · simp [resolve, g0, c, guard] at hv

def Statement (bytes : List Nat) (s : Subject) (x : Option CreationInput) (b : Bundle) : Prop :=
  resolve bytes = some (expected s b) ∧ Policy.Statement s x b ∧ Correct bytes s.bytes

def Scope (bytes : List Nat) (s : Subject) (x : Option CreationInput) (b : Bundle) : Prop :=
  resolve bytes = some (expected s b) ∧ Policy.Scope s x b

theorem compose (bytes : List Nat) (s : Subject) (x : Option CreationInput) (b : Bundle)
    (link : resolve bytes = some (expected s b)) (h : Policy.Statement s x b) :
    Statement bytes s x b := by
  refine ⟨link, h, expected s b, link, ?_⟩
  obtain ⟨policy, _, c, hc, cover, carry, _⟩ := h
  refine ⟨c, hc, cover, ?_⟩
  intro a ha ne call valid
  obtain ⟨o, _, g, src, _, _, high, low⟩ := policy.1.2.2 c hc a ha ne call valid
  refine ⟨o, src, ⟨g, high⟩, fun g' out hit =>
    (low g' out hit).imp_right And.left, ?_⟩
  intro f hf args pre hp
  obtain ⟨o', src', sat, _⟩ := carry a ha ne call valid f hf args pre hp
  exact src'.unique src ▸ sat

theorem covered (bytes : List Nat) (s : Subject) (x : Option CreationInput) (b : Bundle)
    (h : Statement bytes s x b) : Scope bytes s x b :=
  ⟨h.1, Policy.covered h.2.1⟩

/-- info: 'Certify.Translation.SourceFile.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compose

/-- info: 'Certify.Translation.SourceFile.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covered

/-- info: 'Certify.Translation.SourceFile.preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms preserve

/-- info: 'Certify.Translation.SourceFile.Correct.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Correct.original

end Certify.Translation.SourceFile
