import SolidCore.Solidity.Interpreter
import SolarTV.Sem

/-! # Clean high bits of lone sub-word slots, as a proved storage invariant

A storage field narrower than its slot and alone in it (an `address` owner, a lone `bool`) is
written by solar as the whole slot, where SolidCore, like solc, keeps the slot's bits above the
field. The two agree on every storage whose lone sub-word slots have no bits above their field:
`CleanHigh (loneSubword fields)`. A published statement may restrict its valid calls to such
storage only by also claiming `StorageInvariant` for the same predicate: the constructor's storage
satisfies it and every successful call keeps it, so every storage the contract reaches satisfies it
and the restriction excludes no reachable call. check-final refuses the restriction unless it is
assumed as the `cleanValid R lone call` conjunct of a certified shape's valid calls, reached through
required conjuncts only, about that shape's own call binder, and the statement claims, beside that shape (under no binder or
hypothesis the shape is not under), `StorageInvariant` of the shape's own semantics, program and
valid calls with that predicate, from the storage a lifecycle statement
(`Verify.Lifecycle.Statement`, Verify/Lifecycle/Route.lean) of that program and the shape's code
deploys (Certify/Audit/Premises.lean). check-final binds that deployment to the run: its creation
code is the statement module's `initBytes`, which must be the run's creation bytes (`--init`), and
its argument words the run's (`--ctor-args`, or the request's); and it requires the declarations
the invariant rests on (this module's, the lifecycle statement and the shape), their modules and
every module those import to be the pinned library's oleans byte for byte, as `certify pin-library`
pinned them (`CERTIFY_LIBRARY_PINS`, Certify/Audit/LibraryTrust.lean).

**What it covers.** `step` is over the shape's valid calls in the semantics the shape certifies: a
storage reached only through calls outside them (a call the valid calls exclude that still
succeeds, or a context the statement does not cover) is not shown clean by it.

**What the invariant depends on.** Reachable storage satisfies it only because the contract's own
code is the only writer of its storage. That holds while the fragment refuses DELEGATECALL,
CALLCODE and SELFDESTRUCT (a recreated account restarts from empty storage, which is clean, but its
code need not be this contract's). check-final refuses a statement that assumes `CleanHigh` unless
it is given the run's bytes (HEX), the statement's runtime bytes are exactly those, every shape
that assumes it runs their code, and they contain none of those three opcodes outside PUSH data,
so a later route admitting them cannot inherit the invariant silently. -/

namespace SolidCore.Refinement.Shapes

open SolarTV

/-- The lone sub-word slots of a layout, each with its field's width in bits: a non-transient field
at byte offset 0, narrower than the word, and the only field of its slot. Computed from the layout,
never listed by hand; a lone field at a nonzero offset is not included (and stays refused). -/
def loneSubword (fields : List SolidCore.Solidity.Source.StorageField) : List (Nat × Nat) :=
  fields.filterMap fun f =>
    if !f.transient && f.packedOffset == 0 && 0 < f.packedBytes && f.packedBytes < 32 &&
        (fields.filter (fun g => g.slot == f.slot)).length == 1 then
      some (f.slot, 8 * f.packedBytes)
    else none

/-- Every lone sub-word slot of `lone` holds no bits above its field in the storage `st`. -/
def CleanHigh (lone : List (Nat × Nat)) (st : Nat → Nat) : Prop :=
  ∀ p ∈ lone, st p.1 < 2 ^ p.2

instance (lone : List (Nat × Nat)) (st : Nat → Nat) : Decidable (CleanHigh lone st) :=
  inferInstanceAs (Decidable (∀ p ∈ lone, st p.1 < 2 ^ p.2))

/-- `CleanHigh` of a call's storage. -/
abbrev CleanHighAt (lone : List (Nat × Nat)) (σ : List (Nat × Nat)) : Prop :=
  CleanHigh lone (slotValue σ)

/-- **Valid calls from clean storage**: the calls `R` admits whose own storage is clean. The one
form in which a statement may assume `CleanHigh` (Certify/Audit/Premises.lean). -/
def cleanValid (R : Call → Prop) (lone : List (Nat × Nat)) (call : Call) : Prop :=
  R call ∧ CleanHighAt lone call.storage

/-- **A storage invariant of a program**: the constructor's storage `init` satisfies `Inv`, and
every successful run of a valid call leaves storage satisfying it. A failed call changes no
storage. -/
structure StorageInvariant (S : Sem) (p : S.Prog) (Valid : Call → Prop) (Inv : (Nat → Nat) → Prop)
    (init : List (Nat × Nat)) : Prop where
  init : Inv (slotValue init)
  step : ∀ call, Valid call → ∀ obs, S.run p call = some obs → obs.success = true → Inv obs.storage

/-- An empty storage is clean. -/
theorem cleanHigh_nil (lone : List (Nat × Nat)) : CleanHigh lone (slotValue []) := by
  intro p _
  simp only [slotValue, List.foldl_nil]
  exact Nat.two_pow_pos _

/-- Two one-field layouts: an `address` alone in slot 0 is lone (160 bits); a `bool` sharing slot 1
with a `uint8` is not, and a full `uint256` never is. -/
example : loneSubword
    [{ name := "owner", slot := 0, packedOffset := 0, packedBytes := 20 },
     { name := "paused", slot := 1, packedOffset := 0, packedBytes := 1 },
     { name := "n", slot := 1, packedOffset := 1, packedBytes := 1 },
     { name := "total", slot := 2 }] = [(0, 160)] := by decide

/-- A dirty high bit is not clean. -/
example : ¬ CleanHigh [(0, 160)] (fun _ => 2 ^ 160) := by decide

end SolidCore.Refinement.Shapes
