import Certify.SpecConnect.NestedFootprint
import Verify.Spec.Contract
import Verify.Generic.Expected

/-!
# The published claim of a spec whose functions read mappings: the spec under each call's premise

A function that reads or writes mappings is proved of its erased tree only on the calls whose
keccak256 footprint is separated (`NestedFootprintSep`, Certify/SpecConnect/NestedFootprint.lean):
keccak256 is not injective, and the global premise for mappings of mappings is refuted
(`not_nestedSlotsSeparated`). So the published statement assumes that premise call by call, in
hypothesis position under the call binder, as the connected theorems (`HoldsFnUnder`) do.

* `CallFootprintSep a tbl call`: the premise of one call sent by `a`, by the row of its selector in
  the table `tbl` (`(selector, address positions, mapping slots, slots of mappings of mappings)`,
  Certify/SpecConnect/Footprint.lean derives it): `ScopedSep` of the preimages the call hashes. A
  call of no row's selector hashes nothing it speaks of, and it holds.
* `ExpectedUnder P src spec bytes`: `Generic.Expected` with the specification's half stated on the
  valid calls that meet `P`. The translation (equivalence at every gas, termination, resources) is
  stated on every valid call, as in `Expected`; the allowed statuses and the postcondition on the
  valid calls meeting `P`, by `CertifiedAt` with the valid calls `spec.Valid ctx call ∧ P call`; the
  coverage (`CoveredUnder`) gives every entrypoint a valid call meeting `P`, and the postcondition's
  and the allowed statuses' rejections each on such a call. `P` is an argument of the claim, not a
  field of `spec`: the premise audit (Certify/Audit/Premises.lean) reads it as a witness premise in
  the valid calls of a certified shape, satisfiable by that shape's `inhabited` field.
* `expectedUnder_true`: with the trivial premise it is `Expected`'s claim, so nothing is lost for a
  spec that reads no mapping (whose statement stays `Expected` itself).
-/

namespace SolidCore.Spec

open SolidCore.Refinement

/-- One function's row: its selector, the positions of its address parameters, its mapping slots
and its mapping-of-mapping slots. -/
abbrev FootprintRow := Nat × List Nat × List Nat × List Nat

/-- The preimages a call sent by `a` hashes: the footprint of its selector's row of `tbl`, none
when no row has its selector. -/
def callFootprint (a : Nat) (tbl : List FootprintRow) (call : SolarTV.Call) : List (List Nat) :=
  match tbl.find? (·.1 == selectorOf call) with
  | some (_, idx, ms, ns) => nestedFootprint (callKeys a idx (callArgs call)) ms ns
  | none => []

/-- **The keccak256 premise of one call sent by `a`** of a spec whose functions read mappings, by
the rows `tbl`: keccak256 injective, with images at least `2 ^ 128`, on the preimages the call
hashes and nothing else. -/
def CallFootprintSep (a : Nat) (tbl : List FootprintRow) (call : SolarTV.Call) : Prop :=
  ScopedSep (callFootprint a tbl call)

/-- On a call of a function with a row, the premise is that row's `NestedFootprintSep`. -/
theorem callFootprintSep_iff {a : Nat} {tbl : List FootprintRow} {call : SolarTV.Call}
    {r : FootprintRow} (h : tbl.find? (·.1 == selectorOf call) = some r) :
    CallFootprintSep a tbl call ↔ NestedFootprintSep a r.2.1 r.2.2.1 r.2.2.2 (callArgs call) := by
  obtain ⟨s, idx, ms, ns⟩ := r
  simp only [CallFootprintSep, callFootprint, h, NestedFootprintSep]

/-- A call of no row's selector hashes nothing the premise speaks of: it holds. -/
theorem callFootprintSep_of_none {a : Nat} {tbl : List FootprintRow} {call : SolarTV.Call}
    (h : tbl.find? (·.1 == selectorOf call) = none) : CallFootprintSep a tbl call := by
  simp only [CallFootprintSep, callFootprint, h]
  exact ⟨fun _ _ hx => by simp at hx, fun _ hx => by simp at hx⟩

/-- One kernel evaluation of the check is the premise of one concrete call:
`callFootprintSep_of_check (by decide +kernel)`. -/
theorem callFootprintSep_of_check {a : Nat} {tbl : List FootprintRow} {call : SolarTV.Call}
    (h : sepCheckBy keccakWord (callFootprint a tbl call) = true) : CallFootprintSep a tbl call :=
  scopedSep_of_check h

/-- Every call's premise has a model: some hash separates its footprint, so the premise asks
nothing contradictory of the shape of the list. -/
theorem callFootprint_model (a : Nat) (tbl : List FootprintRow) (call : SolarTV.Call) :
    ∃ h : List Nat → Nat, SeparatedBy h (callFootprint a tbl call) :=
  ⟨_, separatedBy_idxOf _⟩

end SolidCore.Spec

namespace Certify.Generic

open SolidCore.Refinement SolidCore.Refinement.Shapes SolidCore.Verify.Generic

/-- **Coverage under a premise**: `Spec.Covered` with every witness call meeting `P`: some context
is covered and every covered one is real; in every covered context every entrypoint has a valid
call meeting `P`; the postcondition rejects some result of such a call, and the allowed statuses
some revert of one. -/
def CoveredUnder (P : SolarTV.Call → Prop) (spec : Spec) : Prop :=
  (∃ ctx, spec.Contexts ctx) ∧
  (∀ ctx, spec.Contexts ctx → ctx.Ok) ∧
  (∀ ctx, spec.Contexts ctx → ∀ e ∈ spec.entries, ∃ call, spec.Valid ctx call ∧ P call ∧ e.2 ctx call) ∧
  (∃ ctx call obs, spec.Contexts ctx ∧ spec.Valid ctx call ∧ P call ∧ ¬ spec.Post ctx call obs) ∧
  (∃ ctx call obs, spec.Contexts ctx ∧ spec.Valid ctx call ∧ P call ∧ obs.success = false ∧
    ¬ spec.Allowed ctx call obs)

/-- **The expected theorem with the specification under a per-call premise `P`**: the bytes are
bytes; the coverage under `P`; and under the named assumptions, in every covered context, the
source translation on every valid call and the specification's proof (with the translation again)
on the valid calls meeting `P`. -/
def ExpectedUnder {ws : List Nat} (P : SolarTV.Call → Prop) (src : Source ws) (spec : Spec)
    (bytes : List Nat) : Prop :=
  bytes.all (· < 256) = true ∧ CoveredUnder P spec ∧
    (spec.Assumed → ∀ ctx, spec.Contexts ctx → ∃ c, src.checked = .ok c ∧
      TranslationAt (src.semAt ctx) c ctx (runtimeCode bytes) (spec.Valid ctx) (spec.gas ctx) ∧
      CertifiedAt (src.semAt ctx) c ctx (runtimeCode bytes) (fun call => spec.Valid ctx call ∧ P call)
        (spec.Allowed ctx) (spec.Post ctx) (spec.gas ctx))

/-- With the trivial premise, the coverage is `Spec.Covered`. -/
theorem coveredUnder_true (spec : Spec) : CoveredUnder (fun _ => True) spec ↔ spec.Covered := by
  simp only [CoveredUnder, Spec.Covered, true_and]

/-- **With the trivial premise it is `Expected`**: nothing is lost for a spec that reads no mapping. -/
theorem expectedUnder_true {ws : List Nat} (src : Source ws) (spec : Spec) (bytes : List Nat) :
    ExpectedUnder (fun _ => True) src spec bytes ↔ Expected src spec bytes := by
  simp only [ExpectedUnder, Expected, coveredUnder_true, and_true]
  constructor
  · rintro ⟨hb, hc, h⟩
    exact ⟨hb, hc, fun ha ctx hctx => (h ha ctx hctx).imp fun _ ⟨hc', _, hcert⟩ => ⟨hc', hcert⟩⟩
  · rintro ⟨hb, hc, h⟩
    exact ⟨hb, hc, fun ha ctx hctx => (h ha ctx hctx).imp fun _ ⟨hc', hcert⟩ =>
      ⟨hc', hcert.translation, hcert⟩⟩

/-- **What it says of the bytes**: on a valid call meeting `P` in a covered context, from the gas
bound on, the bytes' observable is the source's, allowed and meeting the specification. -/
theorem ExpectedUnder.bytecode_total {ws : List Nat} {P : SolarTV.Call → Prop} {src : Source ws}
    {spec : Spec} {bytes : List Nat} (h : ExpectedUnder P src spec bytes) (ha : spec.Assumed)
    {ctx : Context} (hctx : spec.Contexts ctx) (call : SolarTV.Call) (hv : spec.Valid ctx call)
    (hp : P call) : ∃ obs, ∀ gas, spec.gas ctx call ≤ gas → gas < 2 ^ 256 →
      runAt ctx gas (runtimeCode bytes) call = some obs ∧ spec.Allowed ctx call obs ∧
        spec.Post ctx call obs := by
  obtain ⟨c, _, _, hcert⟩ := h.2.2 ha ctx hctx
  obtain ⟨obs, hrun, hall⟩ := hcert.terminates call ⟨hv, hp⟩
  refine ⟨obs, fun gas hg hlt => ⟨?_, hall, hcert.spec.meets call ⟨hv, hp⟩ obs hrun⟩⟩
  rw [(hcert.translation.resources call ⟨hv, hp⟩).2 gas hg hlt, hrun]

/-- info: 'Certify.Generic.expectedUnder_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expectedUnder_true

end Certify.Generic
