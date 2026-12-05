import Verify.Generic.Expected

/-!
# The headline of a generic run

A generic run (solar's tools/certify/generic.py) publishes `Final.Statement`: the exact
bytes are the freshly exported code, and `Generic.Expected src spec runtimeBytes`. `Headline`
is what that statement means end to end, read off it with nothing new assumed: SolidCore's check
of the source succeeds with one contract `c`, and in every covered context

* (total) from the gas bound on, the exact code returns an observable, the one the source
  returns on `c`, allowed and meeting the postcondition;
* (partial) at every gas below `2 ^ 256`, every result of the exact code on a valid call is
  allowed and meets the postcondition, or is a failure that changes nothing (`Inert`).

`headline_of_expected` derives it from `Expected` once the spec's assumptions hold
(`Spec.assumed_of_nil` for a spec with none, as every generated one is), and the binding of the
fresh export to the bytes. `Headline.NonVacuous` is its companion: some context is covered, the
spec has an entry, every declared entry has in every covered context a valid call on which the
exact code returns an allowed result meeting the postcondition from the gas bound, and the
postcondition and the allowed statuses each reject something. `Headline.not_of_false_post` is the
negative control: no code satisfies a headline whose postcondition rejects everything.
-/

namespace SolidCore.Verify.Generic

open SolidCore.Refinement SolidCore.Refinement.Shapes

/-- **The headline of a generic run**: source and specification to the exact code. -/
def Headline {ws : List Nat} (src : Source ws) (spec : Spec) (code : ByteArray) : Prop :=
  ∃ c, src.checked = .ok c ∧ ∀ ctx, spec.Contexts ctx →
    (∀ call, spec.Valid ctx call → spec.gas ctx call < 2 ^ 64 ∧
      ∀ gas, spec.gas ctx call ≤ gas → gas < 2 ^ 256 → ∃ obs,
        runAt ctx gas code call = some obs ∧ (src.semAt ctx).run c call = some obs ∧
          spec.Allowed ctx call obs ∧ spec.Post ctx call obs) ∧
    (∀ gas, gas < 2 ^ 256 → ∀ call, spec.Valid ctx call → ∀ obs,
      runAt ctx gas code call = some obs →
        (spec.Allowed ctx call obs ∧ spec.Post ctx call obs) ∨ Inert call obs)

/-- **The headline's non-vacuity**: what makes `Headline` say something of the code. -/
structure Headline.NonVacuous (spec : Spec) (code : ByteArray) : Prop where
  covered : ∃ ctx, spec.Contexts ctx
  entries_ne : spec.entries ≠ []
  entries : ∀ ctx, spec.Contexts ctx → ∀ e ∈ spec.entries, ∃ call,
    spec.Valid ctx call ∧ e.2 ctx call ∧ ∃ obs,
      runAt ctx (spec.gas ctx call) code call = some obs ∧
        spec.Allowed ctx call obs ∧ spec.Post ctx call obs
  post_rejects : ∃ ctx call obs, spec.Contexts ctx ∧ spec.Valid ctx call ∧ ¬ spec.Post ctx call obs
  allowed_rejects : ∃ ctx call obs, spec.Contexts ctx ∧ spec.Valid ctx call ∧
    obs.success = false ∧ ¬ spec.Allowed ctx call obs

/-- A spec with no assumptions is assumed. -/
theorem Spec.assumed_of_nil {spec : Spec} (h : spec.assumptions = []) : spec.Assumed := by
  intro A hA
  rw [h] at hA
  cases hA

/-- The same spec with another postcondition. -/
def Spec.withPost (spec : Spec) (Post : Context → Call → Observable → Prop) : Spec :=
  { spec with Post := Post }

/-- **The bridge**: `Expected` of the bytes, the spec's assumptions and the binding of the code to
the bytes give the headline of the code. -/
theorem headline_of_expected {ws : List Nat} {src : Source ws} {spec : Spec} {bytes : List Nat}
    {code : ByteArray} (hb : code.data.toList.map (·.toNat) = bytes)
    (h : Expected src spec bytes) (ha : spec.Assumed) : Headline src spec code := by
  have hcode := runtimeCode_eq hb
  obtain ⟨ctx₀, h₀⟩ := h.2.1.1
  obtain ⟨c, hc, -⟩ := h.2.2 ha ctx₀ h₀
  refine ⟨c, hc, fun ctx hctx => ?_⟩
  obtain ⟨c', hc', hcert⟩ := h.2.2 ha ctx hctx
  obtain rfl : c' = c := by rw [hc] at hc'; cases hc'; rfl
  refine ⟨fun call hv => ?_, fun gas hg call hv obs hrun => ?_⟩
  · obtain ⟨hG, -⟩ := hcert.translation.resources call hv
    refine ⟨hG, fun gas h1 h2 => ?_⟩
    obtain ⟨-, hr⟩ := hcert.translation.resources call hv
    obtain ⟨obs, hs, hal⟩ := hcert.terminates call hv
    refine ⟨obs, ?_, hs, hal, hcert.spec.meets call hv obs hs⟩
    rw [← hcode]
    exact (hr gas h1 h2).trans hs
  · rw [← hcode] at hrun
    exact h.bytecode_any ha hctx gas hg call hv obs hrun

/-- The headline at the gas bound itself. -/
theorem Headline.at_bound {ws : List Nat} {src : Source ws} {spec : Spec} {code : ByteArray}
    (h : Headline src spec code) {ctx : Context} (hctx : spec.Contexts ctx) {call : Call}
    (hv : spec.Valid ctx call) : ∃ obs, runAt ctx (spec.gas ctx call) code call = some obs ∧
      spec.Allowed ctx call obs ∧ spec.Post ctx call obs := by
  obtain ⟨c, -, h⟩ := h
  obtain ⟨hG, ht⟩ := (h ctx hctx).1 call hv
  obtain ⟨obs, hr, -, hal, hp⟩ := ht _ (Nat.le_refl _) (Nat.lt_trans hG (by decide))
  exact ⟨obs, hr, hal, hp⟩

/-- **The companion**: the headline is about something, from `Expected`'s coverage, the headline
itself and a non-empty list of entries. -/
theorem nonVacuous_of_expected {ws : List Nat} {src : Source ws} {spec : Spec} {bytes : List Nat}
    {code : ByteArray} (hb : code.data.toList.map (·.toNat) = bytes)
    (h : Expected src spec bytes) (ha : spec.Assumed) (hne : spec.entries ≠ []) :
    Headline.NonVacuous spec code := by
  have hh := headline_of_expected hb h ha
  obtain ⟨_, hcov, -⟩ := h
  obtain ⟨hctx, -, hent, hpost, hall⟩ := hcov
  refine ⟨hctx, hne, fun ctx hc e he => ?_, hpost, hall⟩
  obtain ⟨call, hv, he'⟩ := hent ctx hc e he
  exact ⟨call, hv, he', hh.at_bound hc hv⟩

/-- **The negative control**: once some covered context has a valid call, no code satisfies the
headline of a postcondition that rejects everything. -/
theorem Headline.not_of_false_post {ws : List Nat} {src : Source ws} {spec : Spec}
    {code : ByteArray} (hv : ∃ ctx call, spec.Contexts ctx ∧ spec.Valid ctx call) :
    ¬ Headline src (spec.withPost fun _ _ _ => False) code := fun h => by
  obtain ⟨ctx, call, hctx, hcall⟩ := hv
  obtain ⟨_, _, _, hp⟩ := h.at_bound (spec := spec.withPost fun _ _ _ => False) hctx hcall
  exact hp

/-- A covered context with a valid call, from `Expected`'s coverage. -/
theorem Expected.validCall {ws : List Nat} {src : Source ws} {spec : Spec} {bytes : List Nat}
    (h : Expected src spec bytes) : ∃ ctx call, spec.Contexts ctx ∧ spec.Valid ctx call := by
  obtain ⟨-, ⟨-, -, -, ⟨ctx, call, -, hctx, hv, -⟩, -⟩, -⟩ := h
  exact ⟨ctx, call, hctx, hv⟩

/-- info: 'SolidCore.Verify.Generic.headline_of_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms headline_of_expected

/-- info: 'SolidCore.Verify.Generic.nonVacuous_of_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonVacuous_of_expected

end SolidCore.Verify.Generic
