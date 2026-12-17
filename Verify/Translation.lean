import Verify.Shapes

/-!
# Translation of partial programs

A source result must be reproducible, including revert data, on the actual bytes with
sufficient gas. Conversely any result at any gas is the source's or a failure changing
nothing. The latter condition alone would accept a compiler that always reverts.

There is no totality, specification or uniform bound on resources here. The quantifiers
matter: the threshold may depend on a *terminating execution*, and it is a real threshold
on the natural-number gas meter, not a bound above the largest gas we quantify over.
This is a statement about observable results, not a claim distinguishing divergence,
stuckness or a source interpreter that exhausted its fuel.
-/

namespace SolidCore.Refinement.Shapes
open SolarTV

structure Translated (S : Sem) (p : S.Prog) (code : ByteArray) (Valid : Call → Prop) : Prop where
  inhabited : ∃ call, Valid call
  backward : ∀ gas call, Valid call → ∀ obs, Final.Target.runWith gas code call = some obs →
    S.run p call = some obs ∨ Inert call obs
  forward : ∀ call, Valid call → ∀ obs, S.run p call = some obs →
    ∃ threshold : Nat, ∀ gas ≥ threshold, Final.Target.runWith gas code call = some obs

theorem Translated.equiv {S : Sem} {p : S.Prog} {code : ByteArray} {Valid : Call → Prop}
    (h : Translated S p code Valid) : Equiv S p code Valid :=
  fun gas _ => h.backward gas

/-- Compose with a semantics-preserving pass. Neither direction requires that a run ends. -/
theorem Translated.prepend {S T : Sem} {p : S.Prog} {q : T.Prog} {code : ByteArray}
    {Valid : Call → Prop} (h : Translated T q code Valid)
    (same : ∀ call, Valid call → S.run p call = T.run q call) :
    Translated S p code Valid where
  inhabited := h.inhabited
  backward gas call hc obs hr := (h.backward gas call hc obs hr).imp ((same call hc).trans ·) id
  forward call hc obs hs := h.forward call hc obs ((same call hc).symm.trans hs)

/-- The source and target cannot disagree on success, output, logs or storage at all
sufficiently large gas budgets. In particular a fail-only target cannot implement a success. -/
theorem Translated.not_always_wrong {S : Sem} {p : S.Prog} {code : ByteArray} {Valid : Call → Prop}
    (h : Translated S p code Valid) {call : Call} (hc : Valid call) {obs : Observable}
    (hs : S.run p call = some obs) (wrong : ∀ gas, Final.Target.runWith gas code call ≠ some obs) :
    False := by
  obtain ⟨n, hn⟩ := h.forward call hc obs hs
  exact wrong n (hn n le_rfl)

end SolidCore.Refinement.Shapes
