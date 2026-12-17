import SolidCore.Solidity.Interpreter

/-!
# Fuel monotonicity of inline assembly blocks

`yulExec_fuel_mono`: the Yul statements of an inline assembly block (`yulExec`, `yulExecList`,
`yulExecFor`) give the same result at any higher fuel, unless they ran out of fuel. The statement
cluster's fuel theorems (`FuelMonotonicity.lean`, `FuelExtension.lean`) use it for `Stmt.yul`.
-/

namespace SolidCore
namespace Solidity
namespace Source

/-- The Yul statements of an inline assembly block are fuel-monotone: a run that does not run
    out of fuel at `n` gives the same result at any `m ≥ n`. -/
theorem yulExec_fuel_mono : ∀ n m, n ≤ m →
    (∀ ctx refs cs st s, yulExec n ctx refs cs st s ≠ .error .outOfFuel →
      yulExec m ctx refs cs st s = yulExec n ctx refs cs st s) ∧
    (∀ ctx refs cs st ss, yulExecList n ctx refs cs st ss ≠ .error .outOfFuel →
      yulExecList m ctx refs cs st ss = yulExecList n ctx refs cs st ss) ∧
    (∀ ctx refs cs st c post body, yulExecFor n ctx refs cs st c post body ≠ .error .outOfFuel →
      yulExecFor m ctx refs cs st c post body = yulExecFor n ctx refs cs st c post body) := by
  intro n
  induction n with
  | zero =>
    intro m _
    refine ⟨fun _ _ _ _ s h => by simp [yulExec] at h, fun _ _ _ _ ss h => ?_,
      fun _ _ _ _ _ _ _ h => by simp [yulExecFor] at h⟩
    cases ss with
    | nil => cases m <;> simp [yulExecList]
    | cons s rest => simp [yulExecList] at h
  | succ n ih =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨ihS, ihL, ihF⟩ := ih m' (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro ctx refs cs st s h
      cases s with
      | block body =>
        simp only [yulExec] at h ⊢
        exact ihL _ _ _ _ _ h
      | ifStmt c body =>
        simp only [yulExec] at h ⊢
        cases hw : yulWord ctx refs cs st c with
        | error e => rfl
        | ok w =>
          simp only [hw, bind, Except.bind] at h ⊢
          split
          · rfl
          · rename_i hw0
            simp only [hw0, ↓reduceIte] at h
            exact ihL _ _ _ _ _ h
      | switch c cases dflt =>
        simp only [yulExec] at h ⊢
        cases hw : yulWord ctx refs cs st c with
        | error e => rfl
        | ok w =>
          simp only [hw, bind, Except.bind] at h ⊢
          cases hc : yulCase? w cases with
          | some body =>
            simp only [hc] at h ⊢
            exact ihL _ _ _ _ _ h
          | none =>
            simp only [hc] at h ⊢
            cases dflt with
            | none => rfl
            | some body => exact ihL _ _ _ _ _ h
      | forLoop init cond post body =>
        simp only [yulExec] at h ⊢
        cases hi : yulExecList n ctx refs cs st init with
        | error e =>
          have hne : e ≠ .outOfFuel := by
            intro he; subst he; simp [hi, bind, Except.bind] at h
          rw [ihL _ _ _ _ _ (by rw [hi]; simpa using hne), hi]
          rfl
        | ok p =>
          rw [ihL _ _ _ _ _ (by rw [hi]; simp), hi]
          obtain ⟨f, st1⟩ := p
          simp only [hi, bind, Except.bind] at h ⊢
          exact ihF _ _ _ _ _ _ _ h
      | letVar _ init => cases init <;> simp only [yulExec]
      | assign _ _ | expr _ | brk | cont => simp only [yulExec]
    · intro ctx refs cs st ss h
      cases ss with
      | nil => simp [yulExecList]
      | cons s rest =>
        simp only [yulExecList] at h ⊢
        cases hs : yulExec n ctx refs cs st s with
        | error e =>
          have hne : e ≠ .outOfFuel := by
            intro he; subst he; simp [hs, bind, Except.bind] at h
          rw [ihS _ _ _ _ _ (by rw [hs]; simpa using hne), hs]
          rfl
        | ok p =>
          rw [ihS _ _ _ _ _ (by rw [hs]; simp), hs]
          obtain ⟨f, st1⟩ := p
          simp only [hs, bind, Except.bind] at h ⊢
          cases f with
          | normal => exact ihL _ _ _ _ _ h
          | brk => rfl
          | cont => rfl
    · intro ctx refs cs st c post body h
      simp only [yulExecFor] at h ⊢
      cases hw : yulWord ctx refs cs st c with
      | error e => rfl
      | ok w =>
        simp only [hw, bind, Except.bind] at h ⊢
        split
        · rfl
        · rename_i hw0
          simp only [hw0, ↓reduceIte] at h
          cases hb : yulExecList n ctx refs cs st body with
          | error e =>
            have hne : e ≠ .outOfFuel := by
              intro he; subst he; simp [hb] at h
            rw [ihL _ _ _ _ _ (by rw [hb]; simpa using hne), hb]
          | ok p =>
            rw [ihL _ _ _ _ _ (by rw [hb]; simp), hb]
            obtain ⟨f, st1⟩ := p
            simp only [hb] at h ⊢
            cases f with
            | brk => rfl
            | normal | cont =>
              simp only at h ⊢
              cases hp : yulExecList n ctx refs cs st1 post with
              | error e =>
                have hne : e ≠ .outOfFuel := by
                  intro he; subst he; simp [hp] at h
                rw [ihL _ _ _ _ _ (by rw [hp]; simpa using hne), hp]
              | ok q =>
                rw [ihL _ _ _ _ _ (by rw [hp]; simp), hp]
                obtain ⟨g, st2⟩ := q
                simp only [hp] at h ⊢
                exact ihF _ _ _ _ _ _ _ h

end Source
end Solidity
end SolidCore
