import SolidCore.Refinement.Solar.AssembleCutSim

/-!
# CALLs that send no value, read off the EVM IR program

`patOk` checks that every CALL of the program (`.effect (.call .call) 7`) comes right after
`PUSH 0`, an item that puts the callee on the stack (a DUP or a PUSH) and GAS, in the same block: the
value the CALL sends is the `0` that PUSH put there. `Inv` is what the stack holds after the last three
items of such a pattern, and `execC_pat` carries it over the items `AssembleLoop.execC` runs up to a
cut. At a CALL the pattern gives a value of `0` (`value_zero`), so a run of a program `patOk` accepts
never reaches a CALL with value: `AssembleTraceSegV` uses it in place of the premise on value calls
of `AssembleTraceCutQN.SitesOkN`.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceValue

open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.AssembleLoop
open SolarTV.Assembly SolarTV.EVM.Program

/-- `PUSH 0`. -/
def isPush0 : Assemble.Instr → Bool
  | .op (.stack (.push v)) => v == 0
  | _ => false

/-- A DUP or a PUSH: an item that puts the callee's address on the stack. -/
def isAddrI : Assemble.Instr → Bool
  | .op (.stack (.dup _)) => true
  | .op (.stack (.push _)) => true
  | _ => false

/-- GAS. -/
def isGas0 : Assemble.Instr → Bool
  | .effect .gas 0 => true
  | _ => false

/-- CALL. -/
def isCall7 : Assemble.Instr → Bool
  | .effect (.call .call) 7 => true
  | _ => false

/-- Every CALL of the list comes right after `PUSH 0`, a DUP or PUSH and GAS; `a`, `b`, `c` are the
three items before the list, in order. -/
def patGo : Option Assemble.Instr → Option Assemble.Instr → Option Assemble.Instr →
    List Assemble.Instr → Bool
  | _, _, _, [] => true
  | a, b, c, i :: rest =>
    (!isCall7 i || (a.any isPush0 && b.any isAddrI && c.any isGas0)) && patGo b c (some i) rest

/-- **Every CALL of the program sends the `0` a PUSH put right before it**: `patGo` on every block. -/
def patOk (p : Assemble.Program) : Bool := p.blocks.all (patGo none none none)

/-- What the stack holds after the items `a`, `b`, `c`: the `0` of a `PUSH 0` among them, where a
CALL's value would be. -/
def Inv (a b c : Option Assemble.Instr) (S : List Word) : Prop :=
  (c.any isPush0 = true → S[0]? = some 0) ∧
  (b.any isPush0 = true → c.any isAddrI = true → S[1]? = some 0) ∧
  (a.any isPush0 = true → b.any isAddrI = true → c.any isGas0 = true → S[2]? = some 0)

theorem inv_none (S : List Word) : Inv none none none S := by
  simp [Inv]

/-- After an item that is no PUSH, DUP or GAS, `Inv` asks nothing. -/
theorem inv_other {b c : Option Assemble.Instr} {i : Assemble.Instr} (h1 : isAddrI i = false)
    (h2 : isGas0 i = false) (S : List Word) : Inv b c (some i) S := by
  have h0 : isPush0 i = false := by
    cases i with
    | op op =>
      cases op with
      | stack o => cases o <;> simp_all [isPush0, isAddrI]
      | _ => rfl
    | _ => rfl
  simp [Inv, h0, h1, h2]

theorem inv_push {a b c : Option Assemble.Instr} {S : List Word} (v : Word) (h : Inv a b c S) :
    Inv b c (some (.op (.stack (.push v)))) (v :: S) := by
  refine ⟨fun h0 => ?_, fun h0 _ => ?_, fun _ _ h3 => ?_⟩
  · simp only [Option.any_some, isPush0, beq_iff_eq] at h0
    simp [h0]
  · simpa using h.1 h0
  · simp [isGas0] at h3

theorem inv_dup {a b c : Option Assemble.Instr} {S : List Word} (k : Fin 256) (y : Word)
    (h : Inv a b c S) : Inv b c (some (.op (.stack (.dup k)))) (y :: S) := by
  refine ⟨fun h0 => ?_, fun h0 _ => ?_, fun _ _ h3 => ?_⟩
  · simp [isPush0] at h0
  · simpa using h.1 h0
  · simp [isGas0] at h3

theorem inv_gas {a b c : Option Assemble.Instr} {S : List Word} (g : Word) (h : Inv a b c S) :
    Inv b c (some (.effect .gas 0)) (g :: S) := by
  refine ⟨fun h0 => ?_, fun _ h1 => ?_, fun h1 h2 _ => ?_⟩
  · simp [isPush0] at h0
  · simp [isAddrI] at h1
  · simpa using h.2.1 h1 h2

/-- **The value of a CALL is `0`**, under the pattern and its invariant. -/
theorem value_zero {a b c : Option Assemble.Instr} {i : Assemble.Instr} {rest : List Assemble.Instr}
    {S : List Word} (hp : patGo a b c (i :: rest) = true) (hi : isCall7 i = true) (h : Inv a b c S) :
    S[2]? = some 0 := by
  simp only [patGo, hi, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hp
  exact h.2.2 hp.1.1.1 hp.1.1.2 hp.1.2

/-- The pattern of the rest of a list after its first item. -/
theorem patGo_rest {a b c : Option Assemble.Instr} {i : Assemble.Instr} {rest : List Assemble.Instr}
    (hp : patGo a b c (i :: rest) = true) : patGo b c (some i) rest = true := by
  simp only [patGo, Bool.and_eq_true] at hp
  exact hp.2

/-- A PUSH puts its word on the stack. -/
theorem stepOp_push {ctx : SolarTV.EVM.Context} {v : Word} {S S' : List Word} {m m'}
    (h : stepOp ctx (.stack (.push v)) S m = .ok (S', m')) : S' = v :: S := by
  unfold stepOp at h
  split at h
  · cases h
  · simp only [SolarTV.EVM.stepChecked, SolarTV.EVM.step] at h
    by_cases h1 : 1024 < S.length <;> by_cases h2 : 1024 < S.length + 1 <;> simp_all [Except.map]

/-- A DUP puts a word on the stack. -/
theorem stepOp_dup {ctx : SolarTV.EVM.Context} {k : Fin 256} {S S' : List Word} {m m'}
    (h : stepOp ctx (.stack (.dup k)) S m = .ok (S', m')) : ∃ y, S' = y :: S := by
  unfold stepOp at h
  split at h
  · cases h
  · simp only [SolarTV.EVM.stepChecked, SolarTV.EVM.step] at h
    cases hk : S[k.val]? with
    | none =>
      simp only [hk, Option.map_none] at h
      by_cases hl : 1024 < S.length <;> simp_all [Except.map]
    | some y =>
      refine ⟨y, ?_⟩
      simp only [hk, Option.map_some] at h
      by_cases h1 : 1024 < S.length <;> by_cases h2 : 1024 < S.length + 1 <;> simp_all [Except.map]

/-- **The invariant up to a cut**: over the items `execC` runs before it stops at a cut, the
pattern and `Inv` go on. -/
theorem execC_pat {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {bb : Nat}
    {i : Assemble.Instr} {rest : List Assemble.Instr} {S' : List Word} {s' : SolarTV.Machine.State} :
    ∀ (l : List Assemble.Instr) (a b c : Option Assemble.Instr) (S : List Word)
      (s : SolarTV.Machine.State), patGo a b c l = true → Inv a b c S →
      execC o call bb l S s = .cut i rest S' s' →
      ∃ a' b' c', Inv a' b' c' S' ∧ patGo a' b' c' (i :: rest) = true
  | [], _, _, _, _, _, _, _, h => by simp [execC] at h
  | j :: l, a, b, c, S, s, hp, hI, h => by
    have hp' := patGo_rest hp
    cases j with
    | op op =>
      by_cases hc : cutOp op = true
      · simp only [execC, hc, ite_true] at h
        cases h
        exact ⟨a, b, c, hI, hp⟩
      · simp only [execC, hc, Bool.false_eq_true, ite_false] at h
        split at h
        · cases h
        · rename_i S1 m1 hstep
          refine execC_pat l b c (some (.op op)) S1 _ hp' ?_ h
          cases op with
          | stack so =>
            cases so with
            | push v => rw [stepOp_push hstep]; exact inv_push v hI
            | dup k => obtain ⟨y, rfl⟩ := stepOp_dup hstep; exact inv_dup k y hI
            | _ => exact inv_other rfl rfl S1
          | _ => exact inv_other rfl rfl S1
    | effect e ar =>
      by_cases hc : cutEffect e = true
      · simp only [execC, hc, ite_true] at h
        cases h
        exact ⟨a, b, c, hI, hp⟩
      · have hg : isGas0 (.effect e ar) = false := by
          cases e <;> simp_all [isGas0, cutEffect]
        simp only [execC, hc, Bool.false_eq_true, ite_false] at h
        by_cases hlen : S.length < ar
        · simp [hlen] at h
        · simp only [hlen, ite_false] at h
          cases happ : e.apply o call (S.take ar) s with
          | none => simp [happ] at h
          | some rs =>
            obtain ⟨res, s1⟩ := rs
            simp only [happ] at h
            obtain ⟨S1, h1⟩ : ∃ S1, execC o call bb l S1 s1 = .cut i rest S' s' := by
              revert h
              cases res <;> dsimp only <;> split <;> intro h <;> first | cases h | exact ⟨_, h⟩
            exact execC_pat l b c (some (.effect e ar)) S1 s1 hp' (inv_other rfl hg S1) h1
    | jump t => simp only [execC] at h; split at h <;> cases h
    | jumpi t =>
      simp only [execC] at h
      split at h
      · cases h
      · split at h
        · split at h
          · exact execC_pat l b c (some (.jumpi t)) _ _ hp' (inv_other rfl rfl _) h
          · cases h
        · cases h
    | pushLabel t =>
      simp only [execC] at h
      split at h
      · cases h
      · exact execC_pat l b c (some (.pushLabel t)) _ _ hp' (inv_other rfl rfl _) h
    | jumpDyn => simp only [execC] at h; split at h <;> cases h
    | jumpiDyn =>
      simp only [execC] at h
      split at h
      · split at h
        · exact execC_pat l b c (some .jumpiDyn) _ _ hp' (inv_other rfl rfl _) h
        · cases h
      · cases h
    | jumpTable ts =>
      simp only [execC] at h
      split at h
      · split at h <;> cases h
      · cases h
    | stop => simp [execC] at h
    | ret =>
      simp only [execC] at h
      cases h
      exact ⟨a, b, c, hI, hp⟩
    | revert =>
      simp only [execC] at h
      cases h
      exact ⟨a, b, c, hI, hp⟩
    | invalid => simp [execC] at h

/-! ## Controls -/

/-- A block whose CALL sends the `0` a `PUSH 0` put right before the callee's DUP and GAS. -/
def progZero : Assemble.Program :=
  { blocks := [[.op (.stack (.push 0)), .op (.stack (.dup 5)), .effect .gas 0, .effect (.call .call) 7]] }

/-- The same block with the value `1`. -/
def progOne : Assemble.Program :=
  { blocks := [[.op (.stack (.push 1)), .op (.stack (.dup 5)), .effect .gas 0, .effect (.call .call) 7]] }

/-- The same block with the value on the stack from before the block. -/
def progStack : Assemble.Program :=
  { blocks := [[.op (.stack (.dup 5)), .effect .gas 0, .effect (.call .call) 7]] }

theorem progZero_ok : patOk progZero = true := by decide +kernel
theorem progOne_refused : patOk progOne = false := by decide +kernel
theorem progStack_refused : patOk progStack = false := by decide +kernel

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceValue.execC_pat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms execC_pat

end SolidCore.Refinement.Solar.AssembleTraceValue
