import Verify.LoopSource.Equiv.Obl

/-!
# Observable results that depend on loop variables

A returned word, event or storage value need not be a literal. At an exit
the invariant may identify a header word with a source expression. Compare
the expressions in the sequent solver, not the syntax of the output. Require
the same lengths, order and byte indices. A failed comparison generates a
contradiction obligation for that path, never permission to discard it.
-/

namespace Verify.LoopSource.Equiv.Inv
open SolidCore.Refinement.Generic

namespace Results

abbrev Goals := Option (List F)
def Valid (ρ : Val) (p : Goals) : Prop := ∃ gs, p = some gs ∧ ∀ g ∈ gs, g.Holds ρ

def both (p q : Goals) : Goals := do
  return (← p) ++ (← q)

theorem split {ρ : Val} {p q : Goals} (h : Valid ρ (both p q)) : Valid ρ p ∧ Valid ρ q := by
  obtain ⟨gs, eq, ok⟩ := h
  simp only [both, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at eq
  obtain ⟨l, hl, r, hr, rfl⟩ := eq
  exact ⟨⟨l, hl, fun g hg => ok g (List.mem_append_left _ hg)⟩,
    ⟨r, hr, fun g hg => ok g (List.mem_append_right _ hg)⟩⟩

theorem impossible {ρ : Val} (h : Valid ρ none) : False := by simp [Valid] at h

def align {α : Type} (f : α → α → Goals) : List α → List α → Goals
  | [], [] => some []
  | a :: as, b :: bs => both (f a b) (align f as bs)
  | _, _ => none

theorem align_sound {α β : Type} {f : α → α → Goals} {ρ : Val} {eval : α → β}
    (one : ∀ {a b}, Valid ρ (f a b) → eval a = eval b) :
    ∀ {as bs}, Valid ρ (align f as bs) → as.map eval = bs.map eval
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => (impossible h).elim
  | _ :: _, _ :: _, h => by
    obtain ⟨l, r⟩ := split h
    rw [List.map_cons, List.map_cons, one l, align_sound (f := f) (eval := eval) one r]

def word (a b : WExpr) : Goals := if a = b then some [] else some [.eq a b]

theorem word_sound {ρ : Val} {a b} (h : Valid ρ (word a b)) : a.eval ρ = b.eval ρ := by
  unfold word at h
  split at h
  · congr 1
  · simpa [Valid, F.Holds] using h

def bytePair : OByte → OByte → Goals
  | .byteOf a i, .byteOf b j => if i = j then word a b else none
  | .lit a, .lit b => if a = b then some [] else none
  | _, _ => none

def byte (a b : OByte) : Goals := bytePair a.norm b.norm

theorem byte_sound {ρ : Val} {a b : OByte} (h : Valid ρ (byte a b)) :
    a.eval ρ = b.eval ρ := by
  rw [← OByte.eval_norm ρ a, ← OByte.eval_norm ρ b]
  unfold byte at h
  generalize a.norm = x, b.norm = y at *
  cases x <;> cases y <;> simp only [bytePair] at h
  · split at h
    · subst_vars; rfl
    · exact (impossible h).elim
  · exact (impossible h).elim
  · exact (impossible h).elim
  · split at h
    · subst_vars; simp only [OByte.eval, word_sound h]
    · exact (impossible h).elim

def event (a b : Log) : Goals :=
  both (align word a.topics b.topics) (align byte a.data b.data)

theorem event_sound {ρ : Val} {a b} (h : Valid ρ (event a b)) : Log.eval ρ a = Log.eval ρ b := by
  obtain ⟨l, r⟩ := split h
  exact Prod.ext (align_sound (f := word) (eval := WExpr.eval ρ) word_sound l) (align_sound (f := byte) (eval := OByte.eval ρ) byte_sound r)


def put (a b : WExpr × WExpr) : Goals := both (word a.1 b.1) (word a.2 b.2)

theorem puts_sound {ρ : Val} (n : Nat) :
    ∀ {as bs}, Valid ρ (align put as bs) → Writes.store ρ as n = Writes.store ρ bs n
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => (impossible h).elim
  | (_, _) :: _, (_, _) :: _, h => by
    obtain ⟨p, r⟩ := split h
    obtain ⟨k, v⟩ := split p
    simp only [Writes.store, word_sound k, word_sound v, puts_sound n r]

/-- Compare concrete keys extensionally, falling back to pointwise equality
of the ordered writes. The latter also works for arbitrary computed keys:
equal ordered updates agree at every slot, even with aliasing. -/
def stores (a b : Writes) : Goals :=
  haltGoals (.halt true [] a []) (.halt true [] b []) <|> align put a b

theorem stores_sound {ρ : Val} (ok : ρ.Ok) {a b} (h : Valid ρ (stores a b)) :
    Writes.store ρ a = Writes.store ρ b := by
  cases hg : haltGoals (.halt true [] a []) (.halt true [] b []) with
  | none =>
    simp only [stores, hg] at h
    exact funext fun n => puts_sound n h
  | some gs =>
    rw [stores, hg] at h
    change Results.Valid ρ (some gs) at h
    obtain ⟨_, same, h⟩ := h
    cases same
    exact congrArg (·.storage) (halt_obs ok hg h)

def compare (ok : Bool) (out out' : List OByte) (ws ws' : Writes) (ls ls' : List Log) : Goals :=
  both (align byte out out') (if ok then both (stores ws ws') (align event ls ls') else some [])

theorem compare_sound {ρ : Val} (ok : ρ.Ok) {k out out' ws ws' ls ls'}
    (h : Valid ρ (compare k out out' ws ws' ls ls')) :
    ((Tree.halt k out ws ls).eval ρ).obs = ((Tree.halt k out' ws' ls').eval ρ).obs := by
  obtain ⟨o, rest⟩ := split h
  have eo := align_sound (f := byte) (eval := OByte.eval ρ) byte_sound o
  cases k with
  | false => simp only [Tree.eval, Res.obs, eo, Bool.false_eq_true, ↓reduceIte]
  | true =>
    obtain ⟨hw, hl⟩ := split rest
    have el := align_sound (f := event) (eval := Log.eval ρ) event_sound hl
    simp only [Tree.eval, Res.obs, eo, el, stores_sound ok hw, ↓reduceIte]

end Results

/-- Emit one equality per distinct word pair, not one per byte of the
same word. If either length differs, the path must be unreachable. -/
def resultGoals : Tree → Tree → Option (List F)
  | .halt ok out ws ls, .halt ok' out' ws' ls' =>
    if ok = ok' then
      (Results.compare ok out out' ws ws' ls ls').map List.eraseDups
    else some [.lt (.lit 0) (.lit 0)]
  | _, _ => none

theorem resultGoals_sound {ρ : Val} (hρ : ρ.Ok) {H H' : Tree} {gs : List F}
    (h : resultGoals H H' = some gs) (hg : ∀ g ∈ gs, g.Holds ρ) :
    (H.eval ρ).obs = (H'.eval ρ).obs := by
  cases H with
  | ite => simp [resultGoals] at h
  | halt ok out ws ls =>
  cases H' with
  | ite => simp [resultGoals] at h
  | halt ok' out' ws' ls' =>
  simp only [resultGoals] at h
  split at h
  · subst_vars
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Results.compare_sound hρ ⟨ps, hp, fun g hm => hg g (List.mem_eraseDups.mpr hm)⟩
  · cases h
    exact absurd (hg _ (List.mem_singleton_self _)) (by simp [F.Holds, WExpr.eval])


/-- Retain the existing literal comparison (and exact obligation order)
whenever it applies. Fall back to proving the words equal on this path. -/
def exitGoals (a b : Tree) : Option (List F) :=
  haltGoals a b <|> resultGoals a b

theorem exitGoals_sound {ρ : Val} (hρ : ρ.Ok) {H H' : Tree} {gs : List F}
    (h : exitGoals H H' = some gs) (hg : ∀ g ∈ gs, g.Holds ρ) :
    (H.eval ρ).obs = (H'.eval ρ).obs := by
  unfold exitGoals at h
  cases e : haltGoals H H' with
  | some l => rw [e] at h; cases h; exact halt_obs hρ e hg
  | none => rw [e] at h; exact resultGoals_sound hρ h hg

end Verify.LoopSource.Equiv.Inv
/-- info: 'Verify.LoopSource.Equiv.Inv.exitGoals_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Verify.LoopSource.Equiv.Inv.exitGoals_sound
