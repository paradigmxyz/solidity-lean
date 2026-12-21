import SolidCore.Refinement.Generic.CanonCmp

/-!
# Equalities established by a branch

A decoder can reject a dirty argument with `x != clean(x)`. After the
guard one program may use the original value while the other uses the
cleaned value. Neither replacement is correct outside this branch.
Use only known equalities, at any depth in a result (including keys,
writes, log arguments and return data). Never turn a nonzero difference
into a strict inequality.
-/

namespace SolidCore.Refinement.Generic.GuardedEq

/-- Only branches witnessing an equality permit a substitution. -/
def binding : WExpr × Bool → Option (WExpr × WExpr)
  | (.bin .eq a b, true) | (.bin .xor a b, false) | (.bin .sub a b, false) => some (b, a)
  | _ => none

variable {ρ : Val} {K : Facts}

theorem binding_ok {p : WExpr × Bool} {a b : WExpr}
    (h : p.1.eval ρ = 0 ↔ p.2 = false) (hit : binding p = some (b, a)) :
    a.eval ρ = b.eval ρ := by
  unfold binding at hit
  split at hit
  · cases hit
    by_cases eq : a.eval ρ = b.eval ρ
    · exact eq
    · simp [WExpr.eval, BinOp.eval, eq] at h
  · cases hit
    exact (xor_iff ρ _ _).mp (h.mpr rfl)
  · cases hit
    exact (diff_zero ρ _ _).mp (h.mpr rfl)
  · contradiction

/-- Use the first match, in the same direction in both trees. Never
recursively search the new term for another match. Also fold a branch-known
zero to `0` and a branch-known nonzero word bounded by `1` to `1`. -/
def replace (e : WExpr) (K : Facts) : Option WExpr :=
  match (K.filterMap binding).lookup e with
  | some r => some r
  | none =>
    match K.lookup e with
    | some false => some (.lit 0)
    | some true => if bound K e ≤ 1 then some (.lit 1) else none
    | none => none

theorem replace_ok {e r : WExpr} (h : K.Hold ρ) (hit : replace e K = some r) :
    r.eval ρ = e.eval ρ := by
  unfold replace at hit
  split at hit
  · rename_i r' hlu
    cases hit
    obtain ⟨l, t, parts, _⟩ := List.lookup_eq_some_iff.mp hlu
    have member : (e, r) ∈ K.filterMap binding := by rw [parts]; simp
    obtain ⟨p, hp, bound⟩ := List.mem_filterMap.mp member
    exact binding_ok (h p hp) bound
  · split at hit
    · rename_i hlu
      cases hit
      have h0 := (Facts.lookup_sound h hlu).mpr rfl
      simp [WExpr.eval, h0]
    · rename_i hlu
      split at hit
      · rename_i hb
        cases hit
        have hne : e.eval ρ ≠ 0 := fun h0 => by simpa using (Facts.lookup_sound h hlu).mp h0
        have hle := Nat.le_trans (bound_sound h e) hb
        have heq : e.eval ρ = 1 := by omega
        simp [WExpr.eval, wordSize, heq]
      · contradiction
    · contradiction

def word (K : Facts) (e : WExpr) : WExpr :=
  match replace e K with
  | some r => r
  | none =>
    match e with
    | .un op a => .un op (word K a)
    | .bin op a b => .bin op (word K a) (word K b)
    | .sinit k => .sinit (word K k)
    | .sel c a b => .sel (word K c) (word K a) (word K b)
    | .hash a b => .hash (word K a) (word K b)
    | t => t

theorem word_ok (h : K.Hold ρ) (e : WExpr) :
    (word K e).eval ρ = e.eval ρ := by
  induction e <;> unfold word <;> split
  all_goals first | solve | apply replace_ok h; assumption | simp_all only [WExpr.eval]

def byte (K : Facts) : OByte → OByte
  | .byteOf e i => .byteOf (word K e) i
  | b => b

theorem byte_ok (h : K.Hold ρ) (b : OByte) :
    (byte K b).eval ρ = b.eval ρ := by
  cases b <;> simp [byte, OByte.eval, word_ok h]

def leaf (K : Facts) : Tree → Tree
  | .halt ok out ws ls =>
    .halt ok (out.map (byte K)) (ws.mapW (word K)) (ls.map (Log.mapL (word K) (byte K)))
  | t => t

theorem leaf_ok (h : K.Hold ρ) (t : Tree) : (leaf K t).eval ρ = t.eval ρ := by
  cases t with
  | ite => rfl
  | halt ok out ws ls =>
    simp only [leaf, Tree.eval, List.map_map, Writes.store_mapW ρ _ (word_ok h)]
    congr 2
    · funext b
      exact byte_ok h b
    · congr 1
      funext l
      exact Log.eval_mapL ρ _ _ (word_ok h) (byte_ok h) l

/-- The fast path does not inspect the facts a second time. -/
def agree (K : Facts) (a b : Tree) : Bool :=
  Tree.agree a b || (leaf K a).beq (leaf K b) ||
    (Tree.comm ((leaf K a).simp K)).beq (Tree.comm ((leaf K b).simp K))

theorem agree_ok (h : K.Hold ρ) {a b : Tree} (ok : agree K a b = true) :
    a.eval ρ = b.eval ρ := by
  simp only [agree, Bool.or_eq_true] at ok
  rcases ok with (fast | slow) | simpSlow
  · exact Tree.eval_of_agree fast ρ
  · rw [← leaf_ok h a, ← leaf_ok h b, Tree.eq_of_beq slow]
  · have heq := congrArg (fun t => t.eval ρ) (Tree.eq_of_beq simpSlow)
    rw [Tree.eval_comm, Tree.eval_comm, Tree.eval_simp h, Tree.eval_simp h,
      leaf_ok h a, leaf_ok h b] at heq
    exact heq

/-- info: 'SolidCore.Refinement.Generic.GuardedEq.agree_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agree_ok

end SolidCore.Refinement.Generic.GuardedEq
