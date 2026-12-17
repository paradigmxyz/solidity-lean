import SolidCore.Refinement.Generic.Simp

/-!
# Comparisons in one spelling

`Tree.canon` (Simp.lean) compares canonical forms with equality, so two trees that agree on every
call but spell a comparison differently are reported as differing. This module adds one more
pass over the canonical form, `Tree.cmpCanon`, which spells every comparison one way:

* `gt a b` is `lt b a`, when neither operand is a constant.
* A strict comparison against a constant is `gt x c`: `lt x k` is `iszero (gt x (k - 1))` (`0` when
  `k = 0`), `lt c x` and `gt x c` are `gt x c` (`0` when `c` is the largest word), and `gt c x` is
  `iszero (gt x (c - 1))` (`0` when `c = 0`). That is the spelling `Facts.bound` reads, so a later
  `Tree.canon` bounds the word on the branch, and a dominated overflow test such as the checked
  add's `lt (x + 1) x` under `lt x max` folds to `0` (`sLt`).
* `eq x 0` (either side) is `iszero x`; a double zero test is `gt x 0`.
* `eq x max` (either side), for the largest word `max`, is `gt x (max - 1)`.

A branch on `iszero c` then takes the swapped sides (`Tree.canon`'s `splitNeg`), so
`ite (gt x 5) r s` and `ite (lt x 6) s r` meet, and so do the require `lt x max` with its overflow
test and one `eq x max`. Each rewrite keeps a word's value (`WExpr.eval_cmp`), so
`Tree.eval_cmpCanon` and `Tree.eval_of_agree` keep the comparison semantic.

`Tree.agree` is the check a stage would use: the old comparison, or the new one when the old one
fails, so everything the old comparison accepts it accepts.

-/

namespace SolidCore.Refinement.Generic

/-- A comparison or equality on rewritten operands, in the one spelling. -/
def cmpBin : BinOp → WExpr → WExpr → WExpr
  | .gt, a, .lit c =>
    if c % wordSize = maxWord then .lit 0 else .bin .gt a (.lit (c % wordSize))
  | .gt, .lit c, b =>
    if c % wordSize = 0 then .lit 0 else .un .iszero (.bin .gt b (.lit (c % wordSize - 1)))
  | .gt, a, b => .bin .lt b a
  | .lt, a, .lit k =>
    if k % wordSize = 0 then .lit 0 else .un .iszero (.bin .gt a (.lit (k % wordSize - 1)))
  | .lt, .lit c, b =>
    if c % wordSize = maxWord then .lit 0 else .bin .gt b (.lit (c % wordSize))
  | .eq, a, .lit m =>
    if m % wordSize = 0 then .un .iszero a
    else if m % wordSize = maxWord then .bin .gt a (.lit (maxWord - 1)) else .bin .eq a (.lit m)
  | .eq, .lit m, a =>
    if m % wordSize = 0 then .un .iszero a
    else if m % wordSize = maxWord then .bin .gt a (.lit (maxWord - 1)) else .bin .eq (.lit m) a
  | op, a, b => .bin op a b

theorem cmpBin_eval (ρ : Val) (op : BinOp) (a b : WExpr) :
    (cmpBin op a b).eval ρ = (WExpr.bin op a b).eval ρ := by
  have ha := a.eval_lt ρ
  have hb := b.eval_lt ρ
  have hW : (1 : Nat) < wordSize := by decide
  unfold cmpBin
  split <;> (repeat' split) <;>
    simp only [WExpr.eval] at * <;>
    simp only [BinOp.eval, UnOp.eval] at * <;>
    simp only [maxWord, wordSize] at * <;>
    (repeat' split) <;> omega

/-- A double zero test converts a word to a Boolean. It does not return the
original word, which need not have been zero or one. -/
def cmpUn : UnOp → WExpr → WExpr
  | .iszero, .un .iszero a => .bin .gt a (.lit 0)
  | op, a => .un op a

theorem cmpUn_eval (ρ : Val) (op : UnOp) (a : WExpr) :
    (cmpUn op a).eval ρ = (WExpr.un op a).eval ρ := by
  unfold cmpUn
  split
  · rename_i x
    by_cases h : x.eval ρ = 0 <;> simp [WExpr.eval, BinOp.eval, UnOp.eval, wordSize, h, Nat.pos_iff_ne_zero]
  · rfl
/-- Every comparison of a word in the one spelling, bottom up. -/
def WExpr.cmp : WExpr → WExpr
  | .lit n => .lit n
  | .arg i => .arg i
  | .init k => .init k
  | .un op a => cmpUn op a.cmp
  | .bin op a b => cmpBin op a.cmp b.cmp
  | .sinit k => .sinit k.cmp
  | .sel c a b => .sel c.cmp a.cmp b.cmp
  | .hash a b => .hash a.cmp b.cmp
  | .caller => .caller

theorem WExpr.eval_cmp (ρ : Val) : ∀ e : WExpr, e.cmp.eval ρ = e.eval ρ
  | .lit _ => rfl
  | .arg _ => rfl
  | .init _ => rfl
  | .un op a => by rw [WExpr.cmp, cmpUn_eval]; simp only [WExpr.eval, WExpr.eval_cmp ρ a]
  | .bin op a b => by
    rw [WExpr.cmp, cmpBin_eval]; simp only [WExpr.eval, WExpr.eval_cmp ρ a, WExpr.eval_cmp ρ b]
  | .sinit k => by simp only [WExpr.cmp, WExpr.eval, WExpr.eval_cmp ρ k]
  | .sel c a b => by
    simp only [WExpr.cmp, WExpr.eval, WExpr.eval_cmp ρ c, WExpr.eval_cmp ρ a, WExpr.eval_cmp ρ b]
  | .hash a b => by simp only [WExpr.cmp, WExpr.eval, WExpr.eval_cmp ρ a, WExpr.eval_cmp ρ b]
  | .caller => rfl

/-- A byte of output, its word's comparisons in the one spelling. -/
def OByte.cmp : OByte → OByte
  | .lit b => .lit b
  | .byteOf e i => .byteOf e.cmp i

theorem OByte.eval_cmp (ρ : Val) (b : OByte) : b.cmp.eval ρ = b.eval ρ := by
  cases b <;> simp [OByte.cmp, OByte.eval, WExpr.eval_cmp]

/-- Every word of a tree, its comparisons in the one spelling. -/
def Tree.cmp : Tree → Tree
  | .halt ok out ws ls =>
    .halt ok (out.map OByte.cmp) (ws.mapW WExpr.cmp) (ls.map (Log.mapL WExpr.cmp OByte.cmp))
  | .ite c t e => .ite c.cmp t.cmp e.cmp

theorem Tree.eval_cmp (ρ : Val) : ∀ T : Tree, T.cmp.eval ρ = T.eval ρ
  | .halt ok out ws ls => by
    simp only [Tree.cmp, Tree.eval, List.map_map, Writes.store_mapW ρ _ (WExpr.eval_cmp ρ)]
    congr 2
    · funext b
      exact OByte.eval_cmp ρ b
    · congr 1
      funext l
      exact Log.eval_mapL ρ _ _ (WExpr.eval_cmp ρ) (OByte.eval_cmp ρ) l
  | .ite c t e => by simp only [Tree.cmp, Tree.eval, WExpr.eval_cmp, Tree.eval_cmp ρ t, Tree.eval_cmp ρ e]

/-- A canonical form with its comparisons in the one spelling, canonical again: twice, so the
bounds and negations the first respelling exposes are used and respelled. -/
def Tree.cmpCanon (U : Tree) : Tree := ((U.cmp.canon).cmp).canon

/-- **The canonical form with comparisons in one spelling.** -/
def Tree.canonCmp (T : Tree) : Tree := T.canon.cmpCanon

theorem Tree.eval_cmpCanon (ρ : Val) (U : Tree) : U.cmpCanon.eval ρ = U.eval ρ := by
  rw [Tree.cmpCanon, Tree.eval_canon, Tree.eval_cmp, Tree.eval_canon, Tree.eval_cmp]

theorem Tree.eval_canonCmp (ρ : Val) (T : Tree) : T.canonCmp.eval ρ = T.eval ρ := by
  rw [Tree.canonCmp, Tree.eval_cmpCanon, Tree.eval_canon]

/-! ## Checked arithmetic in one spelling, and a select as a branch

Equivalent spellings of a word, SolidCore's check against solar's (`arithBin`, bottom up in
`WExpr.arith`):

* `lt (add x 1) x`, the overflow check of a checked `x + 1`, is `iszero (add x 1)`: `x + 1`
  wraps exactly when it is zero, which is solar's test.
* `eq (div (mul a c) c) a`, what is left of `uint256`'s mul overflow check by a nonzero constant
  `c` once `iszero c` folds, is `iszero (gt a (maxWord / c))`: `a * c` does not wrap exactly
  when `a ≤ maxWord / c`, solar's range check.
* `add a a` is `mul a 2`.
* Equality with the low bits of a word is a range check against the same mask.
* A constant logical shift is a multiply or unsigned divide by a power of two.
  Normalizing it before comparing the products handles overflow checks in either order.

`Tree.unsel` splits a returned select into a branch. It also recognizes the
branch-free forms `x * iszero(c)` and `y + (x - y) * c` (with a Boolean multiplier).
`Tree.canonArith` applies both to the comparison
form and brings it to canonical form again. Each rewrite keeps every word's value and every
call's result (`WExpr.eval_arith`, `Tree.eval_unsel`). -/

/-- `lt (add x 1) x` as `iszero (add x 1)`. -/
def arithLt (a b : WExpr) : Option WExpr :=
  match a with
  | .bin .add x (.lit c) => if x = b ∧ c % wordSize = 1 then some (.un .iszero a) else none
  | _ => none

/-- `eq (div (mul a c) c) a`, `c` a nonzero constant, as `iszero (gt a (maxWord / c))`. -/
def arithEq (a b : WExpr) : Option WExpr :=
  match a with
  | .bin .div (.bin .mul x (.lit c)) (.lit c') =>
    if x = b ∧ c' % wordSize = c % wordSize ∧ 0 < c % wordSize then
      some (.un .iszero (.bin .gt x (.lit (maxWord / (c % wordSize)))))
    else none
  | _ => none

/-- Checking equality with the low bits is an unsigned range check.
Do not apply it to an arbitrary bit mask, even if it has the right width. -/
def maskRange (x mask b : WExpr) : Option WExpr := do
  let k ← mask.lit?
  let m := k % wordSize
  if x = b ∧ m + 1 = 2 ^ (m + 1).log2 then
    return .un .iszero (.bin .gt x (.lit m))
  else none

def maskedEq : WExpr → WExpr → Option WExpr
  | .bin .and x m, b => maskRange x m b <|> maskRange m x b
  | _, _ => none

def arithOrdered (a b : WExpr) : Option WExpr := arithEq a b <|> maskedEq a b

/-- A constant shift is multiplication or unsigned division by a
power of two. The amount is a word: compare it after reduction and
never construct a power outside the word range. -/
def arithShift (op : BinOp) (a b : WExpr) : Option WExpr := do
  let k ← a.lit?
  let n := k % wordSize
  if n < 256 then return .bin op b (.lit (2 ^ n))
  return .lit 0

/-- An arithmetic spelling, when it applies. -/
def arithBin : BinOp → WExpr → WExpr → Option WExpr
  | .lt, a, b => arithLt a b
  | .eq, a, b => arithOrdered a b <|> arithOrdered b a
  | .shl, a, b => arithShift .mul a b
  | .shr, a, b => arithShift .div a b
  | .add, a, b => if a = b then some (.bin .mul a (.lit 2)) else none
  | _, _, _ => none

/-- `a * k` does not wrap exactly when the wrapped product divided by `k` is `a`. -/
theorem mul_div_eq_iff {a k : Nat} (hk : 0 < k) :
    a * k % wordSize / k = a ↔ a ≤ maxWord / k := by
  rw [Nat.le_div_iff_mul_le hk]
  constructor
  · intro h
    rcases Nat.lt_or_ge (a * k) wordSize with hlt | hge
    · exact Nat.le_sub_one_of_lt hlt
    · exfalso
      have h1 : a * k % wordSize < wordSize := Nat.mod_lt _ (by decide)
      have h2 : a * k % wordSize / k * k ≤ a * k % wordSize := Nat.div_mul_le_self _ _
      rw [h] at h2
      omega
  · intro h
    have hlt : a * k < wordSize := Nat.lt_of_le_of_lt h (Nat.sub_one_lt (by decide))
    rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hk]

theorem arithLt_eval (ρ : Val) {a b e : WExpr} (h : arithLt a b = some e) :
    e.eval ρ = (WExpr.bin .lt a b).eval ρ := by
  have hW : (1 : Nat) < wordSize := by decide
  cases a with
  | bin op x y =>
    cases y with
    | lit c =>
      cases op
      case add =>
        simp only [arithLt] at h
        split at h
        · rename_i hc
          obtain ⟨rfl, hc1⟩ := hc
          simp only [Option.some.injEq] at h
          subst h
          have hx := x.eval_lt ρ
          simp only [WExpr.eval, BinOp.eval, UnOp.eval, hc1, Nat.mod_mod]
          generalize x.eval ρ = v at hx ⊢
          by_cases hs : v + 1 < wordSize
          · rw [Nat.mod_eq_of_lt hs]
            have h1 : ¬ v + 1 = 0 := by omega
            have h2 : ¬ v + 1 < v := by omega
            simp [h1, h2]
          · have he : v + 1 = wordSize := by omega
            have h2 : 0 < v := by omega
            rw [he, Nat.mod_self]
            simp [h2]
        · simp at h
      all_goals simp [arithLt] at h
    | _ => cases op <;> simp [arithLt] at h
  | _ => simp [arithLt] at h

theorem arithEq_eval (ρ : Val) {a b e : WExpr} (h : arithEq a b = some e) :
    e.eval ρ = (WExpr.bin .eq a b).eval ρ := by
  cases a with
  | bin op m y =>
    cases y with
    | lit c' =>
      cases m with
      | bin op' x z =>
        cases z with
        | lit c =>
          cases op <;> cases op' <;> simp only [arithEq, reduceCtorEq] at h <;>
            try (simp at h; done)
          split at h
          · rename_i hc
            obtain ⟨rfl, hcc, hpos⟩ := hc
            simp only [Option.some.injEq] at h
            subst h
            have hW1 : (1 : Nat) % wordSize = 1 := Nat.mod_eq_of_lt (by decide)
            have hq : maxWord / (c % wordSize) < wordSize :=
              Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_one_lt (by decide))
            have key := mul_div_eq_iff (a := x.eval ρ) hpos
            have hprod : x.eval ρ * (c % wordSize) % wordSize < wordSize := Nat.mod_lt _ (by decide)
            have hdiv : x.eval ρ * (c % wordSize) % wordSize / (c % wordSize) < wordSize :=
              Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hprod
            have hL : (WExpr.un .iszero (.bin .gt x (.lit (maxWord / (c % wordSize))))).eval ρ =
                if x.eval ρ ≤ maxWord / (c % wordSize) then 1 else 0 := by
              show (if (if (maxWord / (c % wordSize)) % wordSize < x.eval ρ then 1 else 0) % wordSize = 0
                then 1 else 0) % wordSize = _
              rw [Nat.mod_eq_of_lt hq]
              by_cases h1 : x.eval ρ ≤ maxWord / (c % wordSize)
              · rw [if_neg (Nat.not_lt.mpr h1), Nat.zero_mod, if_pos rfl, if_pos h1, hW1]
              · rw [if_pos (Nat.lt_of_not_le h1), hW1, if_neg (by decide), if_neg h1, Nat.zero_mod]
            have hR : (WExpr.bin .eq (.bin .div (.bin .mul x (.lit c)) (.lit c')) x).eval ρ =
                if x.eval ρ * (c % wordSize) % wordSize / (c % wordSize) = x.eval ρ then 1 else 0 := by
              show (if (if c' % wordSize = 0 then 0
                  else x.eval ρ * (c % wordSize) % wordSize % wordSize / (c' % wordSize)) % wordSize =
                  x.eval ρ then 1 else 0) % wordSize = _
              rw [hcc, if_neg (Nat.pos_iff_ne_zero.mp hpos), Nat.mod_mod, Nat.mod_eq_of_lt hdiv]
              split <;> simp [hW1]
            rw [hL, hR]
            by_cases h1 : x.eval ρ ≤ maxWord / (c % wordSize)
            · rw [if_pos h1, if_pos (key.mpr h1)]
            · rw [if_neg h1, if_neg (fun h => h1 (key.mp h))]
          · simp at h
        | _ => cases op <;> cases op' <;> simp [arithEq] at h
      | _ => cases op <;> simp [arithEq] at h
    | _ => cases op <;> cases m <;> simp [arithEq] at h
  | _ => simp [arithEq] at h

theorem maskRange_eval (ρ : Val) {x m b e : WExpr} (h : maskRange x m b = some e) :
    e.eval ρ = (WExpr.bin .eq (.bin .and x m) b).eval ρ := by
  simp only [maskRange, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  have := WExpr.eq_of_lit? hk
  subst m
  simp at h

  obtain ⟨⟨rfl, hm⟩, rfl⟩ := h
  have hm' := Nat.and_two_pow_sub_one_eq_mod (x.eval ρ) (k % wordSize + 1).log2
  rw [← hm, Nat.add_sub_cancel] at hm'
  have hfit : x.eval ρ &&& (k % wordSize) < wordSize :=
    Nat.lt_of_le_of_lt Nat.and_le_left (WExpr.eval_lt ρ x)
  simp only [WExpr.eval, BinOp.eval, UnOp.eval, Nat.mod_mod, Nat.mod_eq_of_lt hfit]
  simp only [hm']
  by_cases hle : k % wordSize < x.eval ρ
  · have diff : x.eval ρ % (k % wordSize + 1) ≠ x.eval ρ :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hle)
    simp [hle, diff]
  · rw [Nat.mod_eq_of_lt (show x.eval ρ < k % wordSize + 1 by omega)]
    simp [hle]

theorem maskedEq_eval (ρ : Val) {a b e : WExpr} (h : maskedEq a b = some e) :
    e.eval ρ = (WExpr.bin .eq a b).eval ρ := by
  cases a <;> try contradiction
  case bin op x m =>
    cases op <;> try contradiction
    simp only [maskedEq] at h
    cases left : maskRange x m b with
    | some y =>
      simp [left] at h
      exact maskRange_eval ρ (h ▸ left)
    | none =>
      simp [left] at h
      rw [maskRange_eval ρ h]
      simp only [WExpr.eval, BinOp.eval, Nat.and_comm (m.eval ρ) (x.eval ρ)]
      rfl

theorem arithOrdered_eval (ρ : Val) {a b e : WExpr} (h : arithOrdered a b = some e) :
    e.eval ρ = (WExpr.bin .eq a b).eval ρ := by
  unfold arithOrdered at h
  cases left : arithEq a b with
  | some x =>
    simp [left] at h
    exact arithEq_eval ρ (h ▸ left)
  | none =>
    simp [left] at h
    exact maskedEq_eval ρ h

theorem arithShift_eval (ρ : Val) {op alt : BinOp} {a b e : WExpr}
    (hop : (op = .shl ∧ alt = .mul) ∨ (op = .shr ∧ alt = .div))
    (h : arithShift alt a b = some e) :
    e.eval ρ = (WExpr.bin op a b).eval ρ := by
  simp only [arithShift, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  have he := WExpr.eq_of_lit? hk
  subst a
  by_cases hlt : k % wordSize < 256
  · have fit : 2 ^ (k % wordSize) < wordSize :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    have pos : 2 ^ (k % wordSize) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    simp [hlt] at h
    subst e
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [WExpr.eval, BinOp.eval, hlt, Nat.mod_eq_of_lt fit, pos, ↓reduceIte]
  · simp [hlt] at h
    subst e
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [WExpr.eval, BinOp.eval, hlt]

theorem arithOrdered_either_eval (ρ : Val) {a b e : WExpr}
    (h : (arithOrdered a b <|> arithOrdered b a) = some e) :
    e.eval ρ = (WExpr.bin .eq a b).eval ρ := by
  cases left : arithOrdered a b with
  | some x =>
    simp [left] at h
    exact arithOrdered_eval ρ (h ▸ left)
  | none =>
    simp [left] at h
    rw [arithOrdered_eval ρ h]
    simp only [WExpr.eval, BinOp.eval, show b.eval ρ = a.eval ρ ↔ a.eval ρ = b.eval ρ from eq_comm]

theorem arithBin_eval (ρ : Val) {op : BinOp} {a b e : WExpr} (h : arithBin op a b = some e) :
    e.eval ρ = (WExpr.bin op a b).eval ρ := by
  cases op
  case lt => exact arithLt_eval ρ h
  case eq => exact arithOrdered_either_eval ρ h
  case shl => exact arithShift_eval ρ (.inl ⟨rfl, rfl⟩) h
  case shr => exact arithShift_eval ρ (.inr ⟨rfl, rfl⟩) h
  case add =>
    simp only [arithBin] at h
    split at h
    · rename_i hab
      subst hab
      simp only [Option.some.injEq] at h
      subst h
      simp only [WExpr.eval, BinOp.eval, Nat.mod_mod]
      rw [Nat.mod_eq_of_lt (show 2 < wordSize by decide)]
      congr 1
      omega
    · simp at h
  all_goals simp [arithBin] at h

/-- Every word with its arithmetic in the one spelling, bottom up. -/
def WExpr.arith : WExpr → WExpr
  | .lit n => .lit n
  | .arg i => .arg i
  | .init k => .init k
  | .un op a => .un op a.arith
  | .bin op a b => (arithBin op a.arith b.arith).getD (.bin op a.arith b.arith)
  | .sinit k => .sinit k.arith
  | .sel c a b => .sel c.arith a.arith b.arith
  | .hash a b => .hash a.arith b.arith
  | .caller => .caller

theorem WExpr.eval_arith (ρ : Val) : ∀ e : WExpr, e.arith.eval ρ = e.eval ρ
  | .lit _ => rfl
  | .arg _ => rfl
  | .init _ => rfl
  | .un op a => by simp only [WExpr.arith, WExpr.eval, WExpr.eval_arith ρ a]
  | .bin op a b => by
    simp only [WExpr.arith]
    cases h : arithBin op a.arith b.arith with
    | none => simp only [Option.getD_none, WExpr.eval, WExpr.eval_arith ρ a, WExpr.eval_arith ρ b]
    | some e =>
      simp only [Option.getD_some, arithBin_eval ρ h]
      simp only [WExpr.eval, WExpr.eval_arith ρ a, WExpr.eval_arith ρ b]
  | .sinit k => by simp only [WExpr.arith, WExpr.eval, WExpr.eval_arith ρ k]
  | .sel c a b => by
    simp only [WExpr.arith, WExpr.eval, WExpr.eval_arith ρ c, WExpr.eval_arith ρ a,
      WExpr.eval_arith ρ b]
  | .hash a b => by simp only [WExpr.arith, WExpr.eval, WExpr.eval_arith ρ a, WExpr.eval_arith ρ b]
  | .caller => rfl

/-- A byte of output, its word's arithmetic in the one spelling. -/
def OByte.arith : OByte → OByte
  | .lit b => .lit b
  | .byteOf e i => .byteOf e.arith i

theorem OByte.eval_arith (ρ : Val) (b : OByte) : b.arith.eval ρ = b.eval ρ := by
  cases b <;> simp [OByte.arith, OByte.eval, WExpr.eval_arith]

/-- Every word of a tree, its arithmetic in the one spelling. -/
def Tree.arith : Tree → Tree
  | .halt ok out ws ls =>
    .halt ok (out.map OByte.arith) (ws.mapW WExpr.arith) (ls.map (Log.mapL WExpr.arith OByte.arith))
  | .ite c t e => .ite c.arith t.arith e.arith

theorem Tree.eval_arith (ρ : Val) : ∀ T : Tree, T.arith.eval ρ = T.eval ρ
  | .halt ok out ws ls => by
    simp only [Tree.arith, Tree.eval, List.map_map, Writes.store_mapW ρ _ (WExpr.eval_arith ρ)]
    congr 2
    · funext b
      exact OByte.eval_arith ρ b
    · congr 1
      funext l
      exact Log.eval_mapL ρ _ _ (WExpr.eval_arith ρ) (OByte.eval_arith ρ) l
  | .ite c t e => by
    simp only [Tree.arith, Tree.eval, WExpr.eval_arith, Tree.eval_arith ρ t, Tree.eval_arith ρ e]

/-- A byte of output with the word `w` read as `r`. -/
def OByte.subst (w r : WExpr) : OByte → OByte
  | .byteOf e i => if e = w then .byteOf r i else .byteOf e i
  | b => b

theorem OByte.eval_subst (ρ : Val) {w r : WExpr} (h : r.eval ρ = w.eval ρ) (b : OByte) :
    (b.subst w r).eval ρ = b.eval ρ := by
  cases b with
  | lit b => rfl
  | byteOf e i =>
    simp only [OByte.subst]
    split
    · rename_i he
      subst he
      simp only [OByte.eval, h]
    · rfl

namespace Choice

/-- A branchless choice `base + (x - base) * c`. Requiring a Boolean
multiplier matters: 2 would extrapolate instead of selecting. -/
def factor (base c : WExpr) : WExpr → Option (WExpr × WExpr × WExpr)
  | .bin .sub x y =>
    if y = base ∧ bound [] c ≤ 1 then some (c, x, base) else none
  | _ => none

def blend (base : WExpr) : WExpr → Option (WExpr × WExpr × WExpr)
  | .bin .mul x y => factor base y x <|> factor base x y
  | _ => none

def arms : WExpr → Option (WExpr × WExpr × WExpr)
  | .sel c x y => some (c, x, y)
  | .bin .mul x (.un .iszero c) => some (c, .lit 0, x)
  | .bin .mul (.un .iszero c) y => some (c, .lit 0, y)
  | .bin .add x y => blend x y <|> blend y x
  | _ => none

theorem factor_eval (ρ : Val) {base k d c x y : WExpr}
    (h : factor base k d = some (c, x, y)) :
    (WExpr.bin .add base (.bin .mul d k)).eval ρ = (WExpr.sel c x y).eval ρ := by
  unfold factor at h
  split at h
  · simp at h
    obtain ⟨⟨rfl, bit⟩, rfl, rfl, rfl⟩ := h
    have hb := Nat.le_trans (bound_sound (ρ := ρ) (K := []) (by simp [Facts.Hold]) k) bit
    rename_i a b
    have hy := b.eval_lt ρ
    have hx := a.eval_lt ρ
    rcases (show k.eval ρ = 0 ∨ k.eval ρ = 1 by omega) with hz | ho
    · simp [WExpr.eval, BinOp.eval, hz, Nat.mod_eq_of_lt hy]
    · simp only [WExpr.eval, BinOp.eval, ho, Nat.mod_mod, Nat.mul_one, Nat.one_ne_zero, ↓reduceIte]
      rw [Nat.add_mod_mod, show b.eval ρ + (a.eval ρ + (wordSize - b.eval ρ)) =
        a.eval ρ + wordSize by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · contradiction

theorem blend_eval (ρ : Val) {base product c x y : WExpr}
    (h : blend base product = some (c, x, y)) :
    (WExpr.bin .add base product).eval ρ = (WExpr.sel c x y).eval ρ := by
  unfold blend at h
  split at h
  · rename_i a b
    cases left : factor base b a with
    | some f =>
      simp [left] at h
      exact factor_eval ρ (h ▸ left)
    | none =>
      simp [left] at h
      rw [← factor_eval ρ h]
      simp only [WExpr.eval, BinOp.eval, Nat.mul_comm (a.eval ρ) (b.eval ρ)]
  · contradiction

theorem zero_eval (ρ : Val) (c x : WExpr) :
    (WExpr.bin .mul x (.un .iszero c)).eval ρ = (WExpr.sel c (.lit 0) x).eval ρ := by
  by_cases hc : c.eval ρ = 0
  · simp [WExpr.eval, UnOp.eval, BinOp.eval, hc, Nat.mod_eq_of_lt (x.eval_lt ρ)]
  · simp [WExpr.eval, UnOp.eval, BinOp.eval, hc]

theorem arms_eval (ρ : Val) {word c x y : WExpr} (h : arms word = some (c, x, y)) :
    word.eval ρ = (WExpr.sel c x y).eval ρ := by
  unfold arms at h
  split at h
  · simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact zero_eval ρ _ _
  · simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [← zero_eval]
    simp only [WExpr.eval, BinOp.eval, Nat.mul_comm]
  · rename_i a b
    cases left : blend a b with
    | some f =>
      simp [left] at h
      exact blend_eval ρ (h ▸ left)
    | none =>
      simp [left] at h
      rw [← blend_eval ρ h]
      simp only [WExpr.eval, BinOp.eval, Nat.add_comm]
  · contradiction

end Choice

def OByte.sel? : OByte → Option (WExpr × WExpr × WExpr × WExpr)
  | .byteOf w _ => (Choice.arms w).map (w, ·)
  | _ => none

theorem OByte.selected_eval (ρ : Val) {b : OByte} {w c x y : WExpr}
    (h : b.sel? = some (w, c, x, y)) : w.eval ρ = (WExpr.sel c x y).eval ρ := by
  cases b with
  | lit => contradiction
  | byteOf w' _ =>
    simp only [OByte.sel?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, ha, rfl, rfl⟩ := h
    exact Choice.arms_eval ρ ha

/-- Split one result word at a time. Do not expand every combination
of conditional values in a large output. -/
def Tree.unsel : Tree → Tree
  | .halt ok out ws ls =>
    match out.findSome? OByte.sel? with
    | some (w, c, x, y) =>
      .ite c (.halt ok (out.map (OByte.subst w x)) ws ls)
        (.halt ok (out.map (OByte.subst w y)) ws ls)
    | none => .halt ok out ws ls
  | .ite c t e => .ite c t.unsel e.unsel

theorem Tree.eval_unsel (ρ : Val) : ∀ T : Tree, T.unsel.eval ρ = T.eval ρ
  | .halt ok out ws ls => by
    simp only [Tree.unsel]
    split
    · rename_i w c x y hf
      obtain ⟨b, -, hb⟩ := List.exists_of_findSome?_eq_some hf
      have hw := OByte.selected_eval ρ hb
      simp only [Tree.eval]
      split <;> rename_i hc <;>
        simp only [WExpr.eval, hc, ↓reduceIte] at hw <;>
        simp only [List.map_map] <;> congr 2 <;> funext b <;> exact OByte.eval_subst ρ hw.symm b
    · rfl
  | .ite c t e => by
    simp only [Tree.unsel, Tree.eval, Tree.eval_unsel ρ t, Tree.eval_unsel ρ e]


/-- **The comparison form with its arithmetic in the one spelling and its selects as branches**,
canonical again. -/
def Tree.canonArith (T : Tree) : Tree := T.canonCmp.arith.unsel.canon

theorem Tree.eval_canonArith (ρ : Val) (T : Tree) : T.canonArith.eval ρ = T.eval ρ := by
  rw [Tree.canonArith, Tree.eval_canon, Tree.eval_unsel, Tree.eval_arith, Tree.eval_canonCmp]

/-- The arithmetic form (`canonArith`) with commutative operands in one order (`Tree.comm`). -/
def Tree.canonArithComm (T : Tree) : Tree := T.canonArith.comm

theorem Tree.eval_canonArithComm (ρ : Val) (T : Tree) : T.canonArithComm.eval ρ = T.eval ρ := by
  rw [Tree.canonArithComm, Tree.eval_comm, Tree.eval_canonArith]

/-- Two trees agree: their canonical forms are equal, or, failing that, the forms with their
comparisons in one spelling are, or, failing that, the forms with their arithmetic in one spelling
and their selects as branches are; failing those, the canonical or arithmetic forms are equal once
the operands of every commutative operation are in one order (`Tree.comm`, a last pass, so the
passes before it see the operands as written). -/
def Tree.agree (t1 t2 : Tree) : Bool :=
  t1.canon.beq t2.canon || t1.canonCmp.beq t2.canonCmp || t1.canonArith.beq t2.canonArith ||
    t1.canonComm.beq t2.canonComm || t1.canonArithComm.beq t2.canonArithComm

/-- **Agreeing trees are equal on every call.** -/
theorem Tree.eval_of_agree {t1 t2 : Tree} (h : Tree.agree t1 t2 = true) (ρ : Val) :
    t1.eval ρ = t2.eval ρ := by
  unfold Tree.agree at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · rw [← Tree.eval_canon ρ t1, Tree.eq_of_beq h, Tree.eval_canon]
  · rw [← Tree.eval_canonCmp ρ t1, Tree.eq_of_beq h, Tree.eval_canonCmp]
  · rw [← Tree.eval_canonArith ρ t1, Tree.eq_of_beq h, Tree.eval_canonArith]
  · rw [← Tree.eval_canonComm ρ t1, Tree.eq_of_beq h, Tree.eval_canonComm]
  · rw [← Tree.eval_canonArithComm ρ t1, Tree.eq_of_beq h, Tree.eval_canonArithComm]

/-- What the old comparison accepts, `agree` accepts. -/
theorem Tree.agree_of_beq {t1 t2 : Tree} (h : t1.canon.beq t2.canon = true) :
    Tree.agree t1 t2 = true := by
  simp [Tree.agree, h]

end SolidCore.Refinement.Generic
