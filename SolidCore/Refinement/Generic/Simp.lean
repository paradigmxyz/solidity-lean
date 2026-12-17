import SolidCore.Refinement.Generic.Tree

/-!
# Canonical forms of trees: split disjunctions and negations, path facts and bounds

The two sides of the generic source stage spell the same call differently where a narrow type
meets a word: SolidCore checks a `uint8` sum with `uint256`'s overflow check and then its
cleanup, solar with one range check; SolidCore cleans a word that solar knows is clean; solar
reads a packed byte with `byte`, the source with a shift and a mask; solar joins its argument
checks with `or`. `canon` brings both trees to one form, which the kernel then compares by `=`:

* `Tree.split` turns a branch on `or a b` into a branch on `a`, then on `b` (`splitCond`);
* `Tree.simp K` simplifies every word bottom up (`WExpr.simp`): constants fold, an argument word
  the facts bound by 0 is 0 (a one-member enum's), `or` with zero
  and shifts by zero drop, `byte i v` becomes `and (shr (8 * (31 - i)) v) 255`, a mask
  `and a (2 ^ k - 1)` drops when `a` is at most the mask, and a comparison that cannot hold
  (`gt a c` with `a ≤ c`, `uint256`'s add and mul overflow checks on operands too small to
  overflow) becomes zero. Upper bounds (`bound`) come from the words' shapes and from the facts
  `K` of the path: each branch taken records its word and side, so a word known to be at most
  `c` (`gt a c` taken as zero) bounds `a`, a branch on a word already decided takes its side,
  and `sub a b` with `lt a b` taken as zero is at most `a`;
* `Tree.splitNeg` then turns a branch on a negation (`iszero a`, `eq a 0`) into a branch on
  `a` with its sides swapped, a branch on `not a` (solar's `a != type(uint256).max`) into a
  branch on `eq a maxWord` with its sides swapped, and splits the disjunctions the simplification left, such as
  `uint256`'s mul overflow check `iszero (or (iszero r) …)` against solar's branch on
  `or (eq r 0) …`; a second `Tree.simp` simplifies along the new paths.

`Tree.eval_canon`: a tree and its canonical form give every call the same result. Every rule is
proved on the words' values (`WExpr.eval_simp`, `bound_sound`), so the check stays sound
whatever the trees are; a rule that does not apply leaves the word as it is.
-/

namespace SolidCore.Refinement.Generic

/-- The largest word. -/
abbrev maxWord : Nat := wordSize - 1

theorem WExpr.eval_le (ρ : Val) (e : WExpr) : e.eval ρ ≤ maxWord := by
  have := e.eval_lt ρ
  simp only [maxWord]
  omega

/-! ## Splitting disjunctions -/

/-- A branch on `c`, with a disjunction `or a b` split into a branch on `a`, then on `b`. -/
def splitCond : WExpr → Tree → Tree → Tree
  | .bin .or a b, t, e => splitCond a t (splitCond b t e)
  | c, t, e => .ite c t e

/-- Every branch of a tree, its disjunctions split. -/
def Tree.split : Tree → Tree
  | .halt ok out ws ls => .halt ok out ws ls
  | .ite c t e => splitCond c t.split e.split

theorem or_eval_eq_zero (ρ : Val) (a b : WExpr) :
    (WExpr.bin .or a b).eval ρ = 0 ↔ a.eval ρ = 0 ∧ b.eval ρ = 0 := by
  have ha := a.eval_lt ρ
  have hb := b.eval_lt ρ
  simp only [WExpr.eval, BinOp.eval]
  rw [Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]
  exact Nat.or_eq_zero_iff

theorem splitCond_eval (ρ : Val) (c : WExpr) : ∀ t e : Tree,
    (splitCond c t e).eval ρ = if c.eval ρ = 0 then e.eval ρ else t.eval ρ := by
  induction c with
  | bin op a b iha ihb =>
    cases op
    case or =>
      intro t e
      simp only [splitCond, iha, ihb, or_eval_eq_zero]
      by_cases ha : a.eval ρ = 0 <;> by_cases hb : b.eval ρ = 0 <;> simp [ha, hb]
    all_goals intro t e; rfl
  | _ => intro t e; rfl

theorem Tree.eval_split (ρ : Val) : ∀ T : Tree, T.split.eval ρ = T.eval ρ
  | .halt _ _ _ _ => rfl
  | .ite c t e => by
    rw [Tree.split, splitCond_eval, Tree.eval_split ρ t, Tree.eval_split ρ e]
    rfl

/-! ## Facts of a path -/

/-- The branches a path took: each word, and whether it was not zero. -/
abbrev Facts := List (WExpr × Bool)

/-- The call's words agree with the facts. -/
def Facts.Hold (ρ : Val) (K : Facts) : Prop := ∀ p ∈ K, (p.1.eval ρ = 0 ↔ p.2 = false)

/-- The side the facts give a word, if they record it. -/
def Facts.lookup : Facts → WExpr → Option Bool
  | [], _ => none
  | (c', b) :: K, c => if c' = c then some b else Facts.lookup K c

theorem Facts.lookup_sound {ρ : Val} {K : Facts} (h : K.Hold ρ) {c : WExpr} {b : Bool}
    (hl : K.lookup c = some b) : (c.eval ρ = 0 ↔ b = false) := by
  induction K with
  | nil => simp [Facts.lookup] at hl
  | cons p K ih =>
    obtain ⟨c', b'⟩ := p
    simp only [Facts.lookup] at hl
    split at hl
    · rename_i he
      subst he
      simp only [Option.some.injEq] at hl
      subst hl
      exact h _ List.mem_cons_self
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hl

theorem Facts.Hold.cons {ρ : Val} {K : Facts} (h : K.Hold ρ) {c : WExpr} {b : Bool}
    (hc : c.eval ρ = 0 ↔ b = false) : Facts.Hold ρ ((c, b) :: K) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hc
  · exact h p hp

/-- The facts with one more: a word and its side, a disjunction taken as zero recorded as both
of its operands taken as zero. -/
def Facts.add : Facts → WExpr → Bool → Facts
  | K, .bin .or a b, false => Facts.add (Facts.add K a false) b false
  | K, c, s => (c, s) :: K

theorem Facts.Hold.add {ρ : Val} {K : Facts} (c : WExpr) (s : Bool) (h : K.Hold ρ)
    (hc : c.eval ρ = 0 ↔ s = false) : (K.add c s).Hold ρ := by
  induction K, c, s using Facts.add.induct with
  | case1 K a b iha ihb =>
    have h0 := (or_eval_eq_zero ρ a b).mp (hc.mpr rfl)
    simp only [Facts.add]
    exact ihb (iha h (by simp [h0.1])) (by simp [h0.2])
  | case2 K c s hne =>
    rw [Facts.add]
    · exact h.cons hc
    · exact hne

/-! ## Upper bounds -/

/-- The bound one fact gives a word: `gt e c` taken as zero bounds `e` by `c`, and `e` taken as zero
bounds it by 0. -/
def factBound1 (p : WExpr × Bool) (e : WExpr) : Nat :=
  match p with
  | (.bin .gt e' (.lit c), false) => if e' = e then c % wordSize else maxWord
  | (e', false) => if e' = e then 0 else maxWord
  | _ => maxWord

/-- The bound the facts give a word. -/
def Facts.bound : Facts → WExpr → Nat
  | [], _ => maxWord
  | p :: K, e => min (factBound1 p e) (Facts.bound K e)

theorem factBound1_sound {ρ : Val} {p : WExpr × Bool} (hp : p.1.eval ρ = 0 ↔ p.2 = false)
    (e : WExpr) : e.eval ρ ≤ factBound1 p e := by
  unfold factBound1
  split
  · rename_i e' c
    split
    · rename_i he
      subst he
      have h0 := hp.mpr rfl
      simp only [WExpr.eval, BinOp.eval] at h0
      by_cases hc : c % wordSize < e'.eval ρ
      · simp [hc] at h0
      · omega
    · exact e.eval_le ρ
  · split
    · rename_i he
      subst he
      exact Nat.le_of_eq (hp.mpr rfl)
    · exact e.eval_le ρ
  · exact e.eval_le ρ

theorem Facts.bound_sound {ρ : Val} {K : Facts} (h : K.Hold ρ) (e : WExpr) :
    e.eval ρ ≤ K.bound e := by
  induction K with
  | nil => exact e.eval_le ρ
  | cons p K ih =>
    exact Nat.le_min.mpr ⟨factBound1_sound (h p List.mem_cons_self) e,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

/-- The least `k` from `k` on with `n < 2 ^ k`, within `f` steps. -/
def bitLenGo (n : Nat) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => if n < 2 ^ k then k else bitLenGo n f (k + 1)

/-- The number of bits of `n`, for a word. -/
def bitLen (n : Nat) : Nat := bitLenGo n 257 0

/-- A bound of `a ||| b` and `a ^^^ b` for `a ≤ x` and `b ≤ y`. -/
def orBound (x y : Nat) : Nat :=
  if max x y < 2 ^ bitLen (max x y) then 2 ^ bitLen (max x y) - 1 else maxWord

/-- The bound of a binary operation from bounds `x` and `y` of its operands. -/
def binBound (K : Facts) (op : BinOp) (a b : WExpr) (x y : Nat) : Nat :=
  match op with
  | .and => min x y
  | .or => orBound x y
  | .xor => orBound x y
  | .add => if x + y < wordSize then x + y else maxWord
  | .mul => if x * y < wordSize then x * y else maxWord
  | .sub => if K.lookup (.bin .lt a b) = some false then x else maxWord
  | .div => x
  | .shr =>
    match a with
    | .lit s => if s % wordSize < 256 then y / 2 ^ (s % wordSize) else 0
    | _ => maxWord
  | .byte => 255
  | .lt => 1
  | .gt => 1
  | .eq => 1
  | .shl => maxWord
  -- u % w ≤ u, and 0 when w is 0
  | .mod => x

/-- An upper bound of a word on the paths the facts hold on. -/
def bound (K : Facts) : WExpr → Nat
  | .lit n => n % wordSize
  | .arg i => K.bound (.arg i)
  | .init k => K.bound (.init k)
  | .un .iszero _ => 1
  | .un .not a => K.bound (.un .not a)
  | .bin op a b => min (K.bound (.bin op a b)) (binBound K op a b (bound K a) (bound K b))
  | .sinit k => K.bound (.sinit k)
  | .sel _ a b => max (bound K a) (bound K b)
  | .hash a b => K.bound (.hash a b)
  | .caller => K.bound .caller

theorem orBound_sound {a b x y : Nat} (ha : a ≤ x) (hb : b ≤ y) {f : Nat → Nat → Nat}
    (hf : ∀ n, a < 2 ^ n → b < 2 ^ n → f a b < 2 ^ n) (v : Nat) (hv : v < wordSize)
    (hvf : v ≤ f a b) : v ≤ orBound x y := by
  unfold orBound
  split
  · rename_i hk
    have h1 : a < 2 ^ bitLen (max x y) := by omega
    have h2 : b < 2 ^ bitLen (max x y) := by omega
    have := hf _ h1 h2
    omega
  · simp only [maxWord]; omega

theorem mod_word_le {v n : Nat} (h : v ≤ n) : v % wordSize ≤ n :=
  Nat.le_trans (Nat.mod_le _ _) h

theorem binBound_sound {ρ : Val} {K : Facts} (h : K.Hold ρ) (op : BinOp) (a b : WExpr) (x y : Nat)
    (hx : a.eval ρ ≤ x) (hy : b.eval ρ ≤ y) :
    (WExpr.bin op a b).eval ρ ≤ binBound K op a b x y := by
  have ha := a.eval_lt ρ
  have hb := b.eval_lt ρ
  have hle := (WExpr.bin op a b).eval_le ρ
  have hlt := (WExpr.bin op a b).eval_lt ρ
  cases op
  case shr =>
    simp only [binBound]
    split
    · rename_i s
      rw [show (WExpr.bin .shr (.lit s) b).eval ρ =
        (if s % wordSize < 256 then b.eval ρ / 2 ^ (s % wordSize) else 0) % wordSize by
          rfl]
      split
      · exact mod_word_le (Nat.div_le_div_right hy)
      · simp
    · exact hle
  case sub =>
    simp only [binBound]
    split
    · rename_i hl
      have h0 := (Facts.lookup_sound h hl).mpr rfl
      simp only [WExpr.eval, BinOp.eval] at h0 hx ⊢
      by_cases hc : a.eval ρ < b.eval ρ
      · simp [hc] at h0
      · rw [Nat.mod_mod, show a.eval ρ + (wordSize - b.eval ρ) = (a.eval ρ - b.eval ρ) + wordSize by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    · exact hle
  all_goals
    simp only [WExpr.eval] at hle hlt ⊢
    generalize a.eval ρ = u at *
    generalize b.eval ρ = w at *
    simp only [binBound, BinOp.eval] at hle hlt ⊢
  case add =>
    split
    · rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]; omega
    · exact hle
  case mul =>
    split
    · rename_i hxy
      have : u * w < wordSize := Nat.lt_of_le_of_lt (Nat.mul_le_mul hx hy) hxy
      rw [Nat.mod_mod, Nat.mod_eq_of_lt this]
      exact Nat.mul_le_mul hx hy
    · exact hle
  case div =>
    split
    · simp
    · exact mod_word_le (Nat.le_trans (Nat.div_le_self _ _) hx)
  case mod =>
    split
    · simp
    · exact mod_word_le (Nat.le_trans (Nat.mod_le _ _) hx)
  case lt => split <;> simp
  case gt => split <;> simp
  case eq => split <;> simp
  case and =>
    exact Nat.le_min.mpr ⟨mod_word_le (Nat.le_trans Nat.and_le_left hx),
      mod_word_le (Nat.le_trans Nat.and_le_right hy)⟩
  case or => exact orBound_sound hx hy (fun n h1 h2 => Nat.or_lt_two_pow h1 h2) _ hlt (Nat.mod_le _ _)
  case xor => exact orBound_sound hx hy (fun n h1 h2 => Nat.xor_lt_two_pow h1 h2) _ hlt (Nat.mod_le _ _)
  case shl => exact hle
  case byte =>
    split
    · have := Nat.mod_lt (w / 256 ^ (31 - u)) (show 0 < 256 by decide)
      exact mod_word_le (by omega)
    · simp

theorem bound_sound {ρ : Val} {K : Facts} (h : K.Hold ρ) : ∀ e : WExpr, e.eval ρ ≤ bound K e
  | .lit n => by simp [bound, WExpr.eval]
  | .arg i => Facts.bound_sound h _
  | .init k => Facts.bound_sound h _
  | .un .iszero a => by
    simp only [bound, WExpr.eval, UnOp.eval]
    split <;> simp
  | .un .not a => Facts.bound_sound h _
  | .bin op a b => Nat.le_min.mpr ⟨Facts.bound_sound h _,
      binBound_sound h op a b _ _ (bound_sound h a) (bound_sound h b)⟩
  | .sinit k => Facts.bound_sound h _
  | .hash a b => Facts.bound_sound h _
  | .caller => Facts.bound_sound h _
  | .sel c a b => by
    simp only [bound, WExpr.eval]
    have := bound_sound h a
    have := bound_sound h b
    split <;> omega

/-! ## Simplifying words -/

/-- `and a (lit m)`, without the mask when `m` is `2 ^ k - 1` and `a ≤ m`. -/
def sAndLit (K : Facts) (a : WExpr) (m : Nat) : WExpr :=
  if m = 2 ^ bitLen m - 1 ∧ bound K a ≤ m then a else .bin .and a (.lit m)

/-- `or a b` without a zero operand. -/
def sOr (a b : WExpr) : WExpr := if a = .lit 0 then b else if b = .lit 0 then a else .bin .or a b

/-- `and a b`, a constant mask through `sAndLit`. -/
def sAnd (K : Facts) (a b : WExpr) : WExpr :=
  match b with
  | .lit m => sAndLit K a (m % wordSize)
  | _ => .bin .and a b

/-- `gt a c`, zero when `a ≤ c`. -/
def sGt (K : Facts) (a b : WExpr) : WExpr :=
  match b with
  | .lit c => if bound K a ≤ c % wordSize then .lit 0 else .bin .gt a b
  | _ => .bin .gt a b

/-- `lt (add x y) x`, `uint256`'s add overflow check, zero when `x + y` cannot overflow. -/
def sLt (K : Facts) (a b : WExpr) : WExpr :=
  match a with
  | .bin .add x y => if x = b ∧ bound K x + bound K y < wordSize then .lit 0 else .bin .lt a b
  | _ => .bin .lt a b

/-- Adding zero is the other operand. -/
def sAdd (a b : WExpr) : WExpr :=
  if b = .lit 0 then a else if a = .lit 0 then b else .bin .add a b

/-- A shift by zero is its value. -/
def sShift (op : BinOp) (a b : WExpr) : WExpr := if a = .lit 0 then b else .bin op a b

/-- `byte i v` as `and (shr (8 * (31 - i)) v) 255`. -/
def sByte (K : Facts) (a b : WExpr) : WExpr :=
  match a with
  | .lit i =>
    if i % wordSize < 32 then
      sAndLit K (if i % wordSize = 31 then b else .bin .shr (.lit (8 * (31 - i % wordSize))) b) 255
    else .bin .byte a b
  | _ => .bin .byte a b

/-- `eq (shr s x) c` as `eq x (c * 2 ^ s)` when the facts know the low `s` bits of `x` are zero
(`shl (256 - s) x` taken as zero, the check of a `bytesN` parameter), and as zero when `c` is
too large for a word shifted right by `s`. -/
def sEqShr (K : Facts) (a b : WExpr) : WExpr :=
  match a, b with
  | .bin .shr (.lit s) x, .lit c =>
    if 0 < s ∧ s < 256 ∧ K.lookup (.bin .and x (.lit (2 ^ s - 1))) = some false then
      if c % wordSize < 2 ^ (256 - s) then .bin .eq x (.lit (c % wordSize * 2 ^ s)) else .lit 0
    else .bin .eq a b
  | _, _ => .bin .eq a b

/-- A binary operation on simplified operands. -/
def sBin (K : Facts) (op : BinOp) (a b : WExpr) : WExpr :=
  match a, b with
  | .lit x, .lit y => .lit (op.eval (x % wordSize) (y % wordSize) % wordSize)
  | _, _ =>
    match op with
    | .or => sOr a b
    | .and => sAnd K a b
    | .gt => sGt K a b
    | .lt => if a = b then .lit 0 else sLt K a b
    | .shl => sShift .shl a b
    | .shr => sShift .shr a b
    | .byte => sByte K a b
    | .add => sAdd a b
    | .eq => if a = b then .lit 1 else sEqShr K a b
    | _ => .bin op a b

/-- A unary operation on a simplified operand: `uint256`'s multiplication overflow check
`iszero (or (iszero r) (eq (div (mul l r) r) l))` is zero when `l * r` cannot overflow. -/
def sUn (K : Facts) (op : UnOp) (a : WExpr) : WExpr :=
  match a with
  | .lit x => .lit (op.eval (x % wordSize) % wordSize)
  | .bin .or (.un .iszero r) (.bin .eq (.bin .div (.bin .mul l r') r'') l') =>
    if op = .iszero ∧ r = r' ∧ r = r'' ∧ l = l' ∧ bound K l * bound K r < wordSize then .lit 0
    else .un op a
  | _ => .un op a

/-- A word simplified on the paths the facts hold on. -/
def WExpr.simp (K : Facts) : WExpr → WExpr
  | .lit n => .lit (n % wordSize)
  | .arg i => if K.bound (.arg i) = 0 then .lit 0 else .arg i
  | .init k => .init k
  | .un op a => sUn K op (a.simp K)
  | .bin op a b => sBin K op (a.simp K) (b.simp K)
  | .sinit k => .sinit (k.simp K)
  | .sel c a b =>
    match (c.simp K).lit? with
    | some n => if n % wordSize = 0 then b.simp K else a.simp K
    | none =>
      match K.lookup (c.simp K) with
      | some true => a.simp K
      | some false => b.simp K
      | none => .sel (c.simp K) (a.simp K) (b.simp K)
  | .hash a b => .hash (a.simp K) (b.simp K)
  | .caller => .caller

theorem eval_sAndLit {ρ : Val} {K : Facts} (h : K.Hold ρ) (a : WExpr) {m : Nat}
    (hm : m < wordSize) : (sAndLit K a m).eval ρ = (WExpr.bin .and a (.lit m)).eval ρ := by
  unfold sAndLit
  split
  · rename_i hc
    obtain ⟨hk, hb⟩ := hc
    have hle := Nat.le_trans (bound_sound h a) hb
    rw [eval_bin, eval_lit, Nat.mod_eq_of_lt hm]
    generalize bitLen m = k at hk
    subst hk
    have hP := Nat.two_pow_pos k
    simp only [BinOp.eval]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show a.eval ρ < 2 ^ k by omega),
      Nat.mod_eq_of_lt (a.eval_lt ρ)]
  · rfl

theorem eval_sOr (ρ : Val) (a b : WExpr) : (sOr a b).eval ρ = (WExpr.bin .or a b).eval ρ := by
  unfold sOr
  split
  · rename_i he; subst he
    rw [eval_bin, eval_lit]
    simp [BinOp.eval, Nat.mod_eq_of_lt (b.eval_lt ρ)]
  · split
    · rename_i _ he; subst he
      rw [eval_bin, eval_lit]
      simp [BinOp.eval, Nat.mod_eq_of_lt (a.eval_lt ρ)]
    · rfl

theorem eval_sAnd {ρ : Val} {K : Facts} (h : K.Hold ρ) (a b : WExpr) :
    (sAnd K a b).eval ρ = (WExpr.bin .and a b).eval ρ := by
  unfold sAnd
  split
  · next m =>
    rw [eval_sAndLit h a (Nat.mod_lt _ (by decide)), eval_bin, eval_bin, eval_lit, eval_lit,
      Nat.mod_mod]
  · rfl

theorem eval_sGt {ρ : Val} {K : Facts} (h : K.Hold ρ) (a b : WExpr) :
    (sGt K a b).eval ρ = (WExpr.bin .gt a b).eval ρ := by
  unfold sGt
  split
  · next c =>
    split
    · rename_i hc
      have := bound_sound h a
      rw [eval_bin, eval_lit, eval_lit]
      simp only [BinOp.eval]
      split
      · omega
      · rfl
    · rfl
  · rfl

theorem eval_sLt {ρ : Val} {K : Facts} (h : K.Hold ρ) (a b : WExpr) :
    (sLt K a b).eval ρ = (WExpr.bin .lt a b).eval ρ := by
  unfold sLt
  split
  · next x y =>
    split
    · rename_i hc
      obtain ⟨rfl, hc⟩ := hc
      have hx := bound_sound h x
      have hy := bound_sound h y
      rw [eval_bin, eval_bin, eval_lit]
      simp only [BinOp.eval, Nat.mod_mod]
      rw [Nat.mod_eq_of_lt (show x.eval ρ + y.eval ρ < wordSize by omega)]
      split
      · omega
      · rfl
    · rfl
  · rfl

theorem eval_sAdd (ρ : Val) (a b : WExpr) : (sAdd a b).eval ρ = (WExpr.bin .add a b).eval ρ := by
  unfold sAdd
  split
  · rename_i he; subst he
    rw [eval_bin, eval_lit]
    simp [BinOp.eval, Nat.mod_eq_of_lt (a.eval_lt ρ)]
  · split
    · rename_i he; subst he
      rw [eval_bin, eval_lit]
      simp [BinOp.eval, Nat.mod_eq_of_lt (b.eval_lt ρ)]
    · rfl

theorem eval_sShift (ρ : Val) (op : BinOp) (hop : op = .shl ∨ op = .shr) (a b : WExpr) :
    (sShift op a b).eval ρ = (WExpr.bin op a b).eval ρ := by
  unfold sShift
  split
  · rename_i he; subst he
    rw [eval_bin, eval_lit]
    rcases hop with rfl | rfl <;> simp [BinOp.eval, Nat.mod_eq_of_lt (b.eval_lt ρ)]
  · rfl

theorem eval_sByte {ρ : Val} {K : Facts} (h : K.Hold ρ) (a b : WExpr) :
    (sByte K a b).eval ρ = (WExpr.bin .byte a b).eval ρ := by
  have hb := b.eval_lt ρ
  unfold sByte
  split
  · next i =>
    split
    · rename_i hi
      rw [eval_sAndLit h _ (by decide)]
      have hpow : (256 : Nat) ^ (31 - i % wordSize) = 2 ^ (8 * (31 - i % wordSize)) := by
        rw [Nat.pow_mul]
      have hlt8 : 8 * (31 - i % wordSize) < 256 := by omega
      have h255 : (255 : Nat) % wordSize = 2 ^ 8 - 1 := by decide
      have hbyte : ∀ v : Nat, v % 2 ^ 8 % wordSize = v % 2 ^ 8 := fun v =>
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
      rw [eval_bin, eval_bin, eval_lit, eval_lit, h255]
      simp only [BinOp.eval, Nat.and_two_pow_sub_one_eq_mod]
      rw [if_pos hi]
      split
      · rename_i h31
        rw [h31, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      · rw [eval_bin, eval_lit,
          Nat.mod_eq_of_lt (show 8 * (31 - i % wordSize) < wordSize from Nat.lt_of_lt_of_le hlt8 (by decide))]
        simp only [BinOp.eval]
        rw [if_pos hlt8, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb), hpow,
          show (256 : Nat) = 2 ^ 8 by decide, hbyte]
    · rfl
  · rfl

theorem eq_div_iff_of_mod {X s c : Nat} (hm : X % 2 ^ s = 0) : X / 2 ^ s = c ↔ X = c * 2 ^ s := by
  have hX : X = X / 2 ^ s * 2 ^ s := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm
  constructor
  · intro h; rw [← h]; exact hX
  · intro h; rw [h, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]

theorem eval_sEqShr {ρ : Val} {K : Facts} (h : K.Hold ρ) (a b : WExpr) :
    (sEqShr K a b).eval ρ = (WExpr.bin .eq a b).eval ρ := by
  unfold sEqShr
  split
  · rename_i s x c
    split
    · rename_i hc
      obtain ⟨hs0, hs, hl⟩ := hc
      have hz := (Facts.lookup_sound h hl).mpr rfl
      have hX := x.eval_lt ρ
      have hsW : s % wordSize = s := Nat.mod_eq_of_lt (by simp only [wordSize]; omega)
      have hm : x.eval ρ % 2 ^ s = 0 := by
        rwa [eval_and_lowMask ρ (by omega)] at hz
      have hq : x.eval ρ / 2 ^ s < wordSize :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hX
      split
      · rename_i hcs
        have hlt : c % wordSize * 2 ^ s < wordSize := by
          have : c % wordSize * 2 ^ s < 2 ^ (256 - s) * 2 ^ s :=
            Nat.mul_lt_mul_of_pos_right hcs (Nat.two_pow_pos s)
          rwa [← Nat.pow_add, show 256 - s + s = 256 by omega] at this
        simp only [WExpr.eval, BinOp.eval, hsW, hs, ↓reduceIte, Nat.mod_eq_of_lt hq,
          Nat.mod_eq_of_lt hlt, eq_div_iff_of_mod hm]
      · rename_i hcs
        have hne : x.eval ρ / 2 ^ s ≠ c % wordSize := by
          intro he
          have : x.eval ρ / 2 ^ s < 2 ^ (256 - s) := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add,
              show 256 - s + s = 256 by omega]
            exact hX
          omega
        simp [WExpr.eval, BinOp.eval, hsW, hs, Nat.mod_eq_of_lt hq, hne]
    · rfl
  · rfl

theorem eval_sBin {ρ : Val} {K : Facts} (h : K.Hold ρ) (op : BinOp) (a b : WExpr) :
    (sBin K op a b).eval ρ = (WExpr.bin op a b).eval ρ := by
  unfold sBin
  split
  · simp [WExpr.eval, Nat.mod_mod]
  · cases op
    case or => exact eval_sOr ρ a b
    case and => exact eval_sAnd h a b
    case gt => exact eval_sGt h a b
    case lt =>
      show (if a = b then WExpr.lit 0 else sLt K a b).eval ρ = _
      by_cases hab : a = b
      · subst hab; simp [WExpr.eval, BinOp.eval]
      · rw [if_neg hab]; exact eval_sLt h a b
    case shl => exact eval_sShift ρ .shl (.inl rfl) a b
    case shr => exact eval_sShift ρ .shr (.inr rfl) a b
    case byte => exact eval_sByte h a b
    case add => exact eval_sAdd ρ a b
    case eq =>
      show (if a = b then WExpr.lit 1 else sEqShr K a b).eval ρ = _
      by_cases hab : a = b
      · subst hab; simp [WExpr.eval, BinOp.eval]
      · rw [if_neg hab]; exact eval_sEqShr h a b
    all_goals rfl

theorem eval_sUn {ρ : Val} {K : Facts} (h : K.Hold ρ) (op : UnOp) (a : WExpr) :
    (sUn K op a).eval ρ = (WExpr.un op a).eval ρ := by
  unfold sUn
  split
  · simp [WExpr.eval, Nat.mod_mod]
  · next r l r' r'' l' =>
    split
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl, hb⟩ := hc
      have hl := bound_sound h l
      have hr := bound_sound h r
      have hlr : l.eval ρ * r.eval ρ < wordSize :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul hl hr) hb
      have hlt := l.eval_lt ρ
      have hor : (WExpr.bin .or (.un .iszero r) (.bin .eq (.bin .div (.bin .mul l r) r) l)).eval ρ
          ≠ 0 := by
        rw [Ne, or_eval_eq_zero]
        intro ⟨h1, h2⟩
        by_cases hw : r.eval ρ = 0
        · simp [WExpr.eval, UnOp.eval, hw] at h1
        · have : (WExpr.bin .eq (.bin .div (.bin .mul l r) r) l).eval ρ = 1 := by
            simp only [WExpr.eval, BinOp.eval, Nat.mod_mod, hw, ↓reduceIte, Nat.mod_eq_of_lt hlr,
              Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hw), Nat.mod_eq_of_lt hlt]
            rfl
          omega
      rw [show (WExpr.un .iszero (.bin .or (.un .iszero r)
          (.bin .eq (.bin .div (.bin .mul l r) r) l))).eval ρ =
          (if (WExpr.bin .or (.un .iszero r) (.bin .eq (.bin .div (.bin .mul l r) r) l)).eval ρ = 0
            then 1 else 0) % wordSize from rfl, if_neg hor]
      rfl
    · rfl
  · rfl

theorem WExpr.eval_simp {ρ : Val} {K : Facts} (h : K.Hold ρ) : ∀ e : WExpr, (e.simp K).eval ρ = e.eval ρ
  | .lit n => by simp [WExpr.simp, WExpr.eval, Nat.mod_mod]
  | .arg i => by
    simp only [WExpr.simp]
    split
    · rename_i h0
      have := Facts.bound_sound h (.arg i)
      rw [h0] at this
      have h1 : (WExpr.arg i).eval ρ = 0 := by omega
      rw [h1]
      rfl
    · rfl
  | .init k => rfl
  | .un op a => by
    rw [WExpr.simp, eval_sUn h]
    simp only [WExpr.eval, WExpr.eval_simp h a]
  | .bin op a b => by
    rw [WExpr.simp, eval_sBin h]
    simp only [WExpr.eval, WExpr.eval_simp h a, WExpr.eval_simp h b]
  | .sinit k => by simp only [WExpr.simp, WExpr.eval, WExpr.eval_simp h k]
  | .hash a b => by simp only [WExpr.simp, WExpr.eval, WExpr.eval_simp h a, WExpr.eval_simp h b]
  | .caller => rfl
  | .sel c a b => by
    have hc := WExpr.eval_simp h c
    simp only [WExpr.simp]
    split
    · rename_i n hn
      rw [WExpr.eq_of_lit? hn] at hc
      simp only [WExpr.eval] at hc
      simp only [WExpr.eval, ← hc]
      split
      · exact WExpr.eval_simp h b
      · exact WExpr.eval_simp h a
    · split
      · rename_i hl
        have := Facts.lookup_sound h hl
        simp only [WExpr.eval, ← hc]
        rw [if_neg (by simpa using this)]
        exact WExpr.eval_simp h a
      · rename_i hl
        have := Facts.lookup_sound h hl
        simp only [WExpr.eval, ← hc]
        rw [if_pos (by simpa using this)]
        exact WExpr.eval_simp h b
      · simp only [WExpr.eval, hc, WExpr.eval_simp h a, WExpr.eval_simp h b]

/-! ## Simplifying trees -/

/-- A byte of output, its word simplified. -/
def OByte.simp (K : Facts) : OByte → OByte
  | .lit b => .lit (b % 256)
  | .byteOf e i =>
    match e.simp K with
    | .lit n => .lit (n % wordSize / 256 ^ (31 - i) % 256)
    | e' => .byteOf e' i

theorem OByte.eval_simp {ρ : Val} {K : Facts} (h : K.Hold ρ) (b : OByte) :
    (b.simp K).eval ρ = b.eval ρ := by
  cases b with
  | lit b => simp [OByte.simp, OByte.eval, Nat.mod_mod]
  | byteOf e i =>
    have he := WExpr.eval_simp h e
    simp only [OByte.simp]
    split
    · rename_i n hn
      rw [hn] at he
      simp only [OByte.eval, ← he, WExpr.eval, Nat.mod_mod]
    · simp only [OByte.eval, he]

/-- A branch word with every part the facts know to be zero replaced by `0` (a path fact
substituted, as on the side of `ite a … …` where `a = 0`). -/
def WExpr.zeroSub (K : Facts) (e : WExpr) : WExpr :=
  if K.lookup e = some false then .lit 0 else
  match e with
  | .un op a => .un op (a.zeroSub K)
  | .bin op a b =>
    if (op = .and ∨ op = .mul) ∧ (a.zeroSub K = .lit 0 ∨ b.zeroSub K = .lit 0) then .lit 0
    else .bin op (a.zeroSub K) (b.zeroSub K)
  | e => e

theorem WExpr.eval_zeroSub {ρ : Val} {K : Facts} (h : K.Hold ρ) (e : WExpr) :
    (e.zeroSub K).eval ρ = e.eval ρ := by
  induction e
  case un op a ih =>
    unfold WExpr.zeroSub
    split
    · rename_i hl
      have := (Facts.lookup_sound h hl).mpr rfl
      rw [this]; simp [WExpr.eval]
    · simp only [WExpr.eval, ih]
  case bin op a b iha ihb =>
    unfold WExpr.zeroSub
    split
    · rename_i hl
      have := (Facts.lookup_sound h hl).mpr rfl
      rw [this]; simp [WExpr.eval]
    · show WExpr.eval ρ (if (op = .and ∨ op = .mul) ∧ (a.zeroSub K = .lit 0 ∨ b.zeroSub K = .lit 0)
          then .lit 0 else .bin op (a.zeroSub K) (b.zeroSub K)) = _
      by_cases hz : (op = .and ∨ op = .mul) ∧ (a.zeroSub K = .lit 0 ∨ b.zeroSub K = .lit 0)
      · rw [if_pos hz]
        obtain ⟨hop, ha | hb⟩ := hz
        · have h0 : a.eval ρ = 0 := by rw [← iha, ha]; rfl
          rcases hop with rfl | rfl <;> simp [WExpr.eval, BinOp.eval, h0]
        · have h0 : b.eval ρ = 0 := by rw [← ihb, hb]; rfl
          rcases hop with rfl | rfl <;> simp [WExpr.eval, BinOp.eval, h0]
      · rw [if_neg hz]
        simp only [WExpr.eval, iha, ihb]
  all_goals
    unfold WExpr.zeroSub
    split
    · rename_i hl
      have := (Facts.lookup_sound h hl).mpr rfl
      rw [this]; simp [WExpr.eval]
    · rfl

/-- A shift tests the high bits. This equivalence is only about zero: the shifted
word itself need not be a Boolean and must never be replaced in a value position. -/
theorem width_zero (ρ : Val) (k : Nat) (x : WExpr) (hk : k < 256) :
    (WExpr.bin .gt x (.lit (2 ^ k - 1))).eval ρ = 0 ↔ (.bin .shr (.lit k) x : WExpr).eval ρ = 0 := by
  have hw : k < wordSize := Nat.lt_trans hk (by decide)
  have hp : 2 ^ k < wordSize := Nat.pow_lt_pow_right (by decide) hk
  have hm : 2 ^ k - 1 < wordSize := Nat.lt_of_le_of_lt (Nat.sub_le ..) hp
  simp only [WExpr.eval, BinOp.eval, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hw, hk, ↓reduceIte]
  have hd : x.eval ρ / 2 ^ k < wordSize := Nat.lt_of_le_of_lt (Nat.div_le_self ..) (x.eval_lt ρ)
  rw [Nat.mod_eq_of_lt hd, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)]
  rw [← Nat.le_sub_one_iff_lt (Nat.two_pow_pos k), ← Nat.not_lt]
  split <;> rename_i h <;> simp [h, show 1 % wordSize = 1 by decide]

/-- Subtraction is modulo the word size. This holds also at the wrap boundary. -/
theorem diff_zero (ρ : Val) (a b : WExpr) :
    (.bin .sub a b : WExpr).eval ρ = 0 ↔ a.eval ρ = b.eval ρ := by
  have ha := a.eval_lt ρ
  have hb := b.eval_lt ρ
  simp only [WExpr.eval, BinOp.eval, Nat.mod_mod]
  by_cases h : a.eval ρ < b.eval ρ
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show a.eval ρ + (wordSize - b.eval ρ) = (a.eval ρ - b.eval ρ) + wordSize by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem xor_iff (ρ : Val) (a b : WExpr) :
    (.bin .xor a b : WExpr).eval ρ = 0 ↔ a.eval ρ = b.eval ρ := by
  simp only [WExpr.eval, BinOp.eval, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (a.eval_lt ρ) (b.eval_lt ρ))]
  exact ⟨xor_zero, fun h => by rw [h, Nat.xor_self]⟩

theorem eq_zero (ρ : Val) (a b : WExpr) :
    (.un .iszero (.bin .eq a b) : WExpr).eval ρ = 0 ↔ a.eval ρ = b.eval ρ := by
  by_cases h : a.eval ρ = b.eval ρ <;>
    simp [WExpr.eval, UnOp.eval, BinOp.eval, h, show 1 % wordSize = 1 by decide]

/-- A true strict comparison rules out its converse, but a false comparison does
not imply the converse: the two words could be equal. -/
def Facts.branch (K : Facts) (c : WExpr) : Option Bool :=
  match K.lookup c with
  | some b => some b
  | none =>
    match c with
    | .bin .lt a b => if K.lookup (.bin .lt b a) = some true then some false else none
    | .bin .gt a b => if K.lookup (.bin .gt b a) = some true then some false else none
    | _ => none

theorem Facts.branch_sound {ρ : Val} {K : Facts} (h : K.Hold ρ) {c : WExpr} {b : Bool}
    (hl : K.branch c = some b) : (c.eval ρ = 0 ↔ b = false) := by
  unfold Facts.branch at hl
  split at hl
  · exact Facts.lookup_sound h (by simpa [← Option.some.inj hl] using ‹K.lookup c = _›)
  · split at hl <;> try contradiction
    all_goals
      split at hl <;> try contradiction
      rename_i hh
      have ht := Facts.lookup_sound h hh
      simp only [Option.some.injEq] at hl
      subst b
      simp only [WExpr.eval, BinOp.eval] at ht ⊢
      split at ht
      · rename_i hlt
        simp [Nat.not_lt_of_ge (Nat.le_of_lt hlt)]
      · simp at ht

/-- Normalize tests only as branch conditions. The shifts test whether the high or
low bits vanish. Subtraction and exclusive-or test inequality. None of them can
be replaced by a Boolean in a value position. -/
def condMask : WExpr → WExpr
  | .bin .shl (.lit k) x =>
    if 0 < k % wordSize ∧ k % wordSize < 256 then .bin .and x (.lit (2 ^ (256 - k % wordSize) - 1))
    else .bin .shl (.lit k) x
  | .bin .shr (.lit k) x =>
    if k < 256 then .bin .gt x (.lit (2 ^ k - 1)) else .bin .shr (.lit k) x
  | .bin .sub a b | .bin .xor a b => .un .iszero (.bin .eq a b)
  | c => c

theorem eval_condMask (ρ : Val) (c : WExpr) : (condMask c).eval ρ = 0 ↔ c.eval ρ = 0 := by
  unfold condMask
  split
  · rename_i k x
    split
    · rename_i hk
      rw [eval_and_lowMask ρ (by omega)]
      simp only [WExpr.eval, BinOp.eval, hk.2, ↓reduceIte, Nat.mod_mod]
      exact (shl_mod_eq_zero _ (Nat.le_of_lt hk.2)).symm
    · exact Iff.rfl
  · rename_i k x
    split
    · exact width_zero ρ k x ‹k < 256›
    · exact Iff.rfl
  · exact (eq_zero ρ _ _).trans (diff_zero ρ _ _).symm
  · exact (eq_zero ρ _ _).trans (xor_iff ρ _ _).symm
  · exact Iff.rfl

/-- A tree simplified on the paths the facts hold on: every word simplified, a branch on a
constant or on a word the facts decide (after substituting the path's zero facts into it) takes its
side, each side of any other branch is simplified with its word's side as one more fact, and a
branch whose two sides come out the same is that side. -/
def Tree.simp (K : Facts) : Tree → Tree
  | .halt ok out ws ls =>
    .halt ok (out.map (OByte.simp K)) (ws.mapW (WExpr.simp K))
      (ls.map (Log.mapL (WExpr.simp K) (OByte.simp K)))
  | .ite c t e =>
    let c' := condMask ((c.zeroSub K).simp K)
    match c'.lit? with
    | some n => if n % wordSize = 0 then e.simp K else t.simp K
    | none =>
      match K.branch c' with
      | some true => t.simp K
      | some false => e.simp K
      | none =>
        let t' := t.simp ((c', true) :: K)
        let e' := e.simp ((c', false) :: K)
        if t'.beq e' then t' else .ite c' t' e'

theorem Tree.eval_simp {ρ : Val} : ∀ {K : Facts}, K.Hold ρ → ∀ T : Tree, (T.simp K).eval ρ = T.eval ρ
  | K, h, .halt ok out ws ls => by
    simp only [Tree.simp, Tree.eval, List.map_map, Writes.store_mapW ρ _ (WExpr.eval_simp h)]
    congr 2
    · funext b
      exact OByte.eval_simp h b
    · congr 1
      funext l
      exact Log.eval_mapL ρ _ _ (WExpr.eval_simp h) (OByte.eval_simp h) l
  | K, h, .ite c t e => by
    have hz : (condMask ((c.zeroSub K).simp K)).eval ρ = 0 ↔ c.eval ρ = 0 := by
      rw [eval_condMask, WExpr.eval_simp h, WExpr.eval_zeroSub h]
    simp only [Tree.simp]
    generalize condMask ((c.zeroSub K).simp K) = c' at hz ⊢
    split
    · rename_i n hn
      rw [WExpr.eq_of_lit? hn] at hz
      simp only [WExpr.eval] at hz
      simp only [Tree.eval]
      by_cases h0 : c.eval ρ = 0
      · rw [if_pos (hz.mpr h0), if_pos h0]; exact Tree.eval_simp h e
      · rw [if_neg (fun h' => h0 (hz.mp h')), if_neg h0]; exact Tree.eval_simp h t
    · split
      · rename_i hl
        have := Facts.branch_sound h hl
        simp only [Tree.eval]
        rw [if_neg (fun h0 => absurd (this.mp (hz.mpr h0)) (by decide))]
        exact Tree.eval_simp h t
      · rename_i hl
        have := Facts.branch_sound h hl
        simp only [Tree.eval]
        rw [if_pos (hz.mp (this.mpr rfl))]
        exact Tree.eval_simp h e
      · split
        · rename_i hb
          have heq := Tree.eq_of_beq hb
          simp only [Tree.eval]
          by_cases h0 : c.eval ρ = 0
          · rw [if_pos h0, heq]
            exact Tree.eval_simp (h.cons (by simp [hz, h0])) e
          · rw [if_neg h0]
            exact Tree.eval_simp (h.cons (by simp [hz, h0])) t
        · simp only [Tree.eval]
          by_cases h0 : c.eval ρ = 0
          · rw [if_pos (hz.mpr h0), if_pos h0]
            exact Tree.eval_simp (h.cons (by simp [hz, h0])) e
          · rw [if_neg (fun h' => h0 (hz.mp h')), if_neg h0]
            exact Tree.eval_simp (h.cons (by simp [hz, h0])) t

/-! ## Negations -/

/-- A branch on `c`, a negation `iszero a`, `eq a 0` or `eq 0 a` turned into a branch on `a`
with its sides swapped, a branch on `not a` (zero exactly when `a` is the largest word) into a
branch on `eq a maxWord` with its sides swapped, a branch on `gt a 0` into a branch on `a`, and a
disjunction split as `splitCond` does. -/
def splitNeg : WExpr → Tree → Tree → Tree
  | .un .iszero a, t, e => splitNeg a e t
  | .bin .eq a (.lit 0), t, e => splitNeg a e t
  | .bin .eq (.lit 0) a, t, e => splitNeg a e t
  | .bin .or a b, t, e => splitNeg a t (splitNeg b t e)
  | .un .not a, t, e => .ite (.bin .eq a (.lit maxWord)) e t
  | .bin .gt a (.lit 0), t, e => splitNeg a t e
  | c, t, e => .ite c t e

/-- Every branch of a tree, its negations and disjunctions split. -/
def Tree.splitNeg : Tree → Tree
  | .halt ok out ws ls => .halt ok out ws ls
  | .ite c t e => Generic.splitNeg c t.splitNeg e.splitNeg

theorem splitNeg_eval (ρ : Val) (c : WExpr) (t e : Tree) :
    (splitNeg c t e).eval ρ = if c.eval ρ = 0 then e.eval ρ else t.eval ρ := by
  fun_induction splitNeg c t e with
  | case1 a t e ih =>
    rw [ih]
    have ha := a.eval_lt ρ
    by_cases h : a.eval ρ = 0 <;> simp [WExpr.eval, UnOp.eval, h]
  | case2 a t e ih =>
    rw [ih]
    by_cases h : a.eval ρ = 0 <;> simp [WExpr.eval, BinOp.eval, h]
  | case3 a t e _ ih =>
    rw [ih]
    have : (0 : Nat) = a.eval ρ ↔ a.eval ρ = 0 := eq_comm
    by_cases h : a.eval ρ = 0 <;> simp [WExpr.eval, BinOp.eval, h, this]
  | case4 a b t e ihb iha =>
    rw [iha, ihb]
    simp only [or_eval_eq_zero]
    by_cases ha : a.eval ρ = 0 <;> by_cases hb : b.eval ρ = 0 <;> simp [ha, hb]
  | case5 a t e =>
    have hlt := a.eval_lt ρ
    have hm : maxWord % wordSize = maxWord := Nat.mod_eq_of_lt (by decide)
    simp only [Tree.eval, WExpr.eval, BinOp.eval, UnOp.eval, hm]
    by_cases h : a.eval ρ = maxWord
    · simp [h]
    · rw [if_neg h, Nat.zero_mod, if_pos rfl]
      refine (ite_cond_eq_false _ _ (eq_false ?_)).symm
      rw [Nat.mod_eq_of_lt (by omega)]
      simp only [maxWord] at h
      omega
  | case6 a t e ih =>
    rw [ih]
    by_cases h : a.eval ρ = 0
    · simp [WExpr.eval, BinOp.eval, h]
    · have hp : 0 < a.eval ρ := Nat.pos_of_ne_zero h
      simp [WExpr.eval, BinOp.eval, h, hp]
  | case7 => rfl

theorem Tree.eval_splitNeg (ρ : Val) : ∀ T : Tree, T.splitNeg.eval ρ = T.eval ρ
  | .halt _ _ _ _ => rfl
  | .ite c t e => by
    rw [Tree.splitNeg, splitNeg_eval, Tree.eval_splitNeg ρ t, Tree.eval_splitNeg ρ e]
    rfl

/-! ## The canonical form -/

/-- The canonical form of a tree: constants folded (`Tree.norm`), disjunctions split, and
words simplified along each path; then negations and the disjunctions the simplification left
split (`Tree.splitNeg`), and the words simplified again along the new paths. -/
def Tree.canon (T : Tree) : Tree := (((T.norm.split).simp []).splitNeg).simp []

theorem Tree.eval_canon (ρ : Val) (T : Tree) : T.canon.eval ρ = T.eval ρ := by
  rw [Tree.canon, Tree.eval_simp (fun _ h => absurd h (List.not_mem_nil)), Tree.eval_splitNeg,
    Tree.eval_simp (fun _ h => absurd h (List.not_mem_nil)), Tree.eval_split, Tree.eval_norm]

/-! ## Commutative operands in one order

The two sides spell a commutative operation's operands in either order: the source erases
`xor(v, shl(8, and(v, 0xff)))` as written, while solar's MIR may hold `xor(shl(…), v)`.
`WExpr.comm` orders the operands of `add`, `mul`, `and`, `or`, `xor` and `eq` by a stable key,
bottom up: the operand whose prefix code (`WExpr.code`, which no two different words share) is
smaller in the lexicographic order comes first. `Tree.comm` does it to every word of a tree, and
`Tree.eval_comm` keeps the tree's result, since each of those operations is commutative on words
(`BinOp.eval_comm`). `Tree.agree` (CanonCmp.lean) compares the canonical forms with their operands
so ordered when the forms as they are differ. -/

/-- The index of a binary operation, for the code of a word. -/
def BinOp.idx : BinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .lt => 4 | .gt => 5 | .eq => 6 | .and => 7
  | .or => 8 | .xor => 9 | .shl => 10 | .shr => 11 | .byte => 12 | .mod => 13

/-- The index of a unary operation, for the code of a word. -/
def UnOp.idx : UnOp → Nat
  | .iszero => 0
  | .not => 1

/-- A prefix code of a word: its constructor's index, its fields, then its operands' codes. -/
def WExpr.code : WExpr → List Nat
  | .lit n => [0, n]
  | .arg i => [1, i]
  | .init s => [2, s]
  | .un op a => 3 :: op.idx :: a.code
  | .bin op a b => 4 :: op.idx :: (a.code ++ b.code)
  | .sinit k => 5 :: k.code
  | .sel c a b => 6 :: (c.code ++ a.code ++ b.code)
  | .hash a b => 7 :: (a.code ++ b.code)
  | .caller => [8]

/-- The lexicographic order of codes. -/
def codeLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x = y then codeLt xs ys else false

/-- The commutative operations of words. -/
def BinOp.comm : BinOp → Bool
  | .add | .mul | .and | .or | .xor | .eq => true
  | _ => false

theorem BinOp.eval_comm {op : BinOp} (h : op.comm = true) (a b : Nat) :
    op.eval a b = op.eval b a := by
  cases op <;> simp only [BinOp.comm, Bool.false_eq_true] at h <;> simp only [BinOp.eval]
  · rw [Nat.add_comm]
  · rw [Nat.mul_comm]
  · by_cases hab : a = b
    · subst hab; rfl
    · simp [hab, Ne.symm hab]
  · exact Nat.and_comm a b
  · exact Nat.or_comm a b
  · exact Nat.xor_comm a b

/-- A word with the operands of every commutative operation in code order, bottom up. -/
def WExpr.comm : WExpr → WExpr
  | .bin op a b =>
    if op.comm && codeLt b.comm.code a.comm.code then .bin op b.comm a.comm
    else .bin op a.comm b.comm
  | .un op a => .un op a.comm
  | .sinit k => .sinit k.comm
  | .sel c a b => .sel c.comm a.comm b.comm
  | .hash a b => .hash a.comm b.comm
  | e => e

theorem WExpr.eval_comm (ρ : Val) : ∀ e : WExpr, e.comm.eval ρ = e.eval ρ
  | .bin op a b => by
    have ha := WExpr.eval_comm ρ a
    have hb := WExpr.eval_comm ρ b
    simp only [WExpr.comm]
    split
    · rename_i h
      have hc : op.comm = true := by simp only [Bool.and_eq_true] at h; exact h.1
      simp only [WExpr.eval, ha, hb, BinOp.eval_comm hc]
    · simp only [WExpr.eval, ha, hb]
  | .un op a => by simp only [WExpr.comm, WExpr.eval, WExpr.eval_comm ρ a]
  | .sinit k => by simp only [WExpr.comm, WExpr.eval, WExpr.eval_comm ρ k]
  | .sel c a b => by
    simp only [WExpr.comm, WExpr.eval, WExpr.eval_comm ρ c, WExpr.eval_comm ρ a,
      WExpr.eval_comm ρ b]
  | .hash a b => by simp only [WExpr.comm, WExpr.eval, WExpr.eval_comm ρ a, WExpr.eval_comm ρ b]
  | .lit _ | .arg _ | .init _ | .caller => rfl

/-- A byte of output, its word's operands ordered. -/
def OByte.comm : OByte → OByte
  | .lit b => .lit b
  | .byteOf e i => .byteOf e.comm i

theorem OByte.eval_comm (ρ : Val) (b : OByte) : b.comm.eval ρ = b.eval ρ := by
  cases b with
  | lit b => rfl
  | byteOf e i => simp only [OByte.comm, OByte.eval, WExpr.eval_comm ρ e]

/-- A tree with the operands of every commutative operation of its words in code order. -/
def Tree.comm : Tree → Tree
  | .halt ok out ws ls =>
    .halt ok (out.map OByte.comm) (ws.mapW WExpr.comm) (ls.map (Log.mapL WExpr.comm OByte.comm))
  | .ite c t e => .ite c.comm t.comm e.comm

theorem Tree.eval_comm (ρ : Val) : ∀ T : Tree, T.comm.eval ρ = T.eval ρ
  | .halt ok out ws ls => by
    simp only [Tree.comm, Tree.eval, List.map_map, Writes.store_mapW ρ _ (WExpr.eval_comm ρ)]
    congr 2
    · funext b
      exact OByte.eval_comm ρ b
    · congr 1
      funext l
      exact Log.eval_mapL ρ _ _ (WExpr.eval_comm ρ) (OByte.eval_comm ρ) l
  | .ite c t e => by
    simp only [Tree.comm, Tree.eval, WExpr.eval_comm ρ c, Tree.eval_comm ρ t, Tree.eval_comm ρ e]

/-- **The canonical form with commutative operands in one order.** -/
def Tree.canonComm (T : Tree) : Tree := T.canon.comm

theorem Tree.eval_canonComm (ρ : Val) (T : Tree) : T.canonComm.eval ρ = T.eval ρ := by
  rw [Tree.canonComm, Tree.eval_comm, Tree.eval_canon]

end SolidCore.Refinement.Generic
