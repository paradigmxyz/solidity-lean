import Verify.Gas.Mem.Copy

/-!
# Runs that copy a storage string by an index: the loop and the decode solar emits with `-Osize`

With `-Osize`, solar copies a long string's words with a loop that counts an index `i` from 0 to
the word count `n`, storing the storage word at key `k + i` at memory offset `m + 32 + 32 i`, and
its decode reads the free memory pointer `m` from memory at 64, so the copy's offsets are
`m`'s. This file gives both, for any program whose blocks are these instruction lists, as
`Copy`'s `copyLoop` and `decodeLen` do for `-Ogas`.

* `exec_dup6`, `exec_shl` and their `reach_*`: the steps `Copy`'s lemmas lack; `run_blockI` and
  `reach_blockI` are `run_block` and `reach_block` with them.
* `indexHead`, `indexBody` and `indexExit`: the loop's header (`i < n` to the body, else to the
  exit), its body (the store, `i + 1`, back to the header) and its exit (drop `i, k, n`, jump to
  the label). `indexLoop_path`: from the header on `i, k, n, t, m`, with `n - i = d` and no offset
  past `2 ^ 256`, the loop runs `2 d + 2` blocks to the label `t` with `m` on the stack, reaching
  at most `m + 32 (n + 1)` bytes, and keeps every word below `m + 32 (i + 1)`.
* `decodeLenAt`: the decode of a string's length from its slot's word `v`, stored at the free
  memory pointer `f` it loads from 64. Its four ends (`decodeLenAt_bad`, `decodeLenAt_big`,
  `decodeLenAt_long`, `decodeLenAt_short`) and its reach (`decodeLenAt_reach`, `f + 64` bytes);
  `wordsAt_toNat` (`words`) and `bigAt_eq_zero` (a copy below `2 ^ 64` bytes, the pointer
  included).

Nothing here names a contract.
-/

namespace Verify.Gas.Mem

open SolarTV SolarTV.Machine EvmRules
open SolarTV.EVM.Program (Instr Program exec block stepOp context)
open SolidCore.Refinement.Solar.AssembleCtxMem (reach reachRun opEnd effectEnd rangeEnd)

/-! ## Two more steps -/

section Steps

variable {o : Oracle} {call : Call} {b : Nat} {rest : List Instr} {s : State}
variable {r : List Word} {x0 x1 x2 x3 x4 x5 x6 x y : Word}

theorem exec_dup6 (h : r.length + 7 < 1024) :
    exec o call b (.op (.stack (.dup 6)) :: rest) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: r) s =
      exec o call b rest (x6 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_dup6 (h : r.length + 7 < 1024) :
    reach o call b (.op (.stack (.dup 6)) :: rest) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: r) s =
      reach o call b rest (x6 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_shl (h : r.length + 2 ≤ 1024) :
    exec o call b (.op (.stack .shl) :: rest) (x :: y :: r) s =
      exec o call b rest (Evm.shl x y :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_shl (h : r.length + 2 ≤ 1024) :
    reach o call b (.op (.stack .shl) :: rest) (x :: y :: r) s =
      reach o call b rest (Evm.shl x y :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

end Steps

/-- `run_block` with `exec_dup6` and `exec_shl`. -/
macro "run_blockI" : tactic =>
  `(tactic| simp (disch := step_ok) only [exec_push, exec_dup0, exec_dup1, exec_dup2, exec_dup3,
    exec_dup6, exec_swap0, exec_swap1, exec_swap2, exec_swap3, exec_pop, exec_not, exec_add,
    exec_sub, exec_and, exec_or, exec_eq, exec_lt, exec_gt, exec_shr, exec_shl, exec_store,
    exec_load, exec_sload, exec_calldataload, exec_callvalue, exec_keccak, exec_jumpi_zero,
    exec_jumpi_ne, exec_jump, exec_pushLabel, exec_jumpDyn, exec_ret, exec_revert])

/-- `reach_block` with `reach_dup6` and `reach_shl`. -/
macro "reach_blockI" : tactic =>
  `(tactic| simp (disch := step_ok) only [reach_push, reach_dup0, reach_dup1, reach_dup2, reach_dup3,
    reach_dup6, reach_swap0, reach_swap1, reach_swap2, reach_swap3, reach_pop, reach_not, reach_add,
    reach_sub, reach_and, reach_or, reach_eq, reach_lt, reach_gt, reach_shr, reach_shl, reach_store,
    reach_load, reach_sload, reach_calldataload, reach_callvalue, reach_keccak, reach_jumpi_zero,
    reach_jumpi_ne, reach_jump, reach_pushLabel, reach_jumpDyn, reach_ret, reach_revert])

/-! ## The index loop -/

/-- **The loop's header**, on `i, k, n`: to `body` while `i < n`, else to `exit`. -/
def indexHead (body exit : Nat) : List Instr :=
  [.op (.stack (.dup 2)),
   .op (.stack (.dup 1)),
   .op (.stack .lt),
   .jumpi body,
   .jump exit]

/-- **The loop's body**, on `i, k, n, t, m`: it stores the storage word at key `k + i` at memory
offset `m + 32 + (i << 5)`, steps `i` by one and jumps to `head`. -/
def indexBody (head : Nat) : List Instr :=
  [.op (.stack (.dup 0)),
   .op (.stack (.dup 2)),
   .op (.stack .add),
   .effect .sload 1,
   .op (.stack (.dup 1)),
   .op (.stack (.push 5)),
   .op (.stack .shl),
   .op (.stack (.dup 6)),
   .op (.stack .add),
   .op (.stack (.push 32)),
   .op (.stack .add),
   .op .store,
   .op (.stack (.push 1)),
   .op (.stack .add),
   .jump head]

/-- **The loop's exit**: it drops `i, k, n` and jumps to the label below them. -/
def indexExit : List Instr :=
  [.op (.stack .pop),
   .op (.stack .pop),
   .op (.stack .pop),
   .jumpDyn]

/-- The offset the body stores at. -/
def indexAddr (m i : Word) : Word := Evm.add 32 (Evm.add m (Evm.shl 5 i))

section Loop

variable {o : Oracle} {call : Call} {b : Nat} {s : State}

theorem indexHead_more {bd ex : Nat} {i k n : Word} {r : List Word} (hc : Evm.lt i n ≠ 0)
    (hl : r.length ≤ 1000) :
    exec o call b (indexHead bd ex) (i :: k :: n :: r) s = .inr (bd, i :: k :: n :: r, s) := by
  unfold indexHead
  run_blockI

theorem indexHead_done {bd ex : Nat} {i k n : Word} {r : List Word} (hc : Evm.lt i n = 0)
    (hl : r.length ≤ 1000) :
    exec o call b (indexHead bd ex) (i :: k :: n :: r) s = .inr (ex, i :: k :: n :: r, s) := by
  unfold indexHead
  run_blockI

theorem indexHead_reach {bd ex : Nat} {i k n : Word} {r : List Word} (hl : r.length ≤ 1000) :
    reach o call b (indexHead bd ex) (i :: k :: n :: r) s = 0 := by
  unfold indexHead
  by_cases hc : Evm.lt i n = 0
  · reach_blockI
  · reach_blockI

theorem indexBody_step {hd : Nat} {i k n t m : Word} {r : List Word} (hl : r.length ≤ 1000) :
    exec o call b (indexBody hd) (i :: k :: n :: t :: m :: r) s =
      .inr (hd, Evm.add 1 i :: k :: n :: t :: m :: r,
        { s with memory := s.memory.store (indexAddr m i).toNat (s.storage (Evm.add k i)) }) := by
  unfold indexBody
  run_blockI
  rfl

theorem indexBody_reach {hd : Nat} {i k n t m : Word} {r : List Word} (hl : r.length ≤ 1000) :
    reach o call b (indexBody hd) (i :: k :: n :: t :: m :: r) s = (indexAddr m i).toNat + 32 := by
  unfold indexBody
  reach_blockI
  simp [indexAddr]

theorem indexExit_exec {i k n t : Word} {r : List Word} (hl : r.length ≤ 1000) :
    exec o call b indexExit (i :: k :: n :: t :: r) s = .inr (t.toNat, r, s) := by
  unfold indexExit
  run_blockI

theorem indexExit_reach {i k n t : Word} {r : List Word} (hl : r.length ≤ 1000) :
    reach o call b indexExit (i :: k :: n :: t :: r) s = 0 := by
  unfold indexExit
  reach_blockI

theorem shl5_toNat {i : Word} (h : i.toNat < 2 ^ 251) : (Evm.shl 5 i).toNat = 32 * i.toNat := by
  have h5 : (5 : Word).ult 256 = true := by decide
  simp only [Evm.shl, h5, Bool.cond_true]
  show (i <<< (5 : Word).toNat).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (5 : Word).toNat = 5 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem indexAddr_toNat {m i : Word} (h : m.toNat + 32 * i.toNat + 32 < 2 ^ 256) :
    (indexAddr m i).toNat = m.toNat + 32 * i.toNat + 32 := by
  have hs := shl5_toNat (i := i) (by omega)
  have h1 : (Evm.add m (Evm.shl 5 i)).toNat = m.toNat + 32 * i.toNat := by
    rw [add_toNat (by rw [hs]; omega), hs]
  have h32 : (32 : Word).toNat = 32 := rfl
  rw [indexAddr, add_toNat (by rw [h1, h32]; omega), h1, h32]
  omega

end Loop

section LoopPath

variable {o : Oracle} {call : Call} {p : Program} {hd bd ex : Nat}

/-- **The index loop runs to its label**: from the header `hd` on `i, k, n` and the label `t` and
the base `m` below them, with `n - i = d`, the loop runs `2 d + 2` blocks to `t` with `m` on the
stack, every access within `m + 32 (n + 1)` bytes, and memory below `m + 32 (i + 1)` keeps its
words. -/
theorem indexLoop_path (hh : p.blocks[hd]? = some (indexHead bd ex))
    (hb : p.blocks[bd]? = some (indexBody hd)) (he : p.blocks[ex]? = some indexExit) :
    ∀ (d : Nat) (i k n t m : Word) (r : List Word) (s : State), r.length ≤ 990 →
      n.toNat = i.toNat + d → m.toNat + 32 * (n.toNat + 1) < 2 ^ 256 →
      ∃ s' : State, (∀ a, a + 32 ≤ m.toNat + 32 * (i.toNat + 1) → s'.memory.load a = s.memory.load a) ∧
        Path o call p (2 * d + 2) (hd, i :: k :: n :: t :: m :: r, s) (t.toNat, m :: r, s')
          (m.toNat + 32 * (n.toNat + 1)) := by
  intro d
  induction d with
  | zero =>
    intro i k n t m r s hl hn hm
    have hc : Evm.lt i n = 0 := by
      rw [lt_toNat]; split
      · rename_i h; exact absurd h (by omega)
      · rfl
    refine ⟨s, fun _ _ => rfl, ?_⟩
    have h1 := path_block (o := o) (call := call) hh
      (indexHead_done (b := hd) (bd := bd) (ex := ex) (s := s) (i := i) (k := k) (n := n)
        (r := t :: m :: r) hc
        (by simp only [List.length_cons]; omega))
      (Nat.le_of_eq (indexHead_reach (bd := bd) (ex := ex) (i := i) (k := k) (n := n)
        (r := t :: m :: r) (by simp only [List.length_cons]; omega)))
    have h2 := path_block (o := o) (call := call) he
      (indexExit_exec (b := ex) (s := s) (i := i) (k := k) (n := n) (t := t) (r := m :: r)
        (by simp only [List.length_cons]; omega))
      (Nat.le_of_eq (indexExit_reach (r := m :: r) (by simp only [List.length_cons]; omega)))
    exact (h1.trans h2).mono (Nat.max_le.2 ⟨Nat.zero_le _, Nat.zero_le _⟩)
  | succ d ih =>
    intro i k n t m r s hl hn hm
    have hc : Evm.lt i n ≠ 0 := by
      rw [lt_toNat]; split
      · decide
      · rename_i h; exact absurd (by omega) h
    have h1t : (1 : Word).toNat = 1 := rfl
    have hi' : (Evm.add 1 i).toNat = i.toNat + 1 := by
      rw [add_toNat (by rw [h1t]; omega), h1t]; omega
    have ha := indexAddr_toNat (m := m) (i := i) (by omega)
    obtain ⟨s', hs', hp⟩ := ih (Evm.add 1 i) k n t m r
      { s with memory := s.memory.store (indexAddr m i).toNat (s.storage (Evm.add k i)) } hl
      (by rw [hi']; omega) hm
    have h1 := path_block (o := o) (call := call) hh
      (indexHead_more (b := hd) (bd := bd) (ex := ex) (s := s) (i := i) (k := k) (n := n)
        (r := t :: m :: r) hc (by simp only [List.length_cons]; omega))
      (Nat.le_of_eq (indexHead_reach (bd := bd) (ex := ex) (i := i) (k := k) (n := n)
        (r := t :: m :: r) (by simp only [List.length_cons]; omega)))
    have h2 := path_block (o := o) (call := call) hb
      (indexBody_step (b := bd) (hd := hd) (s := s) (i := i) (k := k) (n := n) (t := t) (m := m)
        (r := r) (by omega))
      (Nat.le_of_eq (indexBody_reach (r := r) (by omega)))
    refine ⟨s', fun a ha' => ?_, ?_⟩
    · rw [hs' a (by rw [hi']; omega)]
      exact Mem.load_store_of_disjoint s.memory _ a _ (Or.inl (by rw [ha]; omega))
    · have h := (h1.trans (h2.trans hp)).mono (R' := m.toNat + 32 * (n.toNat + 1))
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨by rw [ha]; omega, Nat.le_refl _⟩⟩)
      have e : 1 + (1 + (2 * d + 2)) = 2 * (d + 1) + 2 := by omega
      rwa [e] at h

end LoopPath

/-! ## Decoding a string's length at the free memory pointer -/

/-- `n + 31`, as this decode adds. -/
def upAt (n : Word) : Word := Evm.add n 31

/-- The words of `n` bytes. -/
def wordsAt (n : Word) : Word := Evm.shr 5 (upAt n)

/-- `n` rounded up to a multiple of 32. -/
def padAt (n : Word) : Word := Evm.and (Evm.not 31) (upAt n)

/-- The end of a copy of `n` bytes and its length word at `f`. -/
def endAt (f n : Word) : Word := Evm.add f (Evm.add 32 (padAt n))

/-- Nonzero when the copy at `f` would wrap or end past `2 ^ 64` bytes. -/
def bigAt (f v : Word) : Word :=
  Evm.or (Evm.gt f (endAt f (lenWord v))) (Evm.shr 64 (endAt f (lenWord v)))

/-- **The decode of a string's length at the free memory pointer**, on the stack `label, slot`: it
loads the slot's word `v`, decodes the length `L`, branches to `bad` for an invalid encoding, loads
the pointer `f` from 64, branches to `big` for a copy that wraps or ends past `2 ^ 64` bytes, and
stores `L` at `f`. A long string branches to `long`, with `f`, the words of `L` and `v` on the stack;
a short one stores `v` without its low byte at `f + 32` and returns to the label with `f` on the
stack. -/
def decodeLenAt (bad big long : Nat) : List Instr :=
  [.op (.stack (.dup 1)),
   .effect .sload 1,
   .op (.stack (.push 1)),
   .op (.stack (.dup 1)),
   .op (.stack .and),
   .op (.stack (.push 1)),
   .op (.stack (.dup 1)),
   .op (.stack .eq),
   .op (.stack (.swap 0)),
   .op (.stack (.push 0)),
   .op (.stack .sub),
   .op (.stack (.push 127)),
   .op (.stack .or),
   .op (.stack (.dup 2)),
   .op (.stack (.push 1)),
   .op (.stack .shr),
   .op (.stack .and),
   .op (.stack (.push 32)),
   .op (.stack (.dup 1)),
   .op (.stack .lt),
   .op (.stack (.dup 2)),
   .op (.stack .eq),
   .jumpi bad,
   .op (.stack (.push 31)),
   .op (.stack (.dup 1)),
   .op (.stack .add),
   .op (.stack (.dup 0)),
   .op (.stack (.push 5)),
   .op (.stack .shr),
   .op (.stack (.swap 0)),
   .op (.stack (.push 31)),
   .op (.stack .not),
   .op (.stack .and),
   .op (.stack (.push 32)),
   .op (.stack .add),
   .op (.stack (.push 64)),
   .op .load,
   .op (.stack (.swap 0)),
   .op (.stack (.dup 1)),
   .op (.stack .add),
   .op (.stack (.dup 0)),
   .op (.stack (.push 64)),
   .op (.stack .shr),
   .op (.stack (.swap 0)),
   .op (.stack (.dup 2)),
   .op (.stack .gt),
   .op (.stack .or),
   .jumpi big,
   .op (.stack (.swap 1)),
   .op (.stack (.dup 2)),
   .op .store,
   .op (.stack (.swap 1)),
   .jumpi long,
   .op (.stack (.swap 3)),
   .op (.stack .pop),
   .op (.stack .pop),
   .op (.stack (.push 255)),
   .op (.stack .not),
   .op (.stack .and),
   .op (.stack (.dup 2)),
   .op (.stack (.push 32)),
   .op (.stack .add),
   .op .store,
   .jumpDyn]

section Decode

variable {o : Oracle} {call : Call} {b bad big long : Nat} {s : State} {lbl slot v f : Word}
  {r : List Word}

theorem load64 (hf : s.memory.load 64 = f) : s.memory.load (64 : Word).toNat = f := hf

theorem decodeLenAt_bad (hv : s.storage slot = v) (hc : badLen v ≠ 0) (hl : r.length ≤ 1000) :
    exec o call b (decodeLenAt bad big long) (lbl :: slot :: r) s =
      .inr (bad, lenWord v :: isLong v :: v :: lbl :: slot :: r, s) := by
  simp only [badLen, isLong, lenWord, lenBit] at hc ⊢
  unfold decodeLenAt
  run_blockI
  simp only [hv] at hc ⊢
  run_blockI

theorem decodeLenAt_big (hv : s.storage slot = v) (hf : s.memory.load 64 = f) (hc : badLen v = 0)
    (hc' : bigAt f v ≠ 0) (hl : r.length ≤ 1000) :
    exec o call b (decodeLenAt bad big long) (lbl :: slot :: r) s =
      .inr (big, f :: wordsAt (lenWord v) :: lenWord v :: isLong v :: v :: lbl :: slot :: r,
        { s with memory := s.memory.expand 64 32 }) := by
  simp only [badLen, bigAt, endAt, padAt, upAt, isLong, lenWord, lenBit] at hc hc' ⊢
  unfold decodeLenAt
  run_blockI
  simp only [hv] at hc hc' ⊢
  run_blockI
  simp only [load64 hf]
  run_blockI
  rfl

theorem decodeLenAt_long (hv : s.storage slot = v) (hf : s.memory.load 64 = f) (hc : badLen v = 0)
    (hc' : bigAt f v = 0) (hlong : isLong v ≠ 0) (hl : r.length ≤ 1000) :
    exec o call b (decodeLenAt bad big long) (lbl :: slot :: r) s =
      .inr (long, f :: wordsAt (lenWord v) :: v :: lbl :: slot :: r,
        { s with memory := (s.memory.expand 64 32).store f.toNat (lenWord v) }) := by
  simp only [badLen, bigAt, endAt, padAt, upAt, isLong, lenWord, lenBit] at hc hc' hlong ⊢
  unfold decodeLenAt
  run_blockI
  simp only [hv] at hc hc' hlong ⊢
  run_blockI
  simp only [load64 hf]
  run_blockI
  rfl

theorem decodeLenAt_short (hv : s.storage slot = v) (hf : s.memory.load 64 = f) (hc : badLen v = 0)
    (hc' : bigAt f v = 0) (hshort : isLong v = 0) (hl : r.length ≤ 1000) :
    exec o call b (decodeLenAt bad big long) (lbl :: slot :: r) s =
      .inr (lbl.toNat, f :: r,
        { s with memory := (((s.memory.expand 64 32).store f.toNat (lenWord v)).store
          (Evm.add 32 f).toNat (Evm.and (Evm.not 255) v)) }) := by
  simp only [badLen, bigAt, endAt, padAt, upAt, isLong, lenWord, lenBit] at hc hc' hshort ⊢
  unfold decodeLenAt
  run_blockI
  simp only [hv] at hc hc' hshort ⊢
  run_blockI
  simp only [load64 hf]
  run_blockI
  rfl

/-- The decode reaches at most `f + 64` bytes, past 96: the pointer's word, the length's word at
`f` and a short string's word at `f + 32`. -/
theorem decodeLenAt_reach (hf : s.memory.load 64 = f) (hf' : f.toNat + 64 < 2 ^ 256)
    (hl : r.length ≤ 1000) :
    reach o call b (decodeLenAt bad big long) (lbl :: slot :: r) s ≤ max 96 (f.toNat + 64) := by
  have h32 : (Evm.add 32 f).toNat = f.toNat + 32 := by
    rw [add_toNat (by rw [show (32 : Word).toNat = 32 from rfl]; omega),
      show (32 : Word).toNat = 32 from rfl]; omega
  have h64 : (64 : Word).toNat = 64 := rfl
  unfold decodeLenAt
  reach_blockI
  by_cases hc : badLen (s.storage slot) = 0
  · simp only [badLen, isLong, lenWord, lenBit] at hc
    reach_blockI
    rw [load64 hf, h64]
    by_cases hc' : bigAt f (s.storage slot) = 0
    · simp only [bigAt, endAt, padAt, upAt, lenWord, lenBit] at hc'
      reach_blockI
      by_cases hlong : isLong (s.storage slot) = 0
      · simp only [isLong, lenBit] at hlong
        reach_blockI
        rw [h32]
        omega
      · simp only [isLong, lenBit] at hlong
        reach_blockI
        omega
    · simp only [bigAt, endAt, padAt, upAt, lenWord, lenBit] at hc'
      reach_blockI
      omega
  · simp only [badLen, isLong, lenWord, lenBit] at hc
    reach_blockI
    omega

end Decode

/-! ## The decoded words as numbers -/

section Arith

theorem upAt_eq (n : Word) : upAt n = lenUp n := BitVec.add_comm _ _

theorem wordsAt_toNat {n : Word} (h : n.toNat < 2 ^ 255) : (wordsAt n).toNat = words n.toNat := by
  rw [wordsAt, upAt_eq]
  exact wordsWord_toNat h

theorem padAt_toNat {n : Word} (h : n.toNat < 2 ^ 255) : (padAt n).toNat = 32 * words n.toNat := by
  rw [padAt, upAt_eq]
  exact padWord_toNat h

theorem gt_toNat {a b : Word} : Evm.gt a b = if b.toNat < a.toNat then 1 else 0 := by
  simp only [Evm.gt, BitVec.ult]
  split <;> simp_all

theorem or_eq_zero {a b : Word} (h : Evm.or a b = 0) : a = 0 ∧ b = 0 := by
  have hb : ∀ i, (a ||| b).getLsbD i = false := fun i => by
    rw [show (a ||| b) = Evm.or a b from rfl, h]; simp
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i _
    have := hb i
    simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at this
    simp [this.1]
  · apply BitVec.eq_of_getLsbD_eq
    intro i _
    have := hb i
    simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at this
    simp [this.2]

/-- **The copy at `f` fits below `2 ^ 64` bytes**: the decode's check passes only when `f`, the
length's word and the string's words end below `2 ^ 64`. -/
theorem bigAt_eq_zero {f v : Word} (h : bigAt f v = 0) :
    f.toNat + 32 + 32 * words (bytesLen v.toNat) < 2 ^ 64 := by
  have hl : (lenWord v).toNat < 2 ^ 255 := by rw [lenWord_toNat]; exact bytesLen_lt v.isLt
  have hp := padAt_toNat hl
  rw [lenWord_toNat] at hp
  have hw : words (bytesLen v.toNat) ≤ 2 ^ 250 := by
    have := bytesLen_lt v.isLt; unfold words; omega
  have h1 : (Evm.add 32 (padAt (lenWord v))).toNat = 32 + 32 * words (bytesLen v.toNat) := by
    rw [add_toNat (by rw [hp, show (32 : Word).toNat = 32 from rfl]; omega), hp]; rfl
  obtain ⟨hg, hs⟩ := or_eq_zero h
  rw [gt_toNat] at hg
  have hg' : ¬ (endAt f (lenWord v)).toNat < f.toNat := by
    intro hlt
    split at hg
    · exact absurd hg (by decide)
    · rename_i h; exact h hlt
  have hs' : (endAt f (lenWord v)).toNat < 2 ^ 64 := by
    have := congrArg BitVec.toNat hs
    rw [shr_toNat (by decide), show (64 : Word).toNat = 64 from rfl,
      show (0 : Word).toNat = 0 from rfl, Nat.div_eq_zero_iff] at this
    omega
  have he : (endAt f (lenWord v)).toNat =
      (f.toNat + (32 + 32 * words (bytesLen v.toNat))) % 2 ^ 256 := by
    rw [endAt, Evm.add, BitVec.toNat_add, h1]
  have hf := f.isLt
  by_cases hw' : f.toNat + (32 + 32 * words (bytesLen v.toNat)) < 2 ^ 256
  · rw [Nat.mod_eq_of_lt hw'] at he
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hw'), Nat.mod_eq_of_lt (by omega)] at he
    omega

end Arith

/-- info: 'Verify.Gas.Mem.indexLoop_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms indexLoop_path

end Verify.Gas.Mem
