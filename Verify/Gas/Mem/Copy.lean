import SolidCore.Refinement.Solar.AssembleCtxMem
import Verify.Gas.Mem.Bound

/-!
# Runs that copy a storage string: ends and memory reach, block by block

A stage from `AssembleCtxMem.forward_of_checkXM` needs two facts of SolarTV's run of a call: it ends
within `n` blocks, and its memory accesses reach at most `T` bytes (`reachRun`). This file gives
the bookkeeping to prove both block by block, and the copy loop of a storage string.

* `Ends n x r T`: the run from `x` ends in `r` within `n` blocks, reaching at most `T` bytes;
  `Ends.mono` takes more fuel and a larger bound.
* `Path k x y R`: `k` blocks from `x` continue to `y`, reaching at most `R` bytes, so an end
  from `y` is an end from `x` with `k` more blocks (`Path.ends`); `Path.trans` composes them,
  `path_block` and `ends_block` are one block that continues or ends.
* `exec_*` and `reach_*`: one instruction of a block on a stack of known shape; `run_block` and
  `reach_block` rewrite a block's run and reach with them to its end or its next branch.
* `copyLoop`: the loop solar emits to copy a long string's words from storage, from key `p` to
  `e`, to memory from offset `o`, 32 bytes per word. `copyLoop_path`: from `o, p, e, label` on the
  stack, with `e - p = k + 1` and no word past `2 ^ 256`, it runs `k + 1` blocks to the label,
  reaching at most `o + 32 (k + 1)` bytes, and keeps every word below `o`.
* `decodeLen`: the decode of a string's length from its slot's word `v`, stored at 160. Its four
  ends (`decodeLen_bad`, `decodeLen_big`, `decodeLen_long`, `decodeLen_short`) and its reach
  (`decodeLen_reach`, 224 bytes); the decoded words as numbers: `lenWord_toNat` (`bytesLen`),
  `badLen_eq_zero` (a valid encoding), `bigLen_eq_zero` (a copy below `2 ^ 64` bytes),
  `wordsWord_toNat` and `padWord_toNat`.

Nothing here names a contract.
-/

namespace Verify.Gas.Mem

open SolarTV SolarTV.Machine EvmRules
open SolarTV.EVM.Program (Instr Program exec block stepOp context)
open SolidCore.Refinement.Solar.AssembleCtxMem (reach reachRun opEnd effectEnd rangeEnd)

/-- A configuration of a run: the block, the stack and the state. -/
abbrev Cfg := Nat × List Word × State

/-- **An end within `n` blocks**: the run from `x` ends in `r`, and every memory access of its
blocks ends within `T` bytes. -/
def Ends (o : Oracle) (call : Call) (p : Program) (n : Nat) (x : Cfg) (r : Halt × State) (T : Nat) :
    Prop :=
  iterate (block o call p) n x = some r ∧ reachRun o call p n x ≤ T

/-- **`k` blocks from `x` to `y`**, every memory access of them within `R` bytes: an end from `y`
is an end from `x` with `k` more blocks. -/
def Path (o : Oracle) (call : Call) (p : Program) (k : Nat) (x y : Cfg) (R : Nat) : Prop :=
  ∀ n r T, R ≤ T → Ends o call p n y r T → Ends o call p (k + n) x r T

variable {o : Oracle} {call : Call} {p : Program}

theorem Path.ends {k n : Nat} {x y : Cfg} {R T : Nat} {r : Halt × State} (h : Path o call p k x y R)
    (hR : R ≤ T) (he : Ends o call p n y r T) : Ends o call p (k + n) x r T :=
  h n r T hR he

theorem Path.refl (x : Cfg) : Path o call p 0 x x 0 := fun n r T _ h => by
  rw [Nat.zero_add]; exact h

theorem Path.trans {k k' : Nat} {x y z : Cfg} {R R' : Nat} (h : Path o call p k x y R)
    (h' : Path o call p k' y z R') : Path o call p (k + k') x z (max R R') := fun n r T hT he => by
  rw [Nat.add_assoc]
  exact h _ _ _ (Nat.le_trans (Nat.le_max_left _ _) hT) (h' _ _ _ (Nat.le_trans (Nat.le_max_right _ _) hT) he)

theorem Path.mono {k : Nat} {x y : Cfg} {R R' : Nat} (h : Path o call p k x y R) (hR : R ≤ R') :
    Path o call p k x y R' := fun n r T hT => h n r T (Nat.le_trans hR hT)

/-- One block that continues. -/
theorem path_block {b : Nat} {instrs : List Instr} {stack : List Word} {s : State} {y : Cfg} {R : Nat}
    (hb : p.blocks[b]? = some instrs) (he : exec o call b instrs stack s = .inr y)
    (hr : reach o call b instrs stack s ≤ R) : Path o call p 1 (b, stack, s) y R := by
  intro n r T hT ⟨hi, hrr⟩
  rw [Nat.add_comm]
  refine ⟨?_, ?_⟩
  · simp only [iterate, block, hb, he]; exact hi
  · simp only [reachRun, hb, he]; exact Nat.max_le.2 ⟨Nat.le_trans hr hT, hrr⟩

/-- One block that ends. -/
theorem ends_block {b n : Nat} {instrs : List Instr} {stack : List Word} {s : State}
    {r : Halt × State} {T : Nat}
    (hb : p.blocks[b]? = some instrs) (he : exec o call b instrs stack s = .inl r)
    (hr : reach o call b instrs stack s ≤ T) : Ends o call p (n + 1) (b, stack, s) r T := by
  refine ⟨by simp only [iterate, block, hb, he], ?_⟩
  simp only [reachRun, hb, he]
  exact Nat.max_le.2 ⟨hr, Nat.zero_le _⟩

/-- Past its end a run reaches no more memory. -/
theorem reachRun_succ {n : Nat} {x : Cfg} {r : Halt × State}
    (h : iterate (block o call p) n x = some r) : reachRun o call p (n + 1) x = reachRun o call p n x := by
  induction n generalizing x with
  | zero => simp [iterate] at h
  | succ n ih =>
    obtain ⟨b, stack, s⟩ := x
    cases hb : p.blocks[b]? with
    | none => simp only [reachRun, hb]
    | some instrs =>
      cases he : exec o call b instrs stack s with
      | inl _ => simp only [reachRun, hb, he]
      | inr y =>
        simp only [iterate, block, hb, he] at h
        have e := ih h
        simp only [reachRun, hb, he] at e ⊢
        rw [e]

theorem Ends.succ {n : Nat} {x : Cfg} {r : Halt × State} {T : Nat} (h : Ends o call p n x r T) :
    Ends o call p (n + 1) x r T :=
  ⟨iterate_mono _ n x r h.1, by rw [reachRun_succ h.1]; exact h.2⟩

/-- More fuel and a larger bound. -/
theorem Ends.mono {n n' : Nat} {x : Cfg} {r : Halt × State} {T T' : Nat} (h : Ends o call p n x r T)
    (hn : n ≤ n') (hT : T ≤ T') : Ends o call p n' x r T' := by
  induction hn with
  | refl => exact ⟨h.1, Nat.le_trans h.2 hT⟩
  | step _ ih => exact ih.succ

/-! ## One instruction at a time

`exec` and `reach` of a block, one instruction at a time, on stacks of known shape below the
limit. A block's lemma rewrites with them to its end. -/

section Steps

variable {o : Oracle} {call : Call} {b : Nat} {rest : List Instr} {s : State}

theorem exec_stack {op : SolarTV.EVM.Op} {stack next : List Word}
    (h1 : stack.length ≤ 1024) (h2 : SolarTV.EVM.step (context o call s) op stack = some next)
    (h3 : next.length ≤ 1024) :
    exec o call b (.op (.stack op) :: rest) stack s = exec o call b rest next s := by
  have h1' : ¬ stack.length > 1024 := by omega
  have h3' : ¬ next.length > 1024 := by omega
  simp only [exec, stepOp, h1', ↓reduceIte, SolarTV.EVM.stepChecked, h2, h3', Except.map]

theorem reach_stack {op : SolarTV.EVM.Op} {stack next : List Word}
    (h1 : stack.length ≤ 1024) (h2 : SolarTV.EVM.step (context o call s) op stack = some next)
    (h3 : next.length ≤ 1024) :
    reach o call b (.op (.stack op) :: rest) stack s = reach o call b rest next s := by
  have h1' : ¬ stack.length > 1024 := by omega
  have h3' : ¬ next.length > 1024 := by omega
  simp only [reach, opEnd, stepOp, h1', ↓reduceIte, SolarTV.EVM.stepChecked, h2, h3', Except.map,
    Nat.zero_max]

section
variable {stack r : List Word} {v x y z u w : Word}

theorem exec_push (h : stack.length < 1024) :
    exec o call b (.op (.stack (.push v)) :: rest) stack s = exec o call b rest (v :: stack) s :=
  exec_stack (by omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_push (h : stack.length < 1024) :
    reach o call b (.op (.stack (.push v)) :: rest) stack s = reach o call b rest (v :: stack) s :=
  reach_stack (by omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_dup0 (h : r.length + 1 < 1024) :
    exec o call b (.op (.stack (.dup 0)) :: rest) (x :: r) s = exec o call b rest (x :: x :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_dup0 (h : r.length + 1 < 1024) :
    reach o call b (.op (.stack (.dup 0)) :: rest) (x :: r) s = reach o call b rest (x :: x :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_dup1 (h : r.length + 2 < 1024) :
    exec o call b (.op (.stack (.dup 1)) :: rest) (x :: y :: r) s =
      exec o call b rest (y :: x :: y :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_dup1 (h : r.length + 2 < 1024) :
    reach o call b (.op (.stack (.dup 1)) :: rest) (x :: y :: r) s =
      reach o call b rest (y :: x :: y :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_dup2 (h : r.length + 3 < 1024) :
    exec o call b (.op (.stack (.dup 2)) :: rest) (x :: y :: z :: r) s =
      exec o call b rest (z :: x :: y :: z :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_dup2 (h : r.length + 3 < 1024) :
    reach o call b (.op (.stack (.dup 2)) :: rest) (x :: y :: z :: r) s =
      reach o call b rest (z :: x :: y :: z :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_dup3 (h : r.length + 4 < 1024) :
    exec o call b (.op (.stack (.dup 3)) :: rest) (x :: y :: z :: u :: r) s =
      exec o call b rest (u :: x :: y :: z :: u :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_dup3 (h : r.length + 4 < 1024) :
    reach o call b (.op (.stack (.dup 3)) :: rest) (x :: y :: z :: u :: r) s =
      reach o call b rest (u :: x :: y :: z :: u :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_swap0 (h : r.length + 2 ≤ 1024) :
    exec o call b (.op (.stack (.swap 0)) :: rest) (x :: y :: r) s =
      exec o call b rest (y :: x :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_swap0 (h : r.length + 2 ≤ 1024) :
    reach o call b (.op (.stack (.swap 0)) :: rest) (x :: y :: r) s =
      reach o call b rest (y :: x :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_swap1 (h : r.length + 3 ≤ 1024) :
    exec o call b (.op (.stack (.swap 1)) :: rest) (x :: y :: z :: r) s =
      exec o call b rest (z :: y :: x :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_swap1 (h : r.length + 3 ≤ 1024) :
    reach o call b (.op (.stack (.swap 1)) :: rest) (x :: y :: z :: r) s =
      reach o call b rest (z :: y :: x :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_swap2 (h : r.length + 4 ≤ 1024) :
    exec o call b (.op (.stack (.swap 2)) :: rest) (x :: y :: z :: u :: r) s =
      exec o call b rest (u :: y :: z :: x :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_swap2 (h : r.length + 4 ≤ 1024) :
    reach o call b (.op (.stack (.swap 2)) :: rest) (x :: y :: z :: u :: r) s =
      reach o call b rest (u :: y :: z :: x :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_swap3 (h : r.length + 5 ≤ 1024) :
    exec o call b (.op (.stack (.swap 3)) :: rest) (x :: y :: z :: u :: w :: r) s =
      exec o call b rest (w :: y :: z :: u :: x :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_swap3 (h : r.length + 5 ≤ 1024) :
    reach o call b (.op (.stack (.swap 3)) :: rest) (x :: y :: z :: u :: w :: r) s =
      reach o call b rest (w :: y :: z :: u :: x :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_pop (h : r.length + 1 ≤ 1024) :
    exec o call b (.op (.stack .pop) :: rest) (x :: r) s = exec o call b rest r s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by omega)
theorem reach_pop (h : r.length + 1 ≤ 1024) :
    reach o call b (.op (.stack .pop) :: rest) (x :: r) s = reach o call b rest r s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by omega)

theorem exec_not (h : r.length + 1 ≤ 1024) :
    exec o call b (.op (.stack .not) :: rest) (x :: r) s = exec o call b rest (Evm.not x :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_not (h : r.length + 1 ≤ 1024) :
    reach o call b (.op (.stack .not) :: rest) (x :: r) s = reach o call b rest (Evm.not x :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_add (h : r.length + 2 ≤ 1024) :
    exec o call b (.op (.stack .add) :: rest) (x :: y :: r) s =
      exec o call b rest (Evm.add x y :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_add (h : r.length + 2 ≤ 1024) :
    reach o call b (.op (.stack .add) :: rest) (x :: y :: r) s =
      reach o call b rest (Evm.add x y :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_sub (h : r.length + 2 ≤ 1024) :
    exec o call b (.op (.stack .sub) :: rest) (x :: y :: r) s =
      exec o call b rest (Evm.sub x y :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_sub (h : r.length + 2 ≤ 1024) :
    reach o call b (.op (.stack .sub) :: rest) (x :: y :: r) s =
      reach o call b rest (Evm.sub x y :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_and (h : r.length + 2 ≤ 1024) :
    exec o call b (.op (.stack .and) :: rest) (x :: y :: r) s =
      exec o call b rest (Evm.and x y :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_and (h : r.length + 2 ≤ 1024) :
    reach o call b (.op (.stack .and) :: rest) (x :: y :: r) s =
      reach o call b rest (Evm.and x y :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_or (h : r.length + 2 ≤ 1024) :
    exec o call b (.op (.stack .or) :: rest) (x :: y :: r) s =
      exec o call b rest (Evm.or x y :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_or (h : r.length + 2 ≤ 1024) :
    reach o call b (.op (.stack .or) :: rest) (x :: y :: r) s =
      reach o call b rest (Evm.or x y :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_eq (h : r.length + 2 ≤ 1024) :
    exec o call b (.op (.stack .eq) :: rest) (x :: y :: r) s =
      exec o call b rest (Evm.eq x y :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_eq (h : r.length + 2 ≤ 1024) :
    reach o call b (.op (.stack .eq) :: rest) (x :: y :: r) s =
      reach o call b rest (Evm.eq x y :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_lt (h : r.length + 2 ≤ 1024) :
    exec o call b (.op (.stack .lt) :: rest) (x :: y :: r) s =
      exec o call b rest (Evm.lt x y :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_lt (h : r.length + 2 ≤ 1024) :
    reach o call b (.op (.stack .lt) :: rest) (x :: y :: r) s =
      reach o call b rest (Evm.lt x y :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_gt (h : r.length + 2 ≤ 1024) :
    exec o call b (.op (.stack .gt) :: rest) (x :: y :: r) s =
      exec o call b rest (Evm.gt x y :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_gt (h : r.length + 2 ≤ 1024) :
    reach o call b (.op (.stack .gt) :: rest) (x :: y :: r) s =
      reach o call b rest (Evm.gt x y :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_shr (h : r.length + 2 ≤ 1024) :
    exec o call b (.op (.stack .shr) :: rest) (x :: y :: r) s =
      exec o call b rest (Evm.shr x y :: r) s :=
  exec_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)
theorem reach_shr (h : r.length + 2 ≤ 1024) :
    reach o call b (.op (.stack .shr) :: rest) (x :: y :: r) s =
      reach o call b rest (Evm.shr x y :: r) s :=
  reach_stack (by simp only [List.length_cons]; omega) rfl (by simp only [List.length_cons]; omega)

theorem exec_store (h : r.length + 2 ≤ 1024) :
    exec o call b (.op .store :: rest) (x :: y :: r) s =
      exec o call b rest r { s with memory := s.memory.store x.toNat y } := by
  have h' : ¬ (x :: y :: r).length > 1024 := by simp only [List.length_cons]; omega
  simp only [exec, stepOp, h', ↓reduceIte]
theorem reach_store (h : r.length + 2 ≤ 1024) :
    reach o call b (.op .store :: rest) (x :: y :: r) s =
      max (x.toNat + 32) (reach o call b rest r { s with memory := s.memory.store x.toNat y }) := by
  have h' : ¬ (x :: y :: r).length > 1024 := by simp only [List.length_cons]; omega
  simp only [reach, opEnd, stepOp, h', ↓reduceIte]

theorem exec_load (h : r.length + 1 ≤ 1024) :
    exec o call b (.op .load :: rest) (x :: r) s =
      exec o call b rest (s.memory.load x.toNat :: r) { s with memory := s.memory.expand x.toNat 32 } := by
  have h' : ¬ (x :: r).length > 1024 := by simp only [List.length_cons]; omega
  simp only [exec, stepOp, h', ↓reduceIte]
theorem reach_load (h : r.length + 1 ≤ 1024) :
    reach o call b (.op .load :: rest) (x :: r) s =
      max (x.toNat + 32) (reach o call b rest (s.memory.load x.toNat :: r)
        { s with memory := s.memory.expand x.toNat 32 }) := by
  have h' : ¬ (x :: r).length > 1024 := by simp only [List.length_cons]; omega
  simp only [reach, opEnd, stepOp, h', ↓reduceIte]

theorem exec_sload (h : r.length + 1 ≤ 1024) :
    exec o call b (.effect .sload 1 :: rest) (x :: r) s = exec o call b rest (s.storage x :: r) s := by
  simp [exec, Effect.apply]
  omega
theorem reach_sload (h : r.length + 1 ≤ 1024) :
    reach o call b (.effect .sload 1 :: rest) (x :: r) s = reach o call b rest (s.storage x :: r) s := by
  simp [reach, effectEnd, Effect.apply]
  omega

theorem exec_calldataload (h : r.length + 1 ≤ 1024) :
    exec o call b (.effect .calldataload 1 :: rest) (x :: r) s =
      exec o call b rest (calldataWord call x :: r) s := by
  simp [exec, Effect.apply]
  omega
theorem reach_calldataload (h : r.length + 1 ≤ 1024) :
    reach o call b (.effect .calldataload 1 :: rest) (x :: r) s =
      reach o call b rest (calldataWord call x :: r) s := by
  simp [reach, effectEnd, Effect.apply]
  omega

theorem exec_callvalue (h : stack.length < 1024) :
    exec o call b (.effect .callvalue 0 :: rest) stack s =
      exec o call b rest (BitVec.ofNat 256 call.callvalue :: stack) s := by
  simp [exec, Effect.apply]
  omega
theorem reach_callvalue (h : stack.length < 1024) :
    reach o call b (.effect .callvalue 0 :: rest) stack s =
      reach o call b rest (BitVec.ofNat 256 call.callvalue :: stack) s := by
  simp [reach, effectEnd, Effect.apply]
  omega

theorem exec_keccak (h : r.length + 2 ≤ 1024) :
    exec o call b (.effect .keccak256 2 :: rest) (x :: y :: r) s =
      exec o call b rest (o.keccak ((s.memory.expand x.toNat y.toNat).read x.toNat y.toNat) :: r)
        { s with memory := s.memory.expand x.toNat y.toNat } := by
  have h1 : ¬ (r.length + 1 + 1 < 2) := by omega
  have h2 : ¬ (1024 < r.length + 1) := by omega
  simp [exec, Effect.apply, h1, h2]
theorem reach_keccak (h : r.length + 2 ≤ 1024) :
    reach o call b (.effect .keccak256 2 :: rest) (x :: y :: r) s =
      max (rangeEnd x y) (reach o call b rest
        (o.keccak ((s.memory.expand x.toNat y.toNat).read x.toNat y.toNat) :: r)
        { s with memory := s.memory.expand x.toNat y.toNat }) := by
  have h1 : ¬ (r.length + 1 + 1 < 2) := by omega
  have h2 : ¬ (1024 < r.length + 1) := by omega
  simp [reach, effectEnd, Effect.apply, h1, h2]

theorem exec_jumpi_zero {t : Nat} (hc : x = 0) (h : r.length + 2 ≤ 1024) :
    exec o call b (.jumpi t :: rest) (x :: r) s = exec o call b rest r s := by
  have h' : ¬ (1024 < r.length + 1 + 1) := by omega
  simp [exec, h', hc]
theorem reach_jumpi_zero {t : Nat} (hc : x = 0) (h : r.length + 2 ≤ 1024) :
    reach o call b (.jumpi t :: rest) (x :: r) s = reach o call b rest r s := by
  have h' : ¬ (1024 < r.length + 1 + 1) := by omega
  simp [reach, h', hc]

theorem exec_jumpi_ne {t : Nat} (hc : x ≠ 0) (h : r.length + 2 ≤ 1024) :
    exec o call b (.jumpi t :: rest) (x :: r) s = .inr (t, r, s) := by
  have h' : ¬ ((x :: r).length + 1 > 1024) := by simp only [List.length_cons]; omega
  simp only [exec, ↓reduceIte, hc, h']
theorem reach_jumpi_ne {t : Nat} (hc : x ≠ 0) :
    reach o call b (.jumpi t :: rest) (x :: r) s = 0 := by
  simp only [reach]
  split <;> simp_all

theorem exec_jump {t : Nat} (h : stack.length < 1024) :
    exec o call b (.jump t :: rest) stack s = .inr (t, stack, s) := by
  simp [exec]
  omega
theorem reach_jump {t : Nat} : reach o call b (.jump t :: rest) stack s = 0 := rfl

theorem exec_pushLabel {t : Nat} (h : stack.length < 1024) :
    exec o call b (.pushLabel t :: rest) stack s =
      exec o call b rest (BitVec.ofNat 256 t :: stack) s := by
  simp [exec]
  omega
theorem reach_pushLabel {t : Nat} (h : stack.length < 1024) :
    reach o call b (.pushLabel t :: rest) stack s =
      reach o call b rest (BitVec.ofNat 256 t :: stack) s := by
  simp [reach]
  omega

theorem exec_jumpDyn : exec o call b (.jumpDyn :: rest) (x :: r) s = .inr (x.toNat, r, s) := rfl
theorem reach_jumpDyn : reach o call b (.jumpDyn :: rest) stack s = 0 := by
  cases stack <;> rfl

theorem exec_ret : exec o call b (.ret :: rest) stack s = .inl (SolarTV.EVM.Program.output s stack false) := rfl
theorem reach_ret : reach o call b (.ret :: rest) (x :: y :: r) s = rangeEnd x y := rfl
theorem exec_revert :
    exec o call b (.revert :: rest) stack s = .inl (SolarTV.EVM.Program.output s stack true) := rfl
theorem reach_revert : reach o call b (.revert :: rest) (x :: y :: r) s = rangeEnd x y := rfl

end

end Steps

/-- A side condition of a step: a length below the stack limit, or a branch's condition. -/
macro "step_ok" : tactic =>
  `(tactic| first | assumption | ((try simp only [List.length_cons, List.length_nil]); omega) | decide)

/-- The rewrites of a block's run, one instruction at a time. -/
macro "run_block" : tactic =>
  `(tactic| simp (disch := step_ok) only [exec_push, exec_dup0, exec_dup1, exec_dup2, exec_dup3,
    exec_swap0, exec_swap1, exec_swap2, exec_swap3, exec_pop, exec_not, exec_add, exec_sub,
    exec_and, exec_or, exec_eq, exec_lt, exec_gt, exec_shr, exec_store, exec_load, exec_sload,
    exec_calldataload, exec_callvalue, exec_keccak, exec_jumpi_zero, exec_jumpi_ne, exec_jump,
    exec_pushLabel, exec_jumpDyn, exec_ret, exec_revert])

/-- The rewrites of a block's reach, one instruction at a time. -/
macro "reach_block" : tactic =>
  `(tactic| simp (disch := step_ok) only [reach_push, reach_dup0, reach_dup1, reach_dup2, reach_dup3,
    reach_swap0, reach_swap1, reach_swap2, reach_swap3, reach_pop, reach_not, reach_add, reach_sub,
    reach_and, reach_or, reach_eq, reach_lt, reach_gt, reach_shr, reach_store, reach_load,
    reach_sload, reach_calldataload, reach_callvalue, reach_keccak, reach_jumpi_zero,
    reach_jumpi_ne, reach_jump, reach_pushLabel, reach_jumpDyn, reach_ret, reach_revert])

/-! ## The copy loop -/

/-- **The copy loop** of a long string, at block `b`, on the stack `o, p, e` and the label it returns
to: it stores the storage word at key `p` at memory offset `o`, steps `o` by 32 and `p` by one, and
repeats while `p` is not `e`; then it drops the three and jumps to the label. -/
def copyLoop (b : Nat) : List Instr :=
  [.op (.stack (.push 32)),
   .op (.stack (.dup 2)),
   .op (.stack (.push 1)),
   .op (.stack .add),
   .op (.stack (.swap 2)),
   .effect .sload 1,
   .op (.stack (.dup 2)),
   .op .store,
   .op (.stack .add),
   .op (.stack (.dup 1)),
   .op (.stack (.dup 3)),
   .op (.stack .sub),
   .jumpi b,
   .op (.stack .pop),
   .op (.stack .pop),
   .op (.stack .pop),
   .jumpDyn]

section Loop

variable {o : Oracle} {call : Call} {b : Nat} {s : State}

theorem copyLoop_more {w pk e : Word} {r : List Word} (hc : Evm.sub e (Evm.add 1 pk) ≠ 0)
    (hl : r.length ≤ 1000) :
    exec o call b (copyLoop b) (w :: pk :: e :: r) s =
      .inr (b, Evm.add 32 w :: Evm.add 1 pk :: e :: r,
        { s with memory := s.memory.store w.toNat (s.storage pk) }) := by
  unfold copyLoop
  run_block

theorem copyLoop_done {w pk e t : Word} {r : List Word} (hc : Evm.sub e (Evm.add 1 pk) = 0)
    (hl : r.length ≤ 1000) :
    exec o call b (copyLoop b) (w :: pk :: e :: t :: r) s =
      .inr (t.toNat, r, { s with memory := s.memory.store w.toNat (s.storage pk) }) := by
  unfold copyLoop
  run_block

theorem copyLoop_reach {w pk e : Word} {r : List Word} (hl : r.length ≤ 1000) :
    reach o call b (copyLoop b) (w :: pk :: e :: r) s = w.toNat + 32 := by
  unfold copyLoop
  by_cases hc : Evm.sub e (Evm.add 1 pk) = 0
  · reach_block
    simp
  · reach_block
    simp

end Loop

section LoopPath

variable {o : Oracle} {call : Call} {p : Program} {b : Nat}

/-- **The copy loop runs to its label**: from `o, p, e` and the label `t` on the stack with
`e - p = k + 1`, the loop at block `b` runs `k + 1` blocks to `t`, every access within
`o + 32 (k + 1)` bytes, and memory below `o` keeps its words. -/
theorem copyLoop_path (hb : p.blocks[b]? = some (copyLoop b)) :
    ∀ (k : Nat) (w pk e t : Word) (r : List Word) (s : State), r.length ≤ 999 →
      (e - pk).toNat = k + 1 → w.toNat + 32 * (k + 1) < 2 ^ 256 →
      ∃ s' : State, (∀ a, a + 32 ≤ w.toNat → s'.memory.load a = s.memory.load a) ∧
        Path o call p (k + 1) (b, w :: pk :: e :: t :: r, s) (t.toNat, r, s') (w.toNat + 32 * (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro w pk e t r s hl hk hw
    have hc : Evm.sub e (Evm.add 1 pk) = 0 := by
      simp only [Evm.sub, Evm.add]; bv_omega
    refine ⟨{ s with memory := s.memory.store w.toNat (s.storage pk) },
      fun a ha => Mem.load_store_of_disjoint s.memory w.toNat a (s.storage pk) (Or.inl ha), ?_⟩
    exact path_block hb (copyLoop_done hc (by omega))
      ((copyLoop_reach (w := w) (pk := pk) (e := e) (r := t :: r)
        (by simp only [List.length_cons]; omega)).trans_le (by omega))
  | succ k ih =>
    intro w pk e t r s hl hk hw
    have hc : Evm.sub e (Evm.add 1 pk) ≠ 0 := by
      simp only [Evm.sub, Evm.add]; bv_omega
    have hk' : (e - Evm.add 1 pk).toNat = k + 1 := by
      simp only [Evm.add]; bv_omega
    have hw' : (Evm.add 32 w).toNat = w.toNat + 32 := by
      simp only [Evm.add]; bv_omega
    obtain ⟨s', hs', hp⟩ := ih (Evm.add 32 w) (Evm.add 1 pk) e t r
      { s with memory := s.memory.store w.toNat (s.storage pk) } hl hk' (by rw [hw']; omega)
    have h1 := path_block (o := o) (call := call) hb
      (copyLoop_more (s := s) (r := t :: r) hc (by simp only [List.length_cons]; omega))
      (Nat.le_of_eq (copyLoop_reach (w := w) (pk := pk) (e := e) (r := t :: r)
        (by simp only [List.length_cons]; omega)))
    refine ⟨s', fun a ha => ?_, ?_⟩
    · rw [hs' a (by rw [hw']; omega)]
      exact Mem.load_store_of_disjoint s.memory w.toNat a (s.storage pk) (Or.inl ha)
    · have h := (h1.trans hp).mono (R' := w.toNat + 32 * (k + 1 + 1))
        (Nat.max_le.2 ⟨by omega, by rw [hw']; omega⟩)
      rwa [Nat.add_comm 1] at h

end LoopPath

/-! ## Decoding a string's length -/

/-- The low bit of a string's storage word: 1 for a long string. -/
def lenBit (v : Word) : Word := Evm.and v 1

/-- 1 for a long string's storage word, as the decode compares its low bit. -/
def isLong (v : Word) : Word := Evm.eq (lenBit v) 1

/-- **The length** a storage word encodes, as the decode computes it: `v >> 1`, masked to 7 bits
for a string stored in place. -/
def lenWord (v : Word) : Word := Evm.and (Evm.shr 1 v) (Evm.or 127 (Evm.sub 0 (lenBit v)))

/-- `n + 31`. -/
def lenUp (n : Word) : Word := Evm.add 31 n

/-- `n` rounded up to a multiple of 32. -/
def padWord (n : Word) : Word := Evm.and (Evm.not 31) (lenUp n)

/-- The words of `n` bytes. -/
def wordsWord (n : Word) : Word := Evm.shr 5 (lenUp n)

/-- Nonzero when the encoding is invalid: a long string's word with a short length, or the
reverse. -/
def badLen (v : Word) : Word := Evm.eq (isLong v) (Evm.lt (lenWord v) 32)

/-- Nonzero when the copy's memory would end past `2 ^ 64` bytes. -/
def bigLen (v : Word) : Word := Evm.shr 64 (Evm.add 160 (Evm.add 32 (padWord (lenWord v))))

/-- **The decode of a string's length**, on the stack `label, slot`: it loads the slot's word `v`,
decodes the length `L`, branches to `bad` for an invalid encoding and to `big` for a copy past
`2 ^ 64` bytes, and stores `L` at 160. A long string branches to `long`, with 160, the words of
`L` and `v` on the stack; a short one stores `v` without its low byte at 192 and returns to the
label with 160 on the stack. -/
def decodeLen (bad big long : Nat) : List Instr :=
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
   .op (.stack (.dup 0)),
   .op (.stack (.push 31)),
   .op (.stack .add),
   .op (.stack (.dup 0)),
   .op (.stack (.push 31)),
   .op (.stack .not),
   .op (.stack .and),
   .op (.stack (.push 32)),
   .op (.stack .add),
   .op (.stack (.push 160)),
   .op (.stack .add),
   .op (.stack (.push 64)),
   .op (.stack .shr),
   .jumpi big,
   .op (.stack (.swap 0)),
   .op (.stack (.push 160)),
   .op .store,
   .op (.stack (.push 5)),
   .op (.stack .shr),
   .op (.stack (.push 160)),
   .op (.stack (.swap 0)),
   .op (.stack (.swap 1)),
   .jumpi long,
   .op (.stack (.swap 3)),
   .op (.stack .pop),
   .op (.stack .pop),
   .op (.stack (.push 255)),
   .op (.stack .not),
   .op (.stack .and),
   .op (.stack (.push 192)),
   .op .store,
   .jumpDyn]

section Decode

variable {o : Oracle} {call : Call} {b bad big long : Nat} {s : State} {lbl slot v : Word}
  {r : List Word}

theorem decodeLen_bad (hv : s.storage slot = v) (hc : badLen v ≠ 0) (hl : r.length ≤ 1000) :
    exec o call b (decodeLen bad big long) (lbl :: slot :: r) s =
      .inr (bad, lenWord v :: isLong v :: v :: lbl :: slot :: r, s) := by
  simp only [badLen, isLong, lenWord, lenBit] at hc ⊢
  unfold decodeLen
  run_block
  simp only [hv] at hc ⊢
  run_block

theorem decodeLen_big (hv : s.storage slot = v) (hc : badLen v = 0) (hc' : bigLen v ≠ 0)
    (hl : r.length ≤ 1000) :
    exec o call b (decodeLen bad big long) (lbl :: slot :: r) s =
      .inr (big, lenUp (lenWord v) :: lenWord v :: isLong v :: v :: lbl :: slot :: r, s) := by
  simp only [badLen, bigLen, padWord, lenUp, isLong, lenWord, lenBit] at hc hc' ⊢
  unfold decodeLen
  run_block
  simp only [hv] at hc hc' ⊢
  run_block

theorem decodeLen_long (hv : s.storage slot = v) (hc : badLen v = 0) (hc' : bigLen v = 0)
    (hlong : isLong v ≠ 0) (hl : r.length ≤ 1000) :
    exec o call b (decodeLen bad big long) (lbl :: slot :: r) s =
      .inr (long, 160 :: wordsWord (lenWord v) :: v :: lbl :: slot :: r,
        { s with memory := s.memory.store 160 (lenWord v) }) := by
  simp only [badLen, bigLen, padWord, wordsWord, lenUp, isLong, lenWord, lenBit] at hc hc' hlong ⊢
  unfold decodeLen
  run_block
  simp only [hv] at hc hc' hlong ⊢
  run_block
  rfl

theorem decodeLen_short (hv : s.storage slot = v) (hc : badLen v = 0) (hc' : bigLen v = 0)
    (hshort : isLong v = 0) (hl : r.length ≤ 1000) :
    exec o call b (decodeLen bad big long) (lbl :: slot :: r) s =
      .inr (lbl.toNat, 160 :: r,
        { s with memory := (s.memory.store 160 (lenWord v)).store 192 (Evm.and (Evm.not 255) v) }) := by
  simp only [badLen, bigLen, padWord, lenUp, isLong, lenWord, lenBit] at hc hc' hshort ⊢
  unfold decodeLen
  run_block
  simp only [hv] at hc hc' hshort ⊢
  run_block
  rfl

/-- The decode reaches at most 224 bytes: the words at 160 and 192. -/
theorem decodeLen_reach (hl : r.length ≤ 1000) :
    reach o call b (decodeLen bad big long) (lbl :: slot :: r) s ≤ 224 := by
  unfold decodeLen
  reach_block
  by_cases hc : badLen (s.storage slot) = 0
  · by_cases hc' : bigLen (s.storage slot) = 0
    · by_cases hlong : isLong (s.storage slot) = 0
      · simp only [badLen, bigLen, padWord, lenUp, isLong, lenWord, lenBit] at hc hc' hlong
        reach_block
        simp
      · simp only [badLen, bigLen, padWord, lenUp, isLong, lenWord, lenBit] at hc hc' hlong
        reach_block
        simp
    · simp only [badLen, bigLen, padWord, lenUp, isLong, lenWord, lenBit] at hc hc'
      reach_block
      simp
  · simp only [badLen, isLong, lenWord, lenBit] at hc
    reach_block
    simp

end Decode

/-! ## The decoded words as numbers -/

section Arith

theorem bytesLen_lt {n : Nat} (h : n < 2 ^ 256) : bytesLen n < 2 ^ 255 := by
  unfold bytesLen; split <;> omega

theorem add_toNat {a b : Word} (h : a.toNat + b.toNat < 2 ^ 256) :
    (Evm.add a b).toNat = a.toNat + b.toNat := by
  simp only [Evm.add, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem shr_toNat {k x : Word} (hk : k.toNat < 256) : (Evm.shr k x).toNat = x.toNat / 2 ^ k.toNat := by
  have : k.ult 256 = true := by simp [BitVec.ult, hk]
  simp only [Evm.shr, this, Bool.cond_true]
  show (x >>> k.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem lenBit_eq (v : Word) : lenBit v = if v.toNat % 2 = 1 then 1 else 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [lenBit, Evm.and, BitVec.toNat_and]
  have : (1 : Word).toNat = 1 := rfl
  rw [this, Nat.and_one_is_mod]
  split <;> simp <;> omega

theorem isLong_eq (v : Word) : isLong v = if v.toNat % 2 = 1 then 1 else 0 := by
  rw [isLong, lenBit_eq]
  split <;> decide

theorem lenWord_toNat (v : Word) : (lenWord v).toNat = bytesLen v.toNat := by
  have h1 : (1 : Word).toNat = 1 := rfl
  have hs : (Evm.shr 1 v).toNat = v.toNat / 2 := by rw [shr_toNat (by decide), h1]; rfl
  rw [lenWord, lenBit_eq, bytesLen]
  split
  · have : Evm.or 127 (Evm.sub 0 1) = BitVec.allOnes 256 := by decide
    rw [this, Evm.and, BitVec.and_allOnes, hs]
  · have : Evm.or 127 (Evm.sub 0 0) = BitVec.ofNat 256 (2 ^ 7 - 1) := by decide
    rw [this, Evm.and, BitVec.toNat_and, hs, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by decide : 2 ^ 7 - 1 < 2 ^ 256), Nat.and_two_pow_sub_one_eq_mod]

theorem lt_toNat {a b : Word} : Evm.lt a b = if a.toNat < b.toNat then 1 else 0 := by
  simp only [Evm.lt, BitVec.ult]
  split <;> simp_all

theorem eq_zero_iff {a b : Word} : Evm.eq a b = 0 ↔ a ≠ b := by
  simp only [Evm.eq]
  by_cases h : a = b <;> simp [h]

/-- **An encoding the decode accepts**: a long string's word with a long length, or the reverse. -/
theorem badLen_eq_zero (v : Word) :
    badLen v = 0 ↔ (v.toNat % 2 = 1 ↔ 32 ≤ bytesLen v.toNat) := by
  rw [badLen, eq_zero_iff, isLong_eq, lt_toNat, lenWord_toNat]
  have : (32 : Word).toNat = 32 := rfl
  rw [this]
  by_cases h1 : v.toNat % 2 = 1 <;> by_cases h2 : bytesLen v.toNat < 32 <;> simp [h1, h2]
  all_goals omega

theorem lenUp_toNat {n : Word} (h : n.toNat < 2 ^ 255) : (lenUp n).toNat = n.toNat + 31 := by
  rw [lenUp, add_toNat] <;> simp <;> omega

theorem wordsWord_toNat {n : Word} (h : n.toNat < 2 ^ 255) : (wordsWord n).toNat = words n.toNat := by
  rw [wordsWord, shr_toNat (by decide), lenUp_toNat h]
  rfl

theorem not31_and (y : Word) : Evm.and (Evm.not 31) y = (y >>> 5) <<< 5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h31 : BitVec.getLsbD (31 : Word) i = decide (i < 5) := by
    rw [show (31 : Word) = BitVec.ofNat 256 (2 ^ 5 - 1) from rfl, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one]
    simp [hi]
  simp only [Evm.and, Evm.not, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, h31]
  by_cases h5 : i < 5
  · simp [h5]
  · simp only [h5, decide_false, Bool.not_false, Bool.true_and]
    congr 1
    omega

theorem padWord_toNat {n : Word} (h : n.toNat < 2 ^ 255) : (padWord n).toNat = 32 * words n.toNat := by
  rw [padWord, not31_and, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, lenUp_toNat h,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, words]
  simp only [Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The copy fits below `2 ^ 64` bytes.** -/
theorem bigLen_eq_zero (v : Word) :
    bigLen v = 0 ↔ 192 + 32 * words (bytesLen v.toNat) < 2 ^ 64 := by
  have hl : (lenWord v).toNat < 2 ^ 255 := by rw [lenWord_toNat]; exact bytesLen_lt v.isLt
  have hp := padWord_toNat hl
  rw [lenWord_toNat] at hp
  have hw : words (bytesLen v.toNat) ≤ 2 ^ 250 := by
    have := bytesLen_lt v.isLt; unfold words; omega
  have hx : (Evm.add 160 (Evm.add 32 (padWord (lenWord v)))).toNat =
      192 + 32 * words (bytesLen v.toNat) := by
    have h1 : (Evm.add 32 (padWord (lenWord v))).toNat = 32 + 32 * words (bytesLen v.toNat) := by
      have h32 : (32 : Word).toNat = 32 := rfl
      rw [add_toNat (by rw [hp, h32]; omega), hp, h32]
    have h160 : (160 : Word).toNat = 160 := rfl
    rw [add_toNat (by rw [h1, h160]; omega), h1, h160]
    omega
  rw [bigLen, ← BitVec.toNat_inj, shr_toNat (by decide), hx]
  rw [show (0 : Word).toNat = 0 from rfl, show (64 : Word).toNat = 64 from rfl, Nat.div_eq_zero_iff]
  omega

end Arith

/-- info: 'Verify.Gas.Mem.copyLoop_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms copyLoop_path

end Verify.Gas.Mem
