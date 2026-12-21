import SolarTV.EVMIR.Program

/-!
# Linking immutable reads in scheduled code

The stage document keeps the original instructions. Symbolically execute a
view with fixed word reads replaced by pushes. This is a theorem about the
original interpreter at every fuel, including stack overflow and dead paths.
-/

namespace Certify.Translation.Link
open SolarTV SolarTV.Machine EvmRules

abbrev Values := Nat → Word
def Agrees (o : Oracle) (v : Values) : Prop := ∀ i, immutableValue o i = v i

namespace Stack
open SolarTV.EVM SolarTV.EVM.Program

def instr (v : Values) : Instr → Instr
  | .effect (.immutable id 32 .word) 0 => .op (.stack (.push (v id)))
  | i => i

def fill (v : Values) (p : Program) : Program :=
  ⟨p.blocks.map (List.map (instr v))⟩

variable {v : Values} {o : Oracle}

theorem exec_fill (h : Agrees o v) (call : Call) (b : Nat) (is : List Instr)
    (stack : SolarTV.EVM.Stack) (s : State) :
    exec o call b (is.map (instr v)) stack s = exec o call b is stack s := by
  induction is generalizing stack s with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons]
    conv => lhs; arg 4; arg 1; unfold instr
    split
    · rename_i id
      simp only [exec, stepOp, stepChecked, step, List.length_cons, List.take_zero,
        List.drop_zero, Nat.not_lt_zero, Effect.apply, ImmutableRead.apply, immutableWord,
        h id, show ¬ (32 : Nat) < 32 by decide, ↓reduceIte, ih]
      by_cases hs : stack.length > 1024
      · simp [hs, show stack.length + 1 > 1024 by omega]
      · by_cases full : stack.length + 1 > 1024 <;> simp [hs, full, Except.map]
    · cases i <;> simp only [exec, ih]

theorem block_fill (h : Agrees o v) (call : Call) (p : Program) :
    block o call (fill v p) = block o call p := by
  funext x
  rcases x with ⟨b, stack, s⟩
  simp only [block, fill, List.getElem?_map, List.length_map]
  cases p.blocks[b]? <;> simp only [Option.map_none, Option.map_some, exec_fill h]

theorem run_fill (h : Agrees o v) (call : Call) (p : Program) (n : Nat) :
    run o (fill v p) call n = run o p call n := by
  rw [run, run, block_fill h]

end Stack
end Certify.Translation.Link
