import SolarTV.EVMIR.Program

/-!
# Explicit and implicit transfers to the next block

The assembler can retain a jump to the next block (for example the instruction
at an unoptimized internal call). The assembly checker elides a *final* jump there.
For an explicit transfer, represent the implicit end of a block by an additional
fallthrough edge to the same successor. The original jump is then emitted and the
fallthrough edge is elided. This is an encoding view, not an edit to an exported row.

An unconditional jump executes none of the suffix. Prove this once, for all states
including full stacks, all oracles, all programs and arbitrary layout hints. The
byte walk, label check, gas accounting and stack checks still see the emitted jump.
-/

namespace SolidCore.Refinement.Universal.Layout
open SolarTV SolarTV.Machine SolarTV.EVM.Program

def explicitEnd (next : Nat) : List Instr → List Instr
  | [] => []
  | .jump t :: rest => if rest.isEmpty && t == next then [.jump t, .jump next] else .jump t :: rest
  | i :: rest => i :: explicitEnd next rest

theorem exec_explicitEnd (o : Oracle) (call : Call) (b next : Nat) (xs : List Instr)
    (stack : EVM.Stack) (s : State) :
    exec o call b (explicitEnd next xs) stack s = exec o call b xs stack s := by
  induction xs generalizing stack s with
  | nil => rfl
  | cons i rest ih =>
    cases i <;> simp only [explicitEnd, exec, ih]
    split <;> rfl

def view (retained : List Nat) (p : Program) : Program :=
  if retained.isEmpty then p else
    ⟨p.blocks.mapIdx fun b xs => if retained.contains b then explicitEnd (b + 1) xs else xs⟩

theorem block_view (o : Oracle) (call : Call) (p : Program) (retained : List Nat) :
    block o call (view retained p) = block o call p := by
  unfold view
  split
  · rfl
  · funext ⟨b, stack, s⟩
    simp only [block, List.getElem?_mapIdx, List.length_mapIdx]
    cases h : p.blocks[b]? <;> simp only [Option.map] <;> try rfl
    split
    · rw [exec_explicitEnd]
    · rfl

theorem run_view (o : Oracle) (call : Call) (p : Program) (retained : List Nat) (n : Nat) :
    run o (view retained p) call n = run o p call n := by
  simp only [run, block_view]


theorem sem_view (o : Oracle) (call : Call) (p : Program) (retained : List Nat) :
    (sem o).run (view retained p) call = (sem o).run p call := by
  have res : layer.result o (view retained p) call = layer.result o p call := by
    apply Option.ext
    intro r
    constructor <;> intro h <;> apply layer.result_of_ends <;>
      obtain ⟨n, hn⟩ := layer.ends_of_result h <;> refine ⟨n, ?_⟩
    · exact (run_view ..).symm.trans hn
    · exact (run_view ..).trans hn
  simp only [sem, Layer.sem, res]

end SolidCore.Refinement.Universal.Layout
