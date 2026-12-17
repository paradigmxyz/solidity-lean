import SolidCore.Refinement.Solar.AssembleTraceCreateFactory
import SolarTV.MIR.Program
import SolarTV.MemorySymbolic
import SolidCore.Refinement.Solar.AssembleCodeCopy

/-!
# Factory.make in MIR: the creation block

Block 4 of `make` in Factory's lowered MIR (solar 6cd28f94e, `-Zemit-lean-stages`, Stage0.lean;
copied verbatim in `bb4`): it loads the salt from the calldata, copies 48 bytes of the frame's own
code from offset 70 to the heap floor 128 and runs CREATE2 of them with value 0 and that salt.

`bb4_world`: the block adds exactly one event to the frame's world, the creation of those 48 bytes with
operands `[0, salt]` and the storage it ran from; the created address is the oracle's result on that
world, its low 160 bits (`bb4_address`). That the 48 bytes are Child's init code under an oracle whose
code is Factory's runtime is the next lemma (memory read after write, and CodeOk).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCreateMir

open SolarTV SolarTV.Machine SolarTV.MIR.Lowered

/-- Block 4's instructions, verbatim from Stage0.lean. -/
def bb4 : List Inst :=
  [.effect (some 17) .calldataload [.const 4],
   .word 3 (.const 48),
   .heapFloor 23 128,
   .effect none .codecopy [.value 23, .const 70, .value 3],
   .effect (some 5) .create2 [.const 0, .value 23, .value 3, .value 17],
   .ne 7 (.value 5) (.const 0)]

/-- The memory block 4 creates from: the 48 code bytes from 70 written at 128. -/
def copied (o : Oracle) (s : State) : Mem :=
  s.memory.write 128 48 (fun i => codeByte o (70 + i))

/-- The world after block 4: one creation event of the copied bytes, with value 0 and the salt. -/
def worldAfter (o : Oracle) (call : Call) (s : State) : List Event :=
  s.world ++ [.create [0, calldataWord call 4] (((copied o s).expand 128 48).read 128 48)
    s.storage s.transient]

/-- **Block 4 adds exactly one creation event.** -/
theorem bb4_world (o : Oracle) (call : Call) (env : Env) (s : State) :
    (execInsts o call bb4 env s).map (fun r => r.2.world) = some (worldAfter o call s) := by
  simp [bb4, execInsts, Effect.apply, Operand.eval, Env.set, worldAfter, copied, created]

/-- The address block 4 binds is the oracle's result on that world, its low 160 bits. -/
theorem bb4_address (o : Oracle) (call : Call) (env : Env) (s : State) :
    (execInsts o call bb4 env s).map (fun r => r.1 5) =
      some (BitVec.ofNat 256 ((o.result (worldAfter o call s)).toNat % 2 ^ 160)) := by
  simp [bb4, execInsts, Effect.apply, Operand.eval, Env.set, worldAfter, copied, created]

/-! ## The copied bytes are Child's init code -/

open SolidCore.Refinement.Solar.AssembleTraceCreateFactory in
/-- Factory's runtime as the frame's code. -/
def factoryCode : ByteArray := ⟨(factoryRuntime.map UInt8.ofNat).toArray⟩

open SolidCore.Refinement.Solar.AssembleTraceCreateFactory in
/-- Child's init code as memory bytes. -/
def childBytes : List Memory.Byte := childInit.map (BitVec.ofNat 8)

open SolidCore.Refinement.Solar.AssembleCodeCopy EthLib.Base in
/-- **Block 4 creates from Child's init code** when the oracle's code is Factory's runtime. -/
theorem copied_init {o : Oracle} (hc : CodeOk o factoryCode) (s : State) :
    ((copied o s).expand 128 48).read 128 48 = childBytes := by
  rw [Mem.read_expand, copied, Mem.read_write_same]
  have h : ∀ i ∈ List.range 48, codeByte o (70 + i) = (byteAt factoryCode (70 + i)).toBitVec := by
    intro i hi
    simp only [List.mem_range] at hi
    exact codeByte_eq hc (by omega)
  rw [List.map_congr_left h]
  decide

/-- **The creation event of block 4**, under an oracle whose code is Factory's runtime: one creation
of Child's init code with operands [0, salt]. -/
theorem bb4_world_child {o : Oracle} (hc : AssembleCodeCopy.CodeOk o factoryCode) (call : Call)
    (env : Env) (s : State) :
    (execInsts o call bb4 env s).map (fun r => r.2.world) =
      some (s.world ++ [.create [0, calldataWord call 4] childBytes s.storage s.transient]) := by
  rw [bb4_world, worldAfter, copied_init hc]

/-! ## The module run of make -/

/-- Factory's lowered MIR module, verbatim from solar 6cd28f94e's `-Zemit-lean-stages` (Stage0.lean,
pass lower-evm-shaped). -/
def stage0 : Module :=
  { entry := 1,
    functions := [
    -- `make
    { params := [],
      blocks := [
      -- bb0
      ⟨[],
        [.effect (some 13) .calldatasize [],
         .pure 15 .lt [.value 13, .const 36]],
        .branch (.value 15) 3 4⟩,
      -- bb1
      ⟨[],
        [.effect (some 10) .returndatasize [],
         .effect none .returndatacopy [.const 0, .const 0, .value 10],
         .effect (some 11) .returndatasize []],
        .revert (.const 0) (.value 11)⟩,
      -- bb2
      ⟨[],
        [.effect none .mstore [.const 0, .value 5]],
        .ret (.const 0) (.const 32)⟩,
      -- bb3
      ⟨[],
        [],
        .revert (.const 0) (.const 0)⟩,
      -- bb4
      ⟨[],
        [.effect (some 17) .calldataload [.const 4],
         .word 3 (.const 48),
         .heapFloor 23 128,
         .effect none .codecopy [.value 23, .const 70, .value 3],
         .effect (some 5) .create2 [.const 0, .value 23, .value 3, .value 17],
         .ne 7 (.value 5) (.const 0)],
        .branch (.value 7) 2 1⟩],
      entryHeap := some 128 },
    -- `entry
    { params := [],
      blocks := [
      -- bb0
      ⟨[],
        [.effect (some 0) .callvalue [],
         .ne 2 (.value 0) (.const 0)],
        .branch (.value 2) 3 1⟩,
      -- bb1
      ⟨[],
        [.effect (some 4) .calldataload [.const 0],
         .pure 6 .shr [.const 224, .value 4]],
        .switch (.value 6) 3 [(.const 0xafdcd852, 2)]⟩,
      -- bb2
      ⟨[],
        [],
        .tailCall 0 []⟩,
      -- bb3
      ⟨[],
        [],
        .revert (.const 0) (.const 0)⟩] }] }

/-- The state make's block 4 runs from: the call's initial state with make's entry heap 128 stored in
the free memory pointer. -/
def s4 (call : Call) : State :=
  { State.initial call with memory := (State.initial call).memory.store 64 128 }

/-- The entry's zero-value check falls through to the dispatcher. -/
theorem ne_zero_zero : EvmRules.Evm.ne (0#256) (0#256) = 0#256 := by decide

/-- Step 1: the entry's block 0 sees zero value and goes to block 1. -/
theorem step_entry0 (o : Oracle) (call : Call) (hv : call.callvalue = 0) (p : Nat) (env : Env)
    (s : State) :
    ∃ env', moduleBlock o call stage0 ([], .enter 1 p 0, env, s) =
      some (.inr ([], .enter 1 0 1, env', s)) := by
  have h0 : BitVec.ofNat 256 call.callvalue = 0#256 := by simp [hv]
  simp only [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, Effect.apply,
    Operand.eval, List.map, List.getElem?_cons_succ, List.getElem?_cons_zero, h0]
  exact ⟨(env.set 0 0#256).set 2 0#256, by simp [Env.set, ne_zero_zero]⟩

/-- Step 2: the dispatcher reads make's selector and goes to block 2. -/
theorem step_entry1 (o : Oracle) (call : Call)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0xafdcd852) (p : Nat) (env : Env)
    (s : State) :
    moduleBlock o call stage0 ([], .enter 1 p 1, env, s) =
      some (.inr ([], .enter 1 1 2, (env.set 4 (calldataWord call 0)).set 6 0xafdcd852, s)) := by
  simp only [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, Effect.apply,
    Operand.eval, List.map, List.getElem?_cons_succ, List.getElem?_cons_zero, Env.set, ↓reduceIte,
    hsel, switchTarget]

/-- Step 3: block 2 tail-calls make, which starts with its entry heap 128 at 0x40. -/
theorem step_entry2 (o : Oracle) (call : Call) (p : Nat) (env : Env) (s : State) :
    moduleBlock o call stage0 ([], .enter 1 p 2, env, s) =
      some (.inr ([], .enter 0 0 0, fun _ => 0, { s with memory := s.memory.store 64 128 })) := by
  simp only [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, List.map,
    List.getElem?_cons_succ, List.getElem?_cons_zero, bindParams, Function.start]

/-- Step 4: make's block 0 sees at least 36 bytes of calldata and goes to block 4. -/
theorem step_make0 (o : Oracle) (call : Call)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) (p : Nat) (env : Env)
    (s : State) :
    moduleBlock o call stage0 ([], .enter 0 p 0, env, s) =
      some (.inr ([], .enter 0 0 4,
        (env.set 13 (BitVec.ofNat 256 call.calldata.size)).set 15 0, s)) := by
  simp only [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, Effect.apply,
    Operand.eval, List.map, List.getElem?_cons_zero, Env.set, ↓reduceIte,
    hsize]

/-- Step 5: make's block 4 runs `bb4` and branches on the created address: block 2 when it is nonzero,
block 1 when it is zero. -/
theorem step_make4 (o : Oracle) (call : Call) (p : Nat) (env : Env) (s : State) :
    ∃ env' s', execInsts o call bb4 env s = some (env', s') ∧
      moduleBlock o call stage0 ([], .enter 0 p 4, env, s) =
        some (.inr ([], .enter 0 4 (if env' 7 = 0 then 1 else 2), env', s')) := by
  obtain ⟨⟨env', s'⟩, h⟩ : ∃ r, execInsts o call bb4 env s = some r := by
    have hw := bb4_world o call env s
    cases hx : execInsts o call bb4 env s with
    | none => simp [hx] at hw
    | some r => exact ⟨r, rfl⟩
  refine ⟨env', s', h, ?_⟩
  simp only [bb4] at h
  simp only [moduleBlock, stage0, segment, splitCall, bindPhis, List.getElem?_cons_succ,
    List.getElem?_cons_zero, h, Operand.eval]
  rfl

/-- Step 6, the address is nonzero: make's block 2 stores it at 0 and returns 32 bytes; the world is
unchanged. -/
theorem step_make2 (o : Oracle) (call : Call) (p : Nat) (env : Env) (s : State) :
    ∃ r, moduleBlock o call stage0 ([], .enter 0 p 2, env, s) = some (.inl r) ∧ r.2.world = s.world := by
  simp [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, Effect.apply,
    Operand.eval, halt]

/-- Step 6, the address is zero: make's block 1 copies the return data and reverts with it; the world
is unchanged. -/
theorem step_make1 (o : Oracle) (call : Call) (p : Nat) (env : Env) (s : State) :
    ∃ r, moduleBlock o call stage0 ([], .enter 0 p 1, env, s) = some (.inl r) ∧ r.2.world = s.world := by
  simp [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, Effect.apply,
    Operand.eval, Env.set, halt]

/-- **A call of make runs to its end with exactly one event: the creation of block 4.** With zero
value, make's selector and at least 36 bytes of calldata, the module's run ends within 7 steps, and
its world is `worldAfter o call (s4 call)`. -/
theorem make_world (o : Oracle) (call : Call) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0xafdcd852)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o stage0 call 7).map (fun r => r.2.world) = some (worldAfter o call (s4 call)) := by
  have hstart : stage0.startState (State.initial call) = State.initial call := by
    simp [Module.startState, stage0, Function.start]
  have hentry : stage0.entry = 1 := rfl
  obtain ⟨e1, h1⟩ := step_entry0 o call hv 0 (fun _ => 0) (State.initial call)
  obtain ⟨e5, s5, hx, h5⟩ := step_make4 o call 0
    (Env.set (Env.set (fun _ => 0) 13 (BitVec.ofNat 256 call.calldata.size)) 15 0) (s4 call)
  have hw : s5.world = worldAfter o call (s4 call) := by
    have := bb4_world o call
      (Env.set (Env.set (fun _ => 0) 13 (BitVec.ofNat 256 call.calldata.size)) 15 0) (s4 call)
    rw [hx] at this
    simpa using this
  simp only [s4] at h5
  obtain ⟨r1, hr1, hw1⟩ := step_make1 o call 4 e5 s5
  obtain ⟨r2, hr2, hw2⟩ := step_make2 o call 4 e5 s5
  by_cases hz : e5 7 = 0
  · simp only [hz, ↓reduceIte] at h5
    simp only [Module.run, hstart, hentry, iterate, h1, step_entry1 o call hsel, step_entry2,
      step_make0 o call hsize, h5, hr1, Option.map_some, hw1, hw]
  · simp only [hz, ↓reduceIte] at h5
    simp only [Module.run, hstart, hentry, iterate, h1, step_entry1 o call hsel, step_entry2,
      step_make0 o call hsize, h5, hr2, Option.map_some, hw2, hw]

/-- **The run's one event is the CREATE2 of Child**, under an oracle whose code is Factory's runtime:
with zero value, make's selector and at least 36 bytes of calldata, the run of make ends with the world
holding exactly one creation, of Child's init code with operands [0, salt] and the call's storage. -/
theorem make_creates_child {o : Oracle} (hc : AssembleCodeCopy.CodeOk o factoryCode) (call : Call)
    (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0xafdcd852)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o stage0 call 7).map (fun r => r.2.world) =
      some [.create [0, calldataWord call 4] childBytes (s4 call).storage (s4 call).transient] := by
  rw [make_world o call hv hsel hsize, worldAfter, copied_init hc]
  rfl

/-! ## What the run of make returns -/

theorem ne_zero_iff (a : BitVec 256) : EvmRules.Evm.ne a 0#256 = 0#256 ↔ a = 0#256 := by
  unfold EvmRules.Evm.ne
  by_cases h : a = 0#256 <;> simp [h]

/-- The flag block 4 branches on is whether the created address is nonzero. -/
theorem bb4_flag (o : Oracle) (call : Call) (env : Env) (s : State) :
    (execInsts o call bb4 env s).map (fun r => r.1 7) =
      some (EvmRules.Evm.ne (BitVec.ofNat 256 ((o.result (worldAfter o call s)).toNat % 2 ^ 160)) 0#256) := by
  simp [bb4, execInsts, Effect.apply, Operand.eval, Env.set, worldAfter, copied, created]

/-- Block 2 returns the 32 bytes of the word value 5 holds. -/
theorem step_make2_halt (o : Oracle) (call : Call) (p : Nat) (env : Env) (s : State) :
    ∃ st, moduleBlock o call stage0 ([], .enter 0 p 2, env, s) =
      some (.inl (.ret (Mem.wordBytes (env 5)), st)) ∧ st.world = s.world := by
  simp [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, Effect.apply, Operand.eval,
    halt, Mem.read_store_same]

/-- Block 1 reverts with the oracle's return data of the world it runs in. -/
theorem step_make1_halt (o : Oracle) (call : Call) (p : Nat) (env : Env) (s : State) :
    ∃ st, moduleBlock o call stage0 ([], .enter 0 p 1, env, s) =
      some (.inl (.revert ((List.range (returndataSize o s.world).toNat).map
        (fun i => returndataByte o s.world i)), st)) ∧ st.world = s.world := by
  simp [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, Effect.apply, Operand.eval,
    Env.set, halt, Mem.read_write_same]

/-- The address make's creation binds: the low 160 bits of the oracle's result on its world. -/
def addrOf (o : Oracle) (call : Call) : BitVec 256 :=
  BitVec.ofNat 256 ((o.result (worldAfter o call (s4 call))).toNat % 2 ^ 160)

/-- **What the run of make returns.** With zero value, make's selector and at least 36 bytes of
calldata: the 32-byte word of the created address when it is nonzero, else a revert with the oracle's
return data of the world after the creation. -/
theorem make_halt (o : Oracle) (call : Call) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0xafdcd852)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o stage0 call 7).map (fun r => r.1) =
      some (if addrOf o call = 0#256 then
          .revert ((List.range (returndataSize o (worldAfter o call (s4 call))).toNat).map
            (fun i => returndataByte o (worldAfter o call (s4 call)) i))
        else .ret (Mem.wordBytes (addrOf o call))) := by
  have hstart : stage0.startState (State.initial call) = State.initial call := by
    simp [Module.startState, stage0, Function.start]
  have hentry : stage0.entry = 1 := rfl
  obtain ⟨e1, h1⟩ := step_entry0 o call hv 0 (fun _ => 0) (State.initial call)
  obtain ⟨e5, s5, hx, h5⟩ := step_make4 o call 0
    (Env.set (Env.set (fun _ => 0) 13 (BitVec.ofNat 256 call.calldata.size)) 15 0) (s4 call)
  have hw : s5.world = worldAfter o call (s4 call) := by
    have := bb4_world o call (Env.set (Env.set (fun _ => 0) 13 (BitVec.ofNat 256 call.calldata.size)) 15 0) (s4 call)
    rw [hx] at this
    simpa using this
  have ha : e5 5 = addrOf o call := by
    have := bb4_address o call (Env.set (Env.set (fun _ => 0) 13 (BitVec.ofNat 256 call.calldata.size)) 15 0) (s4 call)
    rw [hx] at this
    simpa [addrOf] using this
  have hf : e5 7 = EvmRules.Evm.ne (addrOf o call) 0#256 := by
    have := bb4_flag o call (Env.set (Env.set (fun _ => 0) 13 (BitVec.ofNat 256 call.calldata.size)) 15 0) (s4 call)
    rw [hx] at this
    simpa [addrOf] using this
  simp only [s4] at h5
  by_cases hz : addrOf o call = 0#256
  · have h7 : e5 7 = 0#256 := by rw [hf]; exact (ne_zero_iff _).mpr hz
    rw [h7] at h5
    simp only [show ((0#256 : BitVec 256) = 0) ↔ True from iff_of_true (by decide) trivial,
      ↓reduceIte] at h5
    obtain ⟨st, hr, -⟩ := step_make1_halt o call 4 e5 s5
    simp only [Module.run, hstart, hentry, iterate, h1, step_entry1 o call hsel, step_entry2,
      step_make0 o call hsize, h5, hr, Option.map_some, hz, ↓reduceIte, hw]
  · have h7 : e5 7 ≠ 0#256 := by rw [hf]; exact fun h => hz ((ne_zero_iff _).mp h)
    have h7' : ¬ e5 7 = 0 := h7
    simp only [h7', ↓reduceIte] at h5
    obtain ⟨st, hr, -⟩ := step_make2_halt o call 4 e5 s5
    simp only [Module.run, hstart, hentry, iterate, h1, step_entry1 o call hsel, step_entry2,
      step_make0 o call hsize, h5, hr, Option.map_some, hz, ↓reduceIte, ha]

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.bb4_world' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bb4_world

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.bb4_address' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bb4_address

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.copied_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copied_init

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.bb4_world_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bb4_world_child

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.step_entry0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_entry0

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.step_entry1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_entry1

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.step_entry2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_entry2

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.step_make0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make0


/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.step_make4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make4

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.step_make2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make2

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.step_make1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make1

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.make_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_world

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.make_creates_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_creates_child


/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.step_make2_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make2_halt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.step_make1_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make1_halt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.bb4_flag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bb4_flag

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir.make_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_halt


end SolidCore.Refinement.Solar.AssembleTraceCreateMir
