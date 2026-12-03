import SolidCore.Refinement.Solar.AssembleTraceCreateMir
import SolidCore.Refinement.Solar.AssembleTraceCreateAgree

/-!
# Factory.make in MIR, the second fixture

The proofs of `AssembleTraceCreateMir` and `AssembleTraceCreateAgree`, for the second Factory
fixture: its lowered MIR module (`stage0`, verbatim from the fixture's Stage0.lean) differs from the
first one in the dispatcher's selector, `0x516517ab`, and in make's value numbers. Block 4 still
copies the 48 code bytes from 70 to the heap floor 128 and runs CREATE2 of them with value 0 and the
salt at calldata offset 4, so the world after it (`worldAfter`), the address (`addrOf`) and the
agreement with a creation response (`MakeAgree`) are the first fixture's.

The frame's code is `factoryRuntime2` (`factoryCode2`), whose bytes 70..118 are still Child's init
code (`copied_init2`).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCreateMir2

open SolarTV SolarTV.Machine SolarTV.MIR.Lowered
open SolidCore.Refinement.Solar.AssembleTraceCreateMir
  (copied worldAfter childBytes s4 addrOf ne_zero_zero ne_zero_iff)

/-- Block 4's instructions, verbatim from the second fixture's Stage0.lean. -/
def bb4 : List Inst :=
  [.effect (some 19) .calldataload [.const 4],
   .word 5 (.const 48),
   .heapFloor 25 128,
   .effect none .codecopy [.value 25, .const 70, .value 5],
   .effect (some 7) .create2 [.const 0, .value 25, .value 5, .value 19],
   .ne 9 (.value 7) (.const 0)]

/-- **Block 4 adds exactly one creation event.** -/
theorem bb4_world (o : Oracle) (call : Call) (env : Env) (s : State) :
    (execInsts o call bb4 env s).map (fun r => r.2.world) = some (worldAfter o call s) := by
  simp [bb4, execInsts, Effect.apply, Operand.eval, Env.set, worldAfter, copied, created]

/-- The address block 4 binds is the oracle's result on that world, its low 160 bits. -/
theorem bb4_address (o : Oracle) (call : Call) (env : Env) (s : State) :
    (execInsts o call bb4 env s).map (fun r => r.1 7) =
      some (BitVec.ofNat 256 ((o.result (worldAfter o call s)).toNat % 2 ^ 160)) := by
  simp [bb4, execInsts, Effect.apply, Operand.eval, Env.set, worldAfter, copied, created]

/-- The flag block 4 branches on is whether the created address is nonzero. -/
theorem bb4_flag (o : Oracle) (call : Call) (env : Env) (s : State) :
    (execInsts o call bb4 env s).map (fun r => r.1 9) =
      some (EvmRules.Evm.ne (BitVec.ofNat 256 ((o.result (worldAfter o call s)).toNat % 2 ^ 160)) 0#256) := by
  simp [bb4, execInsts, Effect.apply, Operand.eval, Env.set, worldAfter, copied, created]

/-! ## The copied bytes are Child's init code -/

open SolidCore.Refinement.Solar.AssembleTraceCreateFactory in
/-- The second fixture's Factory runtime as the frame's code. -/
def factoryCode2 : ByteArray := ⟨(factoryRuntime2.map UInt8.ofNat).toArray⟩

open SolidCore.Refinement.Solar.AssembleCodeCopy EthLib.Base in
/-- **Block 4 creates from Child's init code** when the oracle's code is the second runtime. -/
theorem copied_init2 {o : Oracle} (hc : CodeOk o factoryCode2) (s : State) :
    ((copied o s).expand 128 48).read 128 48 = childBytes := by
  rw [Mem.read_expand, copied, Mem.read_write_same]
  have h : ∀ i ∈ List.range 48, codeByte o (70 + i) = (byteAt factoryCode2 (70 + i)).toBitVec := by
    intro i hi
    simp only [List.mem_range] at hi
    exact codeByte_eq hc (by omega)
  rw [List.map_congr_left h]
  decide

/-- **The creation event of block 4**, under an oracle whose code is the second runtime. -/
theorem bb4_world_child {o : Oracle} (hc : AssembleCodeCopy.CodeOk o factoryCode2) (call : Call)
    (env : Env) (s : State) :
    (execInsts o call bb4 env s).map (fun r => r.2.world) =
      some (s.world ++ [.create [0, calldataWord call 4] childBytes s.storage s.transient]) := by
  rw [bb4_world, worldAfter, copied_init2 hc]

/-! ## The module run of make -/

/-- Factory's lowered MIR module of the second fixture, verbatim from its Stage0.lean (pass
lower-evm-shaped). -/
def stage0 : Module :=
  { entry := 1,
    functions := [
    -- @make
    { params := [],
      blocks := [
      -- bb0
      ⟨[],
        [.effect (some 15) .calldatasize [],
         .pure 17 .lt [.value 15, .const 36]],
        .branch (.value 17) 3 4⟩,
      -- bb1
      ⟨[],
        [.effect (some 12) .returndatasize [],
         .effect none .returndatacopy [.const 0, .const 0, .value 12],
         .effect (some 13) .returndatasize []],
        .revert (.const 0) (.value 13)⟩,
      -- bb2
      ⟨[],
        [.effect none .mstore [.const 0, .value 7]],
        .ret (.const 0) (.const 32)⟩,
      -- bb3
      ⟨[],
        [],
        .revert (.const 0) (.const 0)⟩,
      -- bb4
      ⟨[],
        [.effect (some 19) .calldataload [.const 4],
         .word 5 (.const 48),
         .heapFloor 25 128,
         .effect none .codecopy [.value 25, .const 70, .value 5],
         .effect (some 7) .create2 [.const 0, .value 25, .value 5, .value 19],
         .ne 9 (.value 7) (.const 0)],
        .branch (.value 9) 2 1⟩],
      entryHeap := some 128 },
    -- @entry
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
        .switch (.value 6) 3 [(.const 0x516517ab, 2)]⟩,
      -- bb2
      ⟨[],
        [],
        .tailCall 0 []⟩,
      -- bb3
      ⟨[],
        [],
        .revert (.const 0) (.const 0)⟩] }] }

/-- Step 1: the entry's block 0 sees zero value and goes to block 1. -/
theorem step_entry0 (o : Oracle) (call : Call) (hv : call.callvalue = 0) (p : Nat) (env : Env)
    (s : State) :
    ∃ env', moduleBlock o call stage0 ([], .enter 1 p 0, env, s) =
      some (.inr ([], .enter 1 0 1, env', s)) := by
  have h0 : BitVec.ofNat 256 call.callvalue = 0#256 := by simp [hv]
  simp only [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, Effect.apply,
    Operand.eval, List.map, List.getElem?_cons_succ, List.getElem?_cons_zero, h0]
  exact ⟨(env.set 0 0#256).set 2 0#256, by simp [Env.set, ne_zero_zero]⟩

/-- Step 2: the dispatcher reads make's selector `0x516517ab` and goes to block 2. -/
theorem step_entry1 (o : Oracle) (call : Call)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab) (p : Nat) (env : Env)
    (s : State) :
    moduleBlock o call stage0 ([], .enter 1 p 1, env, s) =
      some (.inr ([], .enter 1 1 2, (env.set 4 (calldataWord call 0)).set 6 0x516517ab, s)) := by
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
        (env.set 15 (BitVec.ofNat 256 call.calldata.size)).set 17 0, s)) := by
  simp only [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, Effect.apply,
    Operand.eval, List.map, List.getElem?_cons_zero, Env.set, ↓reduceIte,
    hsize]

/-- Step 5: make's block 4 runs `bb4` and branches on value 9: block 2 when the created address is
nonzero, block 1 when it is zero. -/
theorem step_make4 (o : Oracle) (call : Call) (p : Nat) (env : Env) (s : State) :
    ∃ env' s', execInsts o call bb4 env s = some (env', s') ∧
      moduleBlock o call stage0 ([], .enter 0 p 4, env, s) =
        some (.inr ([], .enter 0 4 (if env' 9 = 0 then 1 else 2), env', s')) := by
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

/-- Block 2 returns the 32 bytes of the word value 7 holds. -/
theorem step_make2_halt (o : Oracle) (call : Call) (p : Nat) (env : Env) (s : State) :
    ∃ st, moduleBlock o call stage0 ([], .enter 0 p 2, env, s) =
      some (.inl (.ret (Mem.wordBytes (env 7)), st)) ∧ st.world = s.world := by
  simp [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, Effect.apply, Operand.eval,
    halt, Mem.read_store_same]

/-- Block 1 reverts with the oracle's return data of the world it runs in. -/
theorem step_make1_halt (o : Oracle) (call : Call) (p : Nat) (env : Env) (s : State) :
    ∃ st, moduleBlock o call stage0 ([], .enter 0 p 1, env, s) =
      some (.inl (.revert ((List.range (returndataSize o s.world).toNat).map
        (fun i => returndataByte o s.world i)), st)) ∧ st.world = s.world := by
  simp [moduleBlock, stage0, segment, splitCall, bindPhis, execInsts, Effect.apply, Operand.eval,
    Env.set, halt, Mem.read_write_same]

/-- The environment make's block 4 starts from. -/
def env4 (call : Call) : Env :=
  Env.set (Env.set (fun _ => 0) 15 (BitVec.ofNat 256 call.calldata.size)) 17 0

/-- **A call of make runs to its end with exactly one event: the creation of block 4.** -/
theorem make_world (o : Oracle) (call : Call) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o stage0 call 7).map (fun r => r.2.world) = some (worldAfter o call (s4 call)) := by
  have hstart : stage0.startState (State.initial call) = State.initial call := by
    simp [Module.startState, stage0, Function.start]
  have hentry : stage0.entry = 1 := rfl
  obtain ⟨e1, h1⟩ := step_entry0 o call hv 0 (fun _ => 0) (State.initial call)
  obtain ⟨e5, s5, hx, h5⟩ := step_make4 o call 0 (env4 call) (s4 call)
  have hw : s5.world = worldAfter o call (s4 call) := by
    have := bb4_world o call (env4 call) (s4 call)
    rw [hx] at this
    simpa using this
  simp only [s4, env4] at h5
  obtain ⟨r1, hr1, hw1⟩ := step_make1 o call 4 e5 s5
  obtain ⟨r2, hr2, hw2⟩ := step_make2 o call 4 e5 s5
  by_cases hz : e5 9 = 0
  · simp only [hz, ↓reduceIte] at h5
    simp only [Module.run, hstart, hentry, iterate, h1, step_entry1 o call hsel, step_entry2,
      step_make0 o call hsize, h5, hr1, Option.map_some, hw1, hw]
  · simp only [hz, ↓reduceIte] at h5
    simp only [Module.run, hstart, hentry, iterate, h1, step_entry1 o call hsel, step_entry2,
      step_make0 o call hsize, h5, hr2, Option.map_some, hw2, hw]

/-- **The run's one event is the CREATE2 of Child**, under an oracle whose code is the second
runtime. -/
theorem make_creates_child {o : Oracle} (hc : AssembleCodeCopy.CodeOk o factoryCode2) (call : Call)
    (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o stage0 call 7).map (fun r => r.2.world) =
      some [.create [0, calldataWord call 4] childBytes (s4 call).storage (s4 call).transient] := by
  rw [make_world o call hv hsel hsize, worldAfter, copied_init2 hc]
  rfl

/-! ## What the run of make returns -/

/-- **What the run of make returns.** With zero value, make's selector `0x516517ab` and at least 36
bytes of calldata: the 32-byte word of the created address when it is nonzero, else a revert with the
oracle's return data of the world after the creation. -/
theorem make_halt (o : Oracle) (call : Call) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab)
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
  obtain ⟨e5, s5, hx, h5⟩ := step_make4 o call 0 (env4 call) (s4 call)
  have hw : s5.world = worldAfter o call (s4 call) := by
    have := bb4_world o call (env4 call) (s4 call)
    rw [hx] at this
    simpa using this
  have ha : e5 7 = addrOf o call := by
    have := bb4_address o call (env4 call) (s4 call)
    rw [hx] at this
    simpa [addrOf] using this
  have hf : e5 9 = EvmRules.Evm.ne (addrOf o call) 0#256 := by
    have := bb4_flag o call (env4 call) (s4 call)
    rw [hx] at this
    simpa [addrOf] using this
  simp only [s4, env4] at h5
  by_cases hz : addrOf o call = 0#256
  · have h9 : e5 9 = 0#256 := by rw [hf]; exact (ne_zero_iff _).mpr hz
    rw [h9] at h5
    simp only [show ((0#256 : BitVec 256) = 0) ↔ True from iff_of_true (by decide) trivial,
      ↓reduceIte] at h5
    obtain ⟨st, hr, -⟩ := step_make1_halt o call 4 e5 s5
    simp only [Module.run, hstart, hentry, iterate, h1, step_entry1 o call hsel, step_entry2,
      step_make0 o call hsize, h5, hr, Option.map_some, hz, ↓reduceIte, hw]
  · have h9 : e5 9 ≠ 0#256 := by rw [hf]; exact fun h => hz ((ne_zero_iff _).mp h)
    have h9' : ¬ e5 9 = 0 := h9
    simp only [h9', ↓reduceIte] at h5
    obtain ⟨st, hr, -⟩ := step_make2_halt o call 4 e5 s5
    simp only [Module.run, hstart, hentry, iterate, h1, step_entry1 o call hsel, step_entry2,
      step_make0 o call hsize, h5, hr, Option.map_some, hz, ↓reduceIte, ha]

/-! ## The MIR oracle against the source's creation answer -/

section Agree

open SolidCore.Refinement.Solar.AssembleTraceCreateAgree (MakeAgree observe_output wordBytes_toNat)
open SolidCore.Solidity.Source EvmCompiler.Simulation

/-- The observable output of the run of make: the address word's bytes, or the return data. -/
theorem make_output (o : Oracle) (call : Call) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o stage0 call 7).map (fun r => (observe call r.2 r.1).output) =
      some (if addrOf o call = 0#256 then
          (List.range (returndataSize o (worldAfter o call (s4 call))).toNat).map
            (fun i => (returndataByte o (worldAfter o call (s4 call)) i).toNat)
        else (Mem.wordBytes (addrOf o call)).map BitVec.toNat) := by
  have h := make_halt o call hv hsel hsize
  cases hr : Module.run o stage0 call 7 with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq] at h ⊢
    rw [observe_output, h]
    by_cases hz : addrOf o call = 0#256 <;> simp [hz, Function.comp_def]

/-- **The address case.** When the response created a nonzero address, the MIR run's output is the
32 bytes of that address. -/
theorem make_output_addr {o : Oracle} {call : Call} {resp : CreateResponse} (hag : MakeAgree o call resp)
    (hnz : u256ToWord resp.address ≠ 0) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o stage0 call 7).map (fun r => (observe call r.2 r.1).output) =
      some ((Mem.wordBytes (BitVec.ofNat 256 (u256ToWord resp.address))).map BitVec.toNat) := by
  have ha : addrOf o call = BitVec.ofNat 256 (u256ToWord resp.address) := by
    rw [← hag.addr]; simp
  have hne : addrOf o call ≠ 0#256 := by
    intro h0; apply hnz; rw [← hag.addr, h0]; rfl
  rw [make_output o call hv hsel hsize]
  simp only [hne, ↓reduceIte]
  rw [ha]

/-- **The revert case.** When the response created nothing, the MIR run's output is the response's
return data. -/
theorem make_output_revert {o : Oracle} {call : Call} {resp : CreateResponse} (hag : MakeAgree o call resp)
    (hz : u256ToWord resp.address = 0) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o stage0 call 7).map (fun r => (observe call r.2 r.1).output) =
      some (byteArrayToBytes resp.returnData) := by
  have h0 : addrOf o call = 0#256 := by
    apply BitVec.eq_of_toNat_eq; rw [hag.addr, hz]; rfl
  rw [make_output o call hv hsel hsize]
  simp only [h0, ↓reduceIte, hag.data hz]

/-- **The address case, as the source encodes it.** When the response created a nonzero address, the
MIR run's output is SolidCore's ABI encoding of that address word. -/
theorem make_output_abi {o : Oracle} {call : Call} {resp : CreateResponse} (hag : MakeAgree o call resp)
    (hnz : u256ToWord resp.address ≠ 0) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o stage0 call 7).map (fun r => (observe call r.2 r.1).output) =
      some (SolidCore.Solidity.Source.ABI.wordToBytesBE 32 (u256ToWord resp.address)) := by
  rw [make_output_addr hag hnz hv hsel hsize, wordBytes_toNat]
  rw [← hag.addr]
  exact BitVec.isLt _

end Agree

/-! ## Non-vacuity -/

/-- An oracle that answers every read with zero. -/
def o0 : Oracle :=
  { env := fun _ _ _ => 0, result := fun _ => 0, storageAfter := fun _ _ => 0,
    transientAfter := fun _ _ => 0, keccak := fun _ => 0, caller := 0 }

/-- The oracle `o0` with the reads of the second runtime as its code. -/
def oc : Oracle := AssembleCodeCopy.codeOracle factoryCode2 o0

/-- `oc` meets `CodeOk` for the second runtime. -/
theorem oc_ok : AssembleCodeCopy.CodeOk oc factoryCode2 := AssembleCodeCopy.codeOracle_ok _ _

/-- A call of make with zero value: the selector `0x516517ab` and a 32-byte salt. -/
def exCall : Call :=
  { calldata := ⟨#[0x51, 0x65, 0x17, 0xab,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]⟩,
    callvalue := 0, storage := [] }

theorem exCall_sel : evalPure .shr [224, calldataWord exCall 0] = some 0x516517ab := by
  decide +kernel

theorem exCall_size_eq : exCall.calldata.size = 36 := rfl

theorem exCall_size : evalPure .lt [BitVec.ofNat 256 exCall.calldata.size, 36] = some 0 := by
  rw [exCall_size_eq]; decide

/-- `make_halt`'s hypotheses all hold for `oc` and `exCall`. -/
example :
    (Module.run oc stage0 exCall 7).map (fun r => r.1) =
      some (if addrOf oc exCall = 0#256 then
          .revert ((List.range (returndataSize oc (worldAfter oc exCall (s4 exCall))).toNat).map
            (fun i => returndataByte oc (worldAfter oc exCall (s4 exCall)) i))
        else .ret (Mem.wordBytes (addrOf oc exCall))) :=
  make_halt oc exCall rfl exCall_sel exCall_size

/-- `make_creates_child`'s hypotheses all hold for `oc` and `exCall`. -/
example :
    (Module.run oc stage0 exCall 7).map (fun r => r.2.world) =
      some [.create [0, calldataWord exCall 4] childBytes (s4 exCall).storage
        (s4 exCall).transient] :=
  make_creates_child oc_ok exCall rfl exCall_sel exCall_size


/-! ### The agreement theorems' hypotheses hold together -/

section AgreeExamples

open SolidCore.Refinement.Solar.AssembleTraceCreateAgree (MakeAgree)
open SolidCore.Solidity.Source EvmCompiler.Simulation

/-- The oracle `o0` whose creations all return address 1, with the second runtime as its code. -/
def o1 : Oracle := AssembleCodeCopy.codeOracle factoryCode2 { o0 with result := fun _ => 1 }

theorem o1_ok : AssembleCodeCopy.CodeOk o1 factoryCode2 := AssembleCodeCopy.codeOracle_ok _ _

/-- A response that created address 1. -/
def resp1 : CreateResponse :=
  { address := EvmYul.UInt256.ofNat 1, returnData := ByteArray.empty, postWorld := default, returnedGas := EvmYul.UInt256.ofNat 0 }

/-- A response that created nothing and returned no data. -/
def resp0 : CreateResponse :=
  { address := EvmYul.UInt256.ofNat 0, returnData := ByteArray.empty, postWorld := default, returnedGas := EvmYul.UInt256.ofNat 0 }

/-- `o1` agrees with `resp1` on make's creation for `exCall`. -/
theorem resp1_ne : u256ToWord resp1.address ≠ 0 := by decide

theorem resp0_eq : u256ToWord resp0.address = 0 := by decide

theorem agree1 : MakeAgree o1 exCall resp1 where
  addr := by simp [addrOf, o1, AssembleCodeCopy.codeOracle, o0]; rfl
  data := fun h => absurd h resp1_ne

/-- `oc` agrees with `resp0` on make's creation for `exCall`. -/
theorem agree0 : MakeAgree oc exCall resp0 where
  addr := by simp [addrOf, oc, AssembleCodeCopy.codeOracle, o0]; rfl
  data := by
    intro _
    simp [returndataSize, oc, AssembleCodeCopy.codeOracle, o0, resp0, byteArrayToBytes]

/-- `make_output_abi`'s hypotheses all hold at once. -/
example :
    (Module.run o1 stage0 exCall 7).map (fun r => (observe exCall r.2 r.1).output) =
      some (SolidCore.Solidity.Source.ABI.wordToBytesBE 32 (u256ToWord resp1.address)) :=
  make_output_abi agree1 resp1_ne rfl exCall_sel exCall_size

/-- `make_output_addr`'s hypotheses all hold at once. -/
example :
    (Module.run o1 stage0 exCall 7).map (fun r => (observe exCall r.2 r.1).output) =
      some ((Mem.wordBytes (BitVec.ofNat 256 (u256ToWord resp1.address))).map BitVec.toNat) :=
  make_output_addr agree1 resp1_ne rfl exCall_sel exCall_size

/-- `make_output_revert`'s hypotheses all hold at once. -/
example :
    (Module.run oc stage0 exCall 7).map (fun r => (observe exCall r.2 r.1).output) =
      some (byteArrayToBytes resp0.returnData) :=
  make_output_revert agree0 resp0_eq rfl exCall_sel exCall_size

/-- `make_output`'s hypotheses all hold at once. -/
example :
    (Module.run oc stage0 exCall 7).map (fun r => (observe exCall r.2 r.1).output) =
      some (if addrOf oc exCall = 0#256 then
          (List.range (returndataSize oc (worldAfter oc exCall (s4 exCall))).toNat).map
            (fun i => (returndataByte oc (worldAfter oc exCall (s4 exCall)) i).toNat)
        else (Mem.wordBytes (addrOf oc exCall)).map BitVec.toNat) :=
  make_output oc exCall rfl exCall_sel exCall_size

end AgreeExamples

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.bb4_world' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bb4_world

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.bb4_address' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bb4_address

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.bb4_flag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bb4_flag

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.copied_init2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copied_init2

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.bb4_world_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bb4_world_child

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.step_entry0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_entry0

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.step_entry1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_entry1

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.step_entry2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_entry2

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.step_make0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make0

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.step_make4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make4

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.step_make2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make2

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.step_make1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make1

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.step_make2_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make2_halt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.step_make1_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make1_halt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.make_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_world

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.make_creates_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_creates_child

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.make_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_halt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.make_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_output

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.make_output_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_output_addr

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.make_output_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_output_revert

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.make_output_abi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_output_abi

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.oc_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms oc_ok

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.exCall_sel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exCall_sel

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.exCall_size_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms exCall_size_eq

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.exCall_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exCall_size

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.o1_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms o1_ok

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.resp1_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resp1_ne

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.resp0_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resp0_eq

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.agree1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms agree1

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMir2.agree0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms agree0

end SolidCore.Refinement.Solar.AssembleTraceCreateMir2
