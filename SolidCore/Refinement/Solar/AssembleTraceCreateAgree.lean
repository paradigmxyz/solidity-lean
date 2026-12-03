import SolidCore.Refinement.Solar.AssembleTraceCreateMir
import SolidCore.Refinement.Generic.TraceCreate
import SolidCore.Refinement.Generic.SourceRun

/-!
# Factory.make: the MIR oracle against the source's creation answer

The source side ends make with `createRes` of a creation response `resp` (the strategy's answer): the
address word when `resp.address` is nonzero, else a revert with `resp.returnData`. The MIR side
(`AssembleTraceCreateMir.make_halt`) ends with the oracle's address word, or a revert with the
oracle's return data.

`MakeAgree o call resp`: the oracle and the response agree on make's one creation, its address and,
for a failed creation, its return data, on the world after it. Under it, the observable output of the
MIR run is the response's: the address case (`make_output_addr`) and the revert case
(`make_output_revert`). Factory-local; the general form is a create clause of the trace agreement,
not stated yet. The ABI encoding of the source's returned word as 32 big-endian bytes is the next
lemma.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCreateAgree

open SolarTV SolarTV.Machine SolarTV.MIR.Lowered
open SolidCore.Refinement.Solar.AssembleTraceCreateMir
open SolidCore.Solidity.Source EvmCompiler.Simulation

/-- The oracle and a creation response agree on make's one creation. -/
structure MakeAgree (o : Oracle) (call : Call) (resp : CreateResponse) : Prop where
  addr : (addrOf o call).toNat = u256ToWord resp.address
  data : u256ToWord resp.address = 0 →
    (List.range (returndataSize o (worldAfter o call (s4 call))).toNat).map
      (fun i => (returndataByte o (worldAfter o call (s4 call)) i).toNat) =
      byteArrayToBytes resp.returnData

/-- The output an observation of a halt shows: its data's bytes, as numbers. -/
theorem observe_output (call : Call) (s : Machine.State) (h : Halt) :
    (observe call s h).output =
      match h with
      | .ret d => d.map BitVec.toNat
      | .revert d => d.map BitVec.toNat
      | _ => [] := by
  cases h <;> rfl

theorem make_output (o : Oracle) (call : Call) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0xafdcd852)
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
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0xafdcd852)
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
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0xafdcd852)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o stage0 call 7).map (fun r => (observe call r.2 r.1).output) =
      some (byteArrayToBytes resp.returnData) := by
  have h0 : addrOf o call = 0#256 := by
    apply BitVec.eq_of_toNat_eq; rw [hag.addr, hz]; rfl
  rw [make_output o call hv hsel hsize]
  simp only [h0, ↓reduceIte, hag.data hz]

/-! ## The output as the source's ABI encoding -/

/-- MIR's 32 bytes of a word are SolidCore's big-endian ABI encoding of it. -/
theorem wordBytes_toNat (a : Nat) (ha : a < 2 ^ 256) :
    (Mem.wordBytes (BitVec.ofNat 256 a)).map BitVec.toNat = SolidCore.Solidity.Source.ABI.wordToBytesBE 32 a := by
  rw [SolidCore.Refinement.Generic.wordToBytesBE_eq]
  simp only [Mem.wordBytes, List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp only [Function.comp_apply, Memory.byte, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  rw [show (2 : Nat) ^ (8 * (31 - i)) = 256 ^ (32 - 1 - i) by
    rw [show 32 - 1 - i = 31 - i by omega, Nat.pow_mul]]

/-- **The address case, as the source encodes it.** When the response created a nonzero address, the
MIR run's output is SolidCore's ABI encoding of that address word. -/
theorem make_output_abi {o : Oracle} {call : Call} {resp : CreateResponse} (hag : MakeAgree o call resp)
    (hnz : u256ToWord resp.address ≠ 0) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0xafdcd852)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o stage0 call 7).map (fun r => (observe call r.2 r.1).output) =
      some (SolidCore.Solidity.Source.ABI.wordToBytesBE 32 (u256ToWord resp.address)) := by
  rw [make_output_addr hag hnz hv hsel hsize, wordBytes_toNat]
  rw [← hag.addr]
  exact BitVec.isLt _

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateAgree.make_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_output

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateAgree.make_output_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_output_addr

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateAgree.make_output_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_output_revert


/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateAgree.wordBytes_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wordBytes_toNat

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateAgree.make_output_abi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_output_abi


end SolidCore.Refinement.Solar.AssembleTraceCreateAgree
