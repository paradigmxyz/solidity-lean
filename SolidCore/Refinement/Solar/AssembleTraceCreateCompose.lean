import SolidCore.Refinement.Generic.TraceCreateRun
import SolidCore.Refinement.Generic.Stage
import SolidCore.Refinement.Solar.AssembleTraceCreateMir2

/-!
# Factory.make, source against MIR, per call

The second Factory fixture (word salt), `make(uint256 s) returns (address)`, compared call by call:

- `make_source_output`: what SolidCore's dispatcher call of `make(w)` shows, answered by the strategy
  `σ`. Let `resp` be `σ`'s answer to the body's one CREATE2 (`createAns`). When `resp`'s address is
  nonzero (and fits in 160 bits, as every address the MIR run can agree with does) the call succeeds
  with the address as its 32-byte big-endian word; when it is zero the call fails with `resp`'s raw
  return data.
- `make_mir_obs`: the same two cases for the MIR run of `stage0`, under `MakeAgree o call resp`.
- `make_source_mir`: so for a call whose calldata is `make(w)`'s (`Abi.calldata 0x516517ab [w]`, the
  bytes of `makeCalldata w`) with no value, and an oracle that agrees with `resp`, the source's success
  and output equal the MIR run's. The MIR side's selector and size facts (`make_sel`, `make_size`)
  follow from the calldata's shape.

The 160-bit premise of the success case of `make_source_output` is needed: a strategy may answer a
creation with a wider word, and the source's ABI encoding of the `address` return refuses it. Under
`MakeAgree` it holds (`agree_lt`), since the MIR run's address is the low 160 bits of the oracle's.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCreateCompose

open SolarTV SolarTV.Machine SolarTV.MIR.Lowered
open SolidCore.Refinement.Solar.AssembleTraceCreateMir (addrOf)
open SolidCore.Refinement.Solar.AssembleTraceCreateAgree (MakeAgree)
open SolidCore.Refinement.TraceCreate
open SolidCore.Solidity.Source (Contract Context FunctionDef BindingDecl u256ToWord byteArrayToBytes
  decodeCreateResponse wordToU256)
open EvmCompiler.Simulation

/-! ## The source side -/

theorem u256ToWord_lt (u : EvmYul.UInt256) : u256ToWord u < 2 ^ 256 := u.val.isLt

/-- **What SolidCore's call of make(w) shows.** Under the premises of `callCalldata_make2`, with the
return an `address`, let `resp` be the strategy's answer to the body's one CREATE2: when its address is
nonzero and fits in 160 bits the call succeeds with that address as its 32-byte big-endian word, and
when it is zero the call fails with `resp`'s return data. -/
theorem make_source_output (σ : Trace.Strategy) (f : Nat) {core : Contract} {base : Context}
    {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address)
    {w : Nat} (hw : w < 2 ^ 256) (call : Call) :
    (u256ToWord (createAns σ [] (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r)
        "Child" w).address ≠ 0 →
      u256ToWord (createAns σ [] (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r)
        "Child" w).address < 2 ^ 160 →
      (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0
          selfAddress callerAddress 0 (makeCalldata w)).map
          (fun res => ((SolidCore.Refinement.Source.observe call res).success,
            (SolidCore.Refinement.Source.observe call res).output)) =
        some (true, SolidCore.Solidity.Source.ABI.wordToBytesBE 32
          (u256ToWord (createAns σ [] (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r)
            "Child" w).address))) ∧
    (u256ToWord (createAns σ [] (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r)
        "Child" w).address = 0 →
      (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0
          selfAddress callerAddress 0 (makeCalldata w)).map
          (fun res => ((SolidCore.Refinement.Source.observe call res).success,
            (SolidCore.Refinement.Source.observe call res).output)) =
        some (false, byteArrayToBytes (createAns σ [] (makeCtx core base w)
          (makeEntry (makeCtx core base w) st0 w r) "Child" w).returnData)) := by
  have hobs := callCalldata_make2_obs σ f hfind hbody hparams hcl hrets hrty hw (base := base)
    (st0 := st0)
  refine ⟨fun hnz hlt => ?_, fun hz => ?_⟩
  · have hnz' : u256ToWord (makeResp σ core base st0 w r).address ≠ 0 := hnz
    have hs : (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).success =
        true := by
      simp only [decodeCreateResponse, bne_iff_ne, ne_eq]
      exact hnz'
    rw [hobs.1 hs hlt]
    simp only [Option.map_some, SolidCore.Refinement.Source.observe, decodeCreateResponse,
      SolidCore.Solidity.Source.ABI.encodeWord, SolidCore.Solidity.Source.ABI.wordBytes,
      SolidCore.Refinement.Dirty.norm_of_lt (u256ToWord_lt _)]
    rfl
  · have hz' : u256ToWord (makeResp σ core base st0 w r).address = 0 := hz
    have hs : (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).success =
        false := by
      simp only [decodeCreateResponse, hz', bne_self_eq_false]
    rw [hobs.2 hs]
    rfl

/-! ## The calldata of make(w) -/

/-- The call's bytes, as the source reads them, are `make(w)`'s calldata. -/
theorem make_calldata_list {w : Nat} {call : Call} (hcd : call.calldata = Abi.calldata 0x516517ab [w]) :
    call.calldata.data.toList.map (·.toNat) = makeCalldata w := by
  rw [hcd]
  simp [Abi.calldata, makeCalldata, SolidCore.Refinement.Dirty.argBytes]

/-- The MIR dispatcher's selector fact, from the calldata's shape. -/
theorem make_sel {w : Nat} (hw : w < 2 ^ 256) {call : Call}
    (hcd : call.calldata = Abi.calldata 0x516517ab [w]) :
    evalPure .shr [224, calldataWord call 0] = some 0x516517ab := by
  rw [SolidCore.Refinement.Generic.calldataWord_eq, hcd,
    Evm.calldata_eq_cdOf _ [w] (by simpa using hw)]
  have := Evm.shr_cdOf_selectorOf 0x516517ab ([w].map (BitVec.ofNat 256)) (by decide)
  simp only [evalPure, EVM.step, List.map_cons, List.map_nil] at this ⊢
  simpa [EvmRules.Evm.shr, EthLib.Execution.Evm.bitwiseShr] using this

/-- The calldata of make(w) is 36 bytes. -/
theorem make_size_eq {w : Nat} (hw : w < 2 ^ 256) {call : Call}
    (hcd : call.calldata = Abi.calldata 0x516517ab [w]) : call.calldata.size = 36 := by
  rw [hcd, Evm.calldata_eq_cdOf _ [w] (by simpa using hw), Evm.size_cdOf, Evm.size_selectorOf]
  rfl

/-- The MIR size check's fact, from the calldata's shape. -/
theorem make_size {w : Nat} (hw : w < 2 ^ 256) {call : Call}
    (hcd : call.calldata = Abi.calldata 0x516517ab [w]) :
    evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0 := by
  rw [make_size_eq hw hcd]
  decide

/-! ## The MIR side -/

/-- The MIR run of make succeeds exactly when the created address is nonzero. -/
theorem make_success (o : Oracle) (call : Call) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o AssembleTraceCreateMir2.stage0 call 7).map (fun r => (observe call r.2 r.1).success) =
      some (decide (addrOf o call ≠ 0#256)) := by
  have h := AssembleTraceCreateMir2.make_halt o call hv hsel hsize
  cases hr : Module.run o AssembleTraceCreateMir2.stage0 call 7 with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq] at h ⊢
    rw [h]
    by_cases hz : addrOf o call = 0#256 <;> simp [hz, observe]

theorem map_pair {α β γ : Type} {x : Option α} {f : α → β} {g : α → γ} {b : β} {c : γ}
    (hf : x.map f = some b) (hg : x.map g = some c) :
    x.map (fun a => (f a, g a)) = some (b, c) := by
  cases x with
  | none => simp at hf
  | some a =>
    simp only [Option.map_some, Option.some.injEq] at hf hg ⊢
    rw [hf, hg]

/-- **What the MIR run of make shows**, against a creation response it agrees with: success with the
address's 32-byte word when the address is nonzero, failure with the response's return data when it
is zero. -/
theorem make_mir_obs {o : Oracle} {call : Call} {resp : CreateResponse} (hag : MakeAgree o call resp)
    (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (u256ToWord resp.address ≠ 0 →
      (Module.run o AssembleTraceCreateMir2.stage0 call 7).map
          (fun r => ((observe call r.2 r.1).success, (observe call r.2 r.1).output)) =
        some (true, SolidCore.Solidity.Source.ABI.wordToBytesBE 32 (u256ToWord resp.address))) ∧
    (u256ToWord resp.address = 0 →
      (Module.run o AssembleTraceCreateMir2.stage0 call 7).map
          (fun r => ((observe call r.2 r.1).success, (observe call r.2 r.1).output)) =
        some (false, byteArrayToBytes resp.returnData)) := by
  refine ⟨fun hnz => ?_, fun hz => ?_⟩
  · have hne : addrOf o call ≠ 0#256 := by
      intro h0; apply hnz; rw [← hag.addr, h0]; rfl
    refine map_pair ?_ (AssembleTraceCreateMir2.make_output_abi hag hnz hv hsel hsize)
    rw [make_success o call hv hsel hsize]
    simp [hne]
  · have h0 : addrOf o call = 0#256 := by
      apply BitVec.eq_of_toNat_eq; rw [hag.addr, hz]; rfl
    refine map_pair ?_ (AssembleTraceCreateMir2.make_output_revert hag hz hv hsel hsize)
    rw [make_success o call hv hsel hsize]
    simp [h0]

/-- An address the MIR run agrees with fits in 160 bits. -/
theorem agree_lt {o : Oracle} {call : Call} {resp : CreateResponse} (hag : MakeAgree o call resp) :
    u256ToWord resp.address < 2 ^ 160 := by
  rw [← hag.addr]
  simp only [addrOf, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))

/-! ## Source against MIR -/

/-- **Factory.make, source against MIR.** For a call whose calldata is `make(w)`'s with no value, and
an oracle that agrees with the strategy's answer to the body's one CREATE2, SolidCore's dispatcher call
(answered by the strategy, with the premises of `callCalldata_make2`) and the MIR run of `stage0` show
the same success and output. -/
theorem make_source_mir (σ : Trace.Strategy) (f : Nat) {core : Contract} {base : Context}
    {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address)
    {w : Nat} (hw : w < 2 ^ 256) (o : Oracle) (call : Call)
    (hcd : call.calldata = Abi.calldata 0x516517ab [w]) (hv : call.callvalue = 0)
    (hag : MakeAgree o call (createAns σ [] (makeCtx core base w)
      (makeEntry (makeCtx core base w) st0 w r) "Child" w)) :
    (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0
        selfAddress callerAddress 0 (call.calldata.data.toList.map (·.toNat))).map
        (fun res => ((SolidCore.Refinement.Source.observe call res).success,
          (SolidCore.Refinement.Source.observe call res).output)) =
      (Module.run o AssembleTraceCreateMir2.stage0 call 7).map
        (fun r => ((observe call r.2 r.1).success, (observe call r.2 r.1).output)) := by
  rw [make_calldata_list hcd]
  have hsrc := make_source_output σ f hfind hbody hparams hcl hrets hrty hw call (base := base)
    (st0 := st0)
  have hmir := make_mir_obs hag hv (make_sel hw hcd) (make_size hw hcd)
  by_cases hz : u256ToWord (createAns σ [] (makeCtx core base w)
      (makeEntry (makeCtx core base w) st0 w r) "Child" w).address = 0
  · rw [hsrc.2 hz, hmir.2 hz]
  · rw [hsrc.1 hz (agree_lt hag), hmir.1 hz]

/-! ## Non-vacuity -/

section Examples

open SolidCore.Solidity.Source (State)

/-- A call of make(w) with no value and empty storage. -/
def makeCall (w : Nat) : Call :=
  { calldata := Abi.calldata 0x516517ab [w], callvalue := 0, storage := [] }

theorem sMake_addr : u256ToWord (createAns σMake [] (makeCtx factoryCore factoryCore.context 7)
    (makeEntry (makeCtx factoryCore factoryCore.context 7) State.empty 7 makeRet) "Child" 7).address =
      0x1234 := by
  have hu : u256ToWord (wordToU256 0x1234) = 0x1234 := by decide
  simp [createAns, σMake, Trace.TOut.toCreateResponse, hu]

theorem sFail_addr : u256ToWord (createAns Trace.σFail [] (makeCtx factoryCore factoryCore.context 7)
    (makeEntry (makeCtx factoryCore factoryCore.context 7) State.empty 7 makeRet) "Child" 7).address =
      0 := by
  have hu : u256ToWord (wordToU256 0) = 0 := by decide
  simp [createAns, Trace.σFail, Trace.TOut.fail, Trace.TOut.toCreateResponse, hu]

theorem sFail_data : byteArrayToBytes (createAns Trace.σFail [] (makeCtx factoryCore factoryCore.context 7)
    (makeEntry (makeCtx factoryCore factoryCore.context 7) State.empty 7 makeRet) "Child" 7).returnData =
      [] := by
  simp [createAns, Trace.σFail, Trace.TOut.fail, Trace.TOut.toCreateResponse,
    SolidCore.Solidity.Source.bytesToByteArray, byteArrayToBytes]

/-- The success branch of `make_source_output` is reachable: under `σMake` the call of make(7)
succeeds with the word of the address `0x1234`. -/
example : (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf σMake) 3 factoryCore
      factoryCore.context State.empty selfAddress callerAddress 0 (makeCalldata 7)).map
      (fun res => ((SolidCore.Refinement.Source.observe (makeCall 7) res).success,
        (SolidCore.Refinement.Source.observe (makeCall 7) res).output)) =
    some (true, SolidCore.Solidity.Source.ABI.wordToBytesBE 32 0x1234) := by
  have := (make_source_output σMake 0 factoryCore_find rfl rfl rfl (r := makeRet) rfl rfl (w := 7)
    (by decide) (makeCall 7) (base := factoryCore.context) (st0 := State.empty)).1
    (by rw [sMake_addr]; decide) (by rw [sMake_addr]; decide)
  rw [this, sMake_addr]

/-- The failure branch of `make_source_output` is reachable: under the always-failing strategy the
call of make(7) fails with empty return data. -/
example : (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf Trace.σFail) 3 factoryCore
      factoryCore.context State.empty selfAddress callerAddress 0 (makeCalldata 7)).map
      (fun res => ((SolidCore.Refinement.Source.observe (makeCall 7) res).success,
        (SolidCore.Refinement.Source.observe (makeCall 7) res).output)) =
    some (false, []) := by
  have := (make_source_output Trace.σFail 0 factoryCore_find rfl rfl rfl (r := makeRet) rfl rfl (w := 7)
    (by decide) (makeCall 7) (base := factoryCore.context) (st0 := State.empty)).2 sFail_addr
  rw [this, sFail_data]

/-- An oracle whose creations all return address `0x1234`, with the second runtime as its code. -/
def oMake : Oracle :=
  AssembleCodeCopy.codeOracle AssembleTraceCreateMir2.factoryCode2
    { AssembleTraceCreateMir2.o0 with result := fun _ => 0x1234 }

theorem agreeMake : MakeAgree oMake (makeCall 7) (createAns σMake [] (makeCtx factoryCore factoryCore.context 7)
    (makeEntry (makeCtx factoryCore factoryCore.context 7) State.empty 7 makeRet) "Child" 7) where
  addr := by
    rw [sMake_addr]
    simp [addrOf, oMake, AssembleCodeCopy.codeOracle, AssembleTraceCreateMir2.o0]
  data := fun h => absurd h (by rw [sMake_addr]; decide)

theorem agreeFail : MakeAgree AssembleTraceCreateMir2.oc (makeCall 7)
    (createAns Trace.σFail [] (makeCtx factoryCore factoryCore.context 7)
      (makeEntry (makeCtx factoryCore factoryCore.context 7) State.empty 7 makeRet) "Child" 7) where
  addr := by
    rw [sFail_addr]
    simp [addrOf, AssembleTraceCreateMir2.oc, AssembleCodeCopy.codeOracle, AssembleTraceCreateMir2.o0]
  data := by
    intro _
    rw [sFail_data]
    simp [returndataSize, AssembleTraceCreateMir2.oc, AssembleCodeCopy.codeOracle,
      AssembleTraceCreateMir2.o0]

/-- `make_source_mir`'s premises hold together on the success branch: `σMake` and `oMake` on
make(7). -/
example : (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf σMake) 3 factoryCore
      factoryCore.context State.empty selfAddress callerAddress 0
      ((makeCall 7).calldata.data.toList.map (·.toNat))).map
      (fun res => ((SolidCore.Refinement.Source.observe (makeCall 7) res).success,
        (SolidCore.Refinement.Source.observe (makeCall 7) res).output)) =
    (Module.run oMake AssembleTraceCreateMir2.stage0 (makeCall 7) 7).map
      (fun r => ((observe (makeCall 7) r.2 r.1).success, (observe (makeCall 7) r.2 r.1).output)) :=
  make_source_mir σMake 0 factoryCore_find rfl rfl rfl rfl rfl (by decide) oMake (makeCall 7) rfl rfl
    agreeMake

/-- On the success branch both sides show success with the word of `0x1234`. -/
example : (Module.run oMake AssembleTraceCreateMir2.stage0 (makeCall 7) 7).map
      (fun r => ((observe (makeCall 7) r.2 r.1).success, (observe (makeCall 7) r.2 r.1).output)) =
    some (true, SolidCore.Solidity.Source.ABI.wordToBytesBE 32 0x1234) := by
  rw [(make_mir_obs agreeMake rfl (make_sel (by decide) rfl) (make_size (by decide) rfl)).1
    (by rw [sMake_addr]; decide), sMake_addr]

/-- `make_source_mir`'s premises hold together on the failure branch: the always-failing strategy and
`oc` on make(7). -/
example : (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf Trace.σFail) 3 factoryCore
      factoryCore.context State.empty selfAddress callerAddress 0
      ((makeCall 7).calldata.data.toList.map (·.toNat))).map
      (fun res => ((SolidCore.Refinement.Source.observe (makeCall 7) res).success,
        (SolidCore.Refinement.Source.observe (makeCall 7) res).output)) =
    (Module.run AssembleTraceCreateMir2.oc AssembleTraceCreateMir2.stage0 (makeCall 7) 7).map
      (fun r => ((observe (makeCall 7) r.2 r.1).success, (observe (makeCall 7) r.2 r.1).output)) :=
  make_source_mir Trace.σFail 0 factoryCore_find rfl rfl rfl rfl rfl (by decide)
    AssembleTraceCreateMir2.oc (makeCall 7) rfl rfl agreeFail

/-- On the failure branch both sides show failure with empty data. -/
example : (Module.run AssembleTraceCreateMir2.oc AssembleTraceCreateMir2.stage0 (makeCall 7) 7).map
      (fun r => ((observe (makeCall 7) r.2 r.1).success, (observe (makeCall 7) r.2 r.1).output)) =
    some (false, []) := by
  rw [(make_mir_obs agreeFail rfl (make_sel (by decide) rfl) (make_size (by decide) rfl)).2 sFail_addr,
    sFail_data]

end Examples

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.make_source_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_source_output

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.make_calldata_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms make_calldata_list

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.make_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_sel

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.make_size_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_size_eq

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.make_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_size

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.make_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_success

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.map_pair' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms map_pair

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.make_mir_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_mir_obs

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.agree_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms agree_lt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.make_source_mir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_source_mir

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.u256ToWord_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms u256ToWord_lt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.sMake_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sMake_addr

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.sFail_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sFail_addr

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.sFail_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sFail_data

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.agreeMake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms agreeMake

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateCompose.agreeFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms agreeFail

end SolidCore.Refinement.Solar.AssembleTraceCreateCompose
