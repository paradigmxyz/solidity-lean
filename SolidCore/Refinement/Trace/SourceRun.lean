import SolidCore.Refinement.Generic.TraceEraseRun
import SolidCore.Refinement.Trace.World
import SolidCore.Refinement.Generic.StageIn
import SolidCore.Refinement.Wide.Refines

/-!
# Call traces: the source under a lawful strategy (slice 1)

`Generic.source_callT` runs SolidCore's dispatcher under any answerer that answers every call with
data that fits. The answerer of a strategy (`ansOf σ`) answers every call (`ansOf_all`), and a
lawful strategy's answers fit (`ansOf_fit`, from the reply law on sizes), so the dispatcher runs a
call of a slice-1 function as its trace tree under every lawful strategy (`source_callS`).
-/

namespace SolidCore.Refinement.Trace

open SolidCore.Solidity SolidCore.Solidity.Source EvmCompiler.Simulation SolidCore.Refinement
  SolidCore.Refinement.Generic SolidCore.Refinement.Evm

theorem bytesToByteArray_size (bs : List SolidCore.Solidity.Byte) : (bytesToByteArray bs).size = bs.length := by
  simp [bytesToByteArray, ByteArray.size]

/-- The answerer of a strategy answers every external call. -/
theorem ansOf_all (σ : Strategy) : ∀ h w q, (ansOf σ h (.external w (.call q))).isSome := by
  intro h w q
  rfl

/-- **A lawful strategy's answers fit**: their return data has fewer than `2 ^ 256` bytes. -/
theorem ansOf_fit {code : List SolidCore.Solidity.Byte} {σ : Strategy} (hL : Lawful code σ) :
    ∀ h w q (resp : CallResponse), ansOf σ h (.external w (.call q)) = some resp →
      resp.returnData.size < 2 ^ 256 := by
  intro h w q resp he
  have he' : TOut.toResponse w (σ (histOf h) (TReq.ofCall q) w) = resp := Option.some.inj he
  rw [← he']
  have hr := hL (histOf h) (TReq.ofCall q) w (TReq.ofCall_not_create q)
  cases hσ : σ (histOf h) (TReq.ofCall q) w with
  | noChild _ => simp [TOut.toResponse]
  | child ok data post created =>
    rw [hσ] at hr
    simp only [TOut.toResponse, bytesToByteArray_size]
    exact hr.1

/-- **SolidCore's dispatcher runs a call of a function of slice 1 as its trace tree under every
lawful strategy**, with the run's own answers as the trace tree's callee. -/
theorem source_callS {code : List SolidCore.Solidity.Byte} {σS : Strategy} (hL : Lawful code σS)
    {fuel : Nat} {c : TypeCheck.CheckedContract} {base : SolidCore.Solidity.Source.Context}
    (hnd : base.selfDispatch? = none) {st0 : SolidCore.Solidity.Source.State} {σ : List (Nat × Nat)}
    (hstore : ∀ k, (st0.storage[k % 2 ^ 256]?).getD 0 = slotValue σ k) (hev : st0.events = [])
    (hwf : StorageMap.WF st0.storage) {sel : Nat} (hsel : sel < 2 ^ 32) {fn : FunctionDef}
    (hfind : c.core.findFunctionBySelector? sel = some fn) {ws : List Nat}
    (hw : widthsOf fn.params fn.paramAbiCleanups = some ws) (hret : fn.returns.all wordBinding = true)
    {b : TBr} {T' : TTree}
    (hb : eraseStmtT { envOf c.core with facts := argFacts ws 0 } fuel ⟨true, fn.params.length⟩ fn.body
      (initState fn) = some b)
    (hT : b.toTree fn (argFacts ws 0) = some T')
    (args : List Nat) (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (hclean : argsClean ws args = true) (call : Call) (hcs : call.storage = σ) :
    ∃ rs, Option.map (Source.observe call)
        (Source.ABI.Oracle.callCalldata (ansOf σS) fuel c.core base st0 selfAddress callerAddress 0
          ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args)) =
      some (rollback ⟨args, slotValue σ, solHash, callerWord⟩
        (TTree.eval (calleeOf rs) [] ⟨args, slotValue σ, solHash, callerWord⟩ T')).obs :=
  source_callT (ansOf σS) (ansOf_all σS) (ansOf_fit hL) hnd hstore hev hwf hsel hfind hw hret hb hT args
    hlen hargs hclean call hcs

/-- info: 'SolidCore.Refinement.Trace.source_callS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_callS

/-! ## The source runner -/

/-- The context of a call from the initial world `w`: the deployed context with `w`'s account code
and the contract's opening balance. -/
def ctxS (w : W0) (c : TypeCheck.CheckedContract) : SolidCore.Solidity.Source.Context :=
  { Wide.ctxOf c with accountCodes := w.codes, accountBalances := [(selfAddress, w.balance)] }

/-- `Source.runS` of a call from the storage `σ`, once the constructor's result is known (as
`StageIn.runIn_eq_at`). -/
theorem runS_eq_at (w : W0) (σS : Strategy) {fuel : Nat} {c : TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) (sel : Nat)
    (ws : List EthLib.Base.U256) (σ : List (Nat × Nat)) :
    Source.runS w σS fuel c (Wide.callAt sel ws σ) =
      Option.map (SolidCore.Refinement.Source.observe (Wide.callAt sel ws σ))
        (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (ansOf σS) fuel c.core (ctxS w c)
          { d with storage := σ.foldl (fun acc kv => StorageMap.insertLoop acc kv.1 kv.2) d.storage,
                   selfNonce := w.nonce }
          selfAddress callerAddress 0
          ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes (ws.map (·.toNat)))) := by
  obtain ⟨vs, hc⟩ := hd.cons
  simp only [Source.runS, Source.resultS?, show (Wide.callAt sel ws σ).callvalue = 0 from rfl,
    show (Wide.callAt sel ws σ).storage = σ from rfl,
    show (Wide.callAt sel ws σ).calldata = Abi.calldata sel (ws.map (·.toNat)) from rfl]
  rw [show ({ c.core.context with sender := callerAddress, self := selfAddress, value := 0 } :
    SolidCore.Solidity.Source.Context) = Wide.ctxOf c from rfl, hc]
  simp only [Dirty.bytes_calldata]
  rfl

/-- **The source runner runs a call of a function of slice 1 as its trace tree under every lawful
strategy**: from the storage `σ` (covering the constructor's, whose entries are words), with no
self-dispatch hook, on clean argument words. -/
theorem source_runS {code : List SolidCore.Solidity.Byte} {σS : Strategy} (hL : Lawful code σS)
    {fuel : Nat} {c : TypeCheck.CheckedContract} {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)}
    (hd : Wide.DeployedAt fuel c d s) (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256)
    (hnd : NoSelfDispatch c = true) {sel : Nat} (hsel : sel < 2 ^ 32) {fn : FunctionDef}
    (hfind : c.core.findFunctionBySelector? sel = some fn) {ws : List Nat}
    (hw : widthsOf fn.params fn.paramAbiCleanups = some ws) (hret : fn.returns.all wordBinding = true)
    {b : TBr} {T' : TTree}
    (hb : eraseStmtT { envOf c.core with facts := argFacts ws 0 } fuel ⟨true, fn.params.length⟩ fn.body
      (initState fn) = some b)
    (hT : b.toTree fn (argFacts ws 0) = some T')
    (args : List Nat) (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (hclean : argsClean ws args = true) (σ : List (Nat × Nat)) (hcov : Covers s σ) (w : W0) :
    ∃ rs, Source.runS w σS fuel c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
      some (rollback ⟨args, slotValue σ, solHash, callerWord⟩
        (TTree.eval (calleeOf rs) [] ⟨args, slotValue σ, solHash, callerWord⟩ T')).obs := by
  rw [Wide.callAt_of_args sel args hargs σ, runS_eq_at w σS hd, Wide.map_ofNat_toNat args hargs]
  have hwfd : StorageMap.WF d.storage := by
    intro p hp
    rw [hd.storage] at hp
    exact ⟨Nat.mod_eq_of_lt (hsw p hp).1, Nat.mod_eq_of_lt (hsw p hp).2⟩
  have hnd' : (ctxS w c).selfDispatch? = none := Option.isNone_iff_eq_none.mp hnd
  exact source_callS (σ := σ)
    (st0 := { d with storage := σ.foldl (fun acc kv => StorageMap.insertLoop acc kv.1 kv.2) d.storage,
                     selfNonce := w.nonce })
    hL hnd' (getD_storage_cover hd hcov) hd.events (CallNode.wf_foldl σ _ hwfd) hsel hfind
    hw hret hb hT args hlen hargs hclean _ rfl

/-- info: 'SolidCore.Refinement.Trace.source_runS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_runS

theorem source_runS_pos {code : List SolidCore.Solidity.Byte} {σS : Strategy} (hL : Lawful code σS)
    {fuel : Nat} {c : TypeCheck.CheckedContract} {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)}
    (hd : Wide.DeployedAt fuel c d s) (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256)
    (hnd : NoSelfDispatch c = true) {sel : Nat} (hsel : sel < 2 ^ 32) {fn : FunctionDef}
    (hfind : c.core.findFunctionBySelector? sel = some fn) {ws : List Nat}
    (hw : widthsOf fn.params fn.paramAbiCleanups = some ws) (hret : fn.returns.all wordBinding = true)
    {b : TBr} {T' : TTree}
    (hb : eraseStmtT { envOf c.core with facts := argFacts ws 0 } fuel ⟨true, fn.params.length⟩ fn.body
      (initState fn) = some b)
    (hT : b.toTree fn (argFacts ws 0) = some T')
    (args : List Nat) (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (hclean : argsClean ws args = true) (σ : List (Nat × Nat)) (hcov : Covers s σ) (w : W0)
    (bA : Nat → TAns)
    (hbA : ∀ h wo q (resp : CallResponse), q.kind = .call → ansOf σS h (.external wo (.call q)) = some resp →
      tAgree (toTAns resp) (bA (callAnswers h).length)) :
    Source.runS w σS fuel c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
      some (rollback ⟨args, slotValue σ, solHash, callerWord⟩
        (TTree.eval (fun th _ _ => bA th.length) [] ⟨args, slotValue σ, solHash, callerWord⟩ T')).obs := by
  rw [Wide.callAt_of_args sel args hargs σ, runS_eq_at w σS hd, Wide.map_ofNat_toNat args hargs]
  have hwfd : StorageMap.WF d.storage := by
    intro p hp
    rw [hd.storage] at hp
    exact ⟨Nat.mod_eq_of_lt (hsw p hp).1, Nat.mod_eq_of_lt (hsw p hp).2⟩
  have hnd' : (ctxS w c).selfDispatch? = none := Option.isNone_iff_eq_none.mp hnd
  exact source_callT_pos (σ := σ) (ansOf σS) (ansOf_all σS) (ansOf_fit hL) bA hbA
    (st0 := { d with storage := σ.foldl (fun acc kv => StorageMap.insertLoop acc kv.1 kv.2) d.storage,
                     selfNonce := w.nonce })
    hnd' (getD_storage_cover hd hcov) hd.events (CallNode.wf_foldl σ _ hwfd) hsel hfind
    hw hret hb hT args hlen hargs hclean _ rfl


/-- info: 'SolidCore.Refinement.Trace.source_runS_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_runS_pos

end SolidCore.Refinement.Trace
