import SolidCore.Refinement.Generic.TraceCreate
import SolidCore.Refinement.Generic.CallSourceRun

/-!
# The source run of `Factory.make` for a word salt

The fixture `Factory2.sol` (its source is in `AssembleTraceCreateFactory`'s module doc):
`function make(uint256 s) returns (address) { return address(new Child{salt: bytes32(s)}()); }`.
Type checking lowers its body to `createFnBody2 "Child" "s" true` (the parameter's cleanup
assignment `s := uint256(s)`, a skip, and the creation; `AssembleTraceCreateFactory.make2_shape`).

- `eval_cleanupAssign`: the cleanup assignment of a local holding a word leaves the runtime as it
  is (the premise `hpre` of `eval_createFnBody2`, with `rt1 = rt.pushScope`).
- `eval_createFnBody2_word`: so the body, from a runtime whose local holds the word `w`, sends one
  CREATE2 of the child with value 0 and salt `w` and ends with `createRes` of the answer.
- `foldAns_createFnBody2_word`: folded by `Trace.ansOf σ`, it ends with `createRes` of `σ`'s answer.
- `callCalldata_make2`: the dispatcher's call of `make(w)` (selector `0x516517ab`) on a contract
  whose selector finds a function of that shape finishes with that result
  (`finishCall` of `callBodyResult`).
- `callCalldata_make2_obs`: what the call shows: success with the created address as its ABI word
  when the answer's address is nonzero (and fits in 160 bits), else failure with the answer's
  return data in the starting state; `callCalldata_make2_created`, `_failed` and `_noChild` read
  it off the strategy's outcome.

The function's facts are premises (the kernel cannot run the type checker): the selector finds it,
its body is the shape, its one parameter is the `uint256` `s` with ABI cleanup `uint 256` and it has
one return, an `address`. For the fixture, `SourceUnit.toCoreContract?` gives exactly these
(selector 1365579691 = `0x516517ab`, params `[{ name := "s", ty := .uint256 }]`, cleanups
`[.uint 256]`, returns `[{ name := "_ret0", ty := .address }]`, not payable), checked by `#eval`
outside the kernel. The non-vacuity examples build such a contract (`factoryCore`).
-/

namespace SolidCore.Refinement.TraceCreate
open SolidCore.Refinement.Generic
open SolidCore.Solidity.Source SolidCore.Refinement EvmCompiler.Simulation

theorem frame_assign_same : ∀ (fr : Frame) (x : String) (v : Value),
    Frame.lookup? fr x = some v → Frame.assign? fr x v = some fr
  | [], _, _, h => by simp [Frame.lookup?] at h
  | (n, old) :: rest, x, v, h => by
    by_cases hn : n = x
    · subst hn
      simp only [Frame.lookup?, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [Frame.assign?]
    · simp only [Frame.lookup?, hn, ↓reduceIte] at h
      simp [Frame.assign?, hn, frame_assign_same rest x v h]

theorem frame_assign_none : ∀ (fr : Frame) (x : String) (v : Value),
    Frame.lookup? fr x = none → Frame.assign? fr x v = none
  | [], _, _, _ => rfl
  | (n, old) :: rest, x, v, h => by
    by_cases hn : n = x
    · subst hn
      simp [Frame.lookup?] at h
    · simp only [Frame.lookup?, hn, ↓reduceIte] at h
      simp [Frame.assign?, hn, frame_assign_none rest x v h]

theorem localEnv_assign_same : ∀ (L : LocalEnv) (x : String) (v : Value),
    LocalEnv.lookup? L x = some v → LocalEnv.assign? L x v = some L
  | [], _, _, h => by simp [LocalEnv.lookup?] at h
  | fr :: rest, x, v, h => by
    cases hf : Frame.lookup? fr x with
    | some v' =>
      simp only [LocalEnv.lookup?, hf, Option.some.injEq] at h
      subst h
      simp [LocalEnv.assign?, frame_assign_same fr x _ hf]
    | none =>
      simp only [LocalEnv.lookup?, hf] at h
      simp [LocalEnv.assign?, frame_assign_none fr x v hf, localEnv_assign_same rest x v h]

theorem assignLocal_same_word {rt : Runtime} {x : String} {w : Nat}
    (h : rt.lookupLocal? x = some (.word w)) : rt.assignLocal? x (.word w) = some rt := by
  have h' : LocalEnv.lookup? rt.locals x = some (.word w) := h
  simp [Runtime.assignLocal?, h, Value.coerceLike?, localEnv_assign_same _ _ _ h']

theorem ibind_pureS {α β : Type} (a : α) (f : α → SolI β) :
    Interaction.bind (pure a : SolI α) f = f a := rfl

theorem cleanup256_any (b : Bool) {w : Nat} (hw : w < wordSize) :
    uintCleanup? b 256 (.word w) = .ok (.word w) := by
  cases b
  · exact uintCleanup_256_unchecked w hw
  · exact uintCleanup_256 w hw

theorem eval_cleanupAssign (n : Nat) (tbl : FunctionTable) (ctx : Context) (rt : Runtime) (x : String)
    {w : Nat} (hw : w < wordSize) (hl : rt.lookupLocal? x = some (.word w)) :
    Stmt.eval (n + 2) tbl ctx rt (.assign (.var x) (.castOp .uintCleanup 256 (.var x))) =
      pure (.normal rt) := by
  have hmem : rt.lookupMemoryRef? x = none := by simp [Runtime.lookupMemoryRef?, hl]
  have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hl]
  have hres : LValue.resolveWithRuntime (.var x) ctx rt = .done (.ok (.local x, rt)) := by
    simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr,
      Expr.resolveLValueFuel, hbase, hl]
    rfl
  have heval : Expr.eval ctx rt (.castOp .uintCleanup 256 (.var x)) = .done (.ok (.word w, rt)) := by
    simp only [Expr.eval, Expr.orderFuel, Expr.evalFuel, hbase, hl, Runtime.derefMemoryValue, bind,
      liftM, monadLift, MonadLift.monadLift, SolI.ofExcept]
    simp only [ibind_doneK, ibind_pureS, cleanup256_any _ hw]
    rfl
  rw [Stmt.eval]
  simp only [LValue.wantsMemoryRefRhs, hmem, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, heval, caught_done_ok, bind_done_ok, hres, ResolvedLValue.write,
    assignLocal_same_word hl]

theorem lookup_pushScope (rt : Runtime) (x : String) :
    rt.pushScope.lookupLocal? x = rt.lookupLocal? x := by
  simp [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]

theorem eval_var_word (ctx : Context) (rt : Runtime) (x : String) {w : Nat}
    (hl : rt.lookupLocal? x = some (.word w)) :
    ∀ m, Expr.orderFuel (.var x) < m → Expr.evalFuel m ctx rt (.var x) = .done (.ok (.word w, rt)) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp [Expr.orderFuel] at hm; omega⟩
  have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hl]
  simp [Expr.evalFuel, hbase, hl, Runtime.derefMemoryValue]
  rfl

/-- **The word-salt body's run from a word local.** When the local `x` holds the word `w`, the
cleanup assignment `x := uint256(x)` leaves the runtime as it is, and the body of
`return address(new C{salt: bytes32(x)}())` sends one CREATE2 of the child with value 0 and salt `w`
from the sent world, ending with `createRes` of the answer, both scopes popped. -/
theorem eval_createFnBody2_word (f : Nat) (tbl : FunctionTable) (ctx : Context) (rt : Runtime)
    (name x : String) (b : Bool) {w : Word} (hw : w < wordSize)
    (hl : rt.lookupLocal? x = some (.word w)) :
    Stmt.eval (f + 3) tbl ctx rt (createFnBody2 name x b) =
      .request (.external (snapshotWorld ctx rt.state)
          (.create (buildCreateRequest ctx name [] 0 (some w))))
        (fun resp => .done (.ok (((createRes ctx rt.pushScope.pushScope name 0 (some w) resp).mapRuntime
          Runtime.popScope).mapRuntime Runtime.popScope))) :=
  eval_createFnBody2 f tbl ctx rt name x b (rt1 := rt.pushScope) hw
    (eval_cleanupAssign f tbl ctx rt.pushScope x hw (by rw [lookup_pushScope]; exact hl))
    (eval_var_word ctx rt.pushScope.pushScope x (by rw [lookup_pushScope, lookup_pushScope]; exact hl))

/-- The strategy's answer to the body's one creation, read as a creation response. -/
def createAns (σ : Trace.Strategy) (h : List Interaction.Exchange) (ctx : Context) (rt : Runtime)
    (name : String) (w : Word) : CreateResponse :=
  (σ (Trace.histOf h) (Trace.TReq.ofCreate (buildCreateRequest ctx name [] 0 (some w)))
    (snapshotWorld ctx rt.state)).toCreateResponse (snapshotWorld ctx rt.state)

/-- **The word-salt body folds by the strategy** into `createRes` of the strategy's answer to its
one creation, both scopes popped. -/
theorem foldAns_createFnBody2_word (σ : Trace.Strategy) (h : List Interaction.Exchange) (f : Nat)
    (tbl : FunctionTable) (ctx : Context) (rt : Runtime) (name x : String) (b : Bool) {w : Word}
    (hw : w < wordSize) (hl : rt.lookupLocal? x = some (.word w)) :
    foldAns (Trace.ansOf σ) h (Stmt.eval (f + 3) tbl ctx rt (createFnBody2 name x b)) =
      some (((createRes ctx rt.pushScope.pushScope name 0 (some w) (createAns σ h ctx rt name w)).mapRuntime
        Runtime.popScope).mapRuntime Runtime.popScope) := by
  rw [eval_createFnBody2_word f tbl ctx rt name x b hw hl]
  rfl

/-! ## The call of `make(uint256)` -/

/-- The calldata of a call of `make(w)`: the selector `0x516517ab`, then the word. -/
def makeCalldata (w : Nat) : List Nat :=
  (EthLib.Base.natToBytes 4 0x516517ab).map (·.toNat) ++ Dirty.argBytes [w]

/-- The context of a call of `make(w)` from `callerAddress` to `selfAddress`, with no value. -/
def makeCtx (core : Contract) (base : Context) (w : Nat) : Context :=
  ABI.Contract.callContextAtWithBase core base selfAddress callerAddress 0 (makeCalldata w)

/-- The runtime the body of `make(w)` starts in: the entry state (balance re-based, marked
mutated) and one frame binding the parameter `s` to the word and the return to its default. -/
def makeEntry (ctx : Context) (st0 : SolidCore.Solidity.Source.State) (w : Nat) (r : BindingDecl) :
    Runtime :=
  { state := { st0 with
      selfBalance := SolidCore.Solidity.Shared.addWord
        (SolidCore.Solidity.Shared.Account.balanceAt ctx.accountBalances ctx.self) ctx.value
      worldMutatedSinceAdoption := true }
    locals := [[("s", .word w), r.defaultBinding]] }

theorem makeEntry_lookup (ctx : Context) (st0 : SolidCore.Solidity.Source.State) (w : Nat)
    (r : BindingDecl) : (makeEntry ctx st0 w r).lookupLocal? "s" = some (.word w) := by
  simp [makeEntry, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]

/-- **The call of `make(w)` folds by the strategy.** For a function found by `make(uint256)`'s
selector whose lowered body is the word-salt creation of `Child`, whose one parameter is the
`uint256` `s` (ABI cleanup `uint 256`) and which has one return, the dispatcher's call on
`make(w)`'s calldata, answered by the strategy `σ`, finishes the call with the body's result:
`createRes` of `σ`'s answer to the body's one CREATE2 (value 0, salt `w`), both scopes popped. -/
theorem callCalldata_make2 (σ : Trace.Strategy) (f : Nat) {core : Contract} {base : Context}
    {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r])
    {w : Nat} (hw : w < 2 ^ 256) :
    Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0 selfAddress callerAddress 0
        (makeCalldata w) =
      finishCall core fn (some (fn.callBodyResult st0
        (((createRes (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r).pushScope.pushScope
            "Child" 0 (some w)
            (createAns σ [] (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r) "Child" w)).mapRuntime
          Runtime.popScope).mapRuntime Runtime.popScope))) := by
  have hwid : widthsOf fn.params fn.paramAbiCleanups = some [2 ^ 256 - 1] := by
    rw [hparams, hcl]
    simp [widthsOf, paramWidth, paramWidthT, tagOf]
  have hdec : ABI.decodeFunctionArgs? fn (Dirty.argBytes [w]) = .ok ([w].map .word) := by
    have := decode_args hwid [w] (by simp [hparams]) (by simpa using hw)
    have hc : argsClean [2 ^ 256 - 1] [w] = true := by simp [argsClean, argOk]; omega
    simpa only [hc, ↓reduceIte] using this
  unfold makeCalldata
  rw [callCalldata_finish _ (by decide) hfind hdec]
  have hacc : fn.acceptsValue (makeCtx core base w).value = true := by
    simp [makeCtx, ABI.Contract.callContextAtWithBase, SolidCore.Solidity.Shared.norm,
      FunctionDef.acceptsValue, wordEq]
  have hframe : fn.initialFrame? ([w].map .word) = some [("s", .word w), r.defaultBinding] := by
    simp [FunctionDef.initialFrame?, hparams, BindingDecl.bindArgs?, BindingDecl.bindArg?,
      Ty.coerceValue?, FunctionDef.returnDefaultBindings, hrets]
  have hcall : Source.callAns (Trace.ansOf σ) (f + 3) core.table (makeCtx core base w) fn st0 ([w].map .word) =
      foldAns (Trace.ansOf σ) [] (fn.callBodyResult st0 <$>
        Stmt.eval (f + 3) core.table (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r)
          (createFnBody2 "Child" "s" true)) := by
    simp only [Source.callAns, FunctionDef.call, FunctionDef.evalBodyEntry, hacc, hframe, ite_true,
      Option.map_some, Option.bind_some, hbody]
    rfl
  unfold makeCtx makeCalldata at hcall
  rw [hcall, eval_createFnBody2_word f _ _ _ "Child" "s" true hw (makeEntry_lookup _ st0 w r)]
  rfl

/-- The strategy's answer to the one creation of the call of `make(w)`. -/
def makeResp (σ : Trace.Strategy) (core : Contract) (base : Context) (st0 : SolidCore.Solidity.Source.State)
    (w : Nat) (r : BindingDecl) : CreateResponse :=
  createAns σ [] (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r) "Child" w

/-- The state a successful call of `make(w)` ends in: the entry state with the world the child left
adopted and the creation recorded. -/
def makeState (σ : Trace.Strategy) (core : Contract) (base : Context) (st0 : SolidCore.Solidity.Source.State)
    (w : Nat) (r : BindingDecl) : SolidCore.Solidity.Source.State :=
  ({ (makeEntry (makeCtx core base w) st0 w r).pushScope.pushScope with
      state := adoptWorld (makeResp σ core base st0 w r).postWorld (makeCtx core base w)
        (makeEntry (makeCtx core base w) st0 w r).state }.recordExternalInteraction
    (.contractCreation (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)))).state

theorem deref_word (rt : Runtime) (k a : Nat) :
    rt.derefMemoryValueWithFuel (k + 1) (.word a) = .ok (.word a) := by
  simp [Runtime.derefMemoryValueWithFuel]

theorem revert_raw_bytesC (core : Contract) (rd : ByteArray) :
    ABI.Contract.encodeRevertData? core (RevertData.fromRawBytes (byteArrayToBytes rd)).untagFixedBytes =
      some (byteArrayToBytes rd) := by
  unfold RevertData.fromRawBytes
  split
  · rename_i he
    simp only [beq_iff_eq, CallNode.normByte_bytes] at he
    simp only [RevertData.untagFixedBytes, ABI.Contract.encodeRevertData?, he]
  · simp only [RevertData.untagFixedBytes, ABI.Contract.encodeRevertData?, Option.some.injEq]
    exact CallNode.normByte_bytes rd

/-- **What the call of `make(w)` shows.** Under the premises of `callCalldata_make2` with the return an
`address`: when the strategy's answer to the one CREATE2 gives a nonzero address (which fits in 160
bits), the call succeeds with that address as its ABI word, in the state with the child's world
adopted; otherwise it fails with the answer's return data, in the state it started from. -/
theorem callCalldata_make2_obs (σ : Trace.Strategy) (f : Nat) {core : Contract} {base : Context}
    {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address)
    {w : Nat} (hw : w < 2 ^ 256) :
    ((decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).success = true →
      (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).address < 2 ^ 160 →
      Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0 selfAddress callerAddress 0
          (makeCalldata w) =
        some { success := true,
               output := ABI.encodeWord
                 (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).address,
               state := makeState σ core base st0 w r }) ∧
    ((decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).success = false →
      Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0 selfAddress callerAddress 0
          (makeCalldata w) =
        some { success := false,
               output := (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).output,
               state := st0 }) := by
  rw [callCalldata_make2 σ f hfind hbody hparams hcl hrets hw]
  refine ⟨fun hs ha => ?_, fun hs => ?_⟩
  · have hn := norm_lt (show (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0
      (some w)).address < wordSize from Nat.lt_trans ha (by decide))
    have ha' : (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).address <
        1461501637330902918203684832716283019655932542976 := ha
    unfold createRes
    rw [show createAns σ [] (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r) "Child" w =
      makeResp σ core base st0 w r from rfl]
    simp only [hs, ↓reduceIte, Result.mapRuntime]
    simp [FunctionDef.callBodyResult, FunctionDef.coerceReturnValues, coerceReturnBindings,
      coerceReturnBindings.coerce, hrets, hrty, Ty.coerceValue?, finishCall, ABI.encodeValues?,
      ABI.Ty.listAbiHeadWords?, ABI.encodeValuesAux?, ABI.encodeStaticValue?, ABI.addressFits,
      Value.untagFixedBytes, makeState, Runtime.derefMemoryValueDeep, deref_word, bind, Except.bind,
      ABI.Ty.abiHeadWords?, ABI.Ty.isDynamicAbi, ABI.Ty.staticAbiHeadWords?,
      Runtime.recordExternalInteraction, Runtime.popScope, Runtime.pushScope, hn, ha']
  · unfold createRes
    rw [show createAns σ [] (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r) "Child" w =
      makeResp σ core base st0 w r from rfl]
    simp only [hs, Bool.false_eq_true, ↓reduceIte, Result.mapRuntime, FunctionDef.callBodyResult,
      finishCall]
    simp only [decodeCreateResponse, revert_raw_bytesC, bind, Option.bind]

/-- The strategy's outcome for the one creation of the call of `make(w)`. -/
def makeOut (σ : Trace.Strategy) (core : Contract) (base : Context) (st0 : SolidCore.Solidity.Source.State)
    (w : Nat) (r : BindingDecl) : Trace.TOut :=
  σ (Trace.histOf []) (Trace.TReq.ofCreate (buildCreateRequest (makeCtx core base w) "Child" [] 0 (some w)))
    (snapshotWorld (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r).state)

theorem makeResp_eq (σ : Trace.Strategy) (core : Contract) (base : Context)
    (st0 : SolidCore.Solidity.Source.State) (w : Nat) (r : BindingDecl) :
    makeResp σ core base st0 w r = (makeOut σ core base st0 w r).toCreateResponse
      (snapshotWorld (makeCtx core base w) (makeEntry (makeCtx core base w) st0 w r).state) := rfl

/-- **A child that created the address `a`**: when the strategy's outcome for `make(w)`'s one
creation is a successful child run that created the nonzero address `a` (fitting in 160 bits),
the call succeeds with `a` as its ABI word. -/
theorem callCalldata_make2_created (σ : Trace.Strategy) (f : Nat) {core : Contract} {base : Context}
    {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address)
    {w : Nat} (hw : w < 2 ^ 256) {data : List Nat} {post : Trace.World'} {a : Nat}
    (ho : makeOut σ core base st0 w r = .child true data post (some a)) (ha0 : a ≠ 0) (ha : a < 2 ^ 160) :
    Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0 selfAddress callerAddress 0
        (makeCalldata w) =
      some { success := true, output := ABI.encodeWord a, state := makeState σ core base st0 w r } := by
  have hu : u256ToWord (wordToU256 a) = a := by
    show SolidCore.Solidity.Shared.norm a = a
    exact norm_lt (Nat.lt_trans ha (by decide : 2 ^ 160 < wordSize))
  have hd : (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).address = a := by
    rw [makeResp_eq, ho]
    simp [decodeCreateResponse, Trace.TOut.toCreateResponse, hu]
  have hs : (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).success = true := by
    rw [makeResp_eq, ho]
    simp [decodeCreateResponse, Trace.TOut.toCreateResponse, hu, ha0]
  have := (callCalldata_make2_obs σ f hfind hbody hparams hcl hrets hrty hw).1 hs (by rw [hd]; exact ha)
  rw [this, hd]

/-- **A failed child that created nothing**: when the strategy's outcome for `make(w)`'s one
creation is a failed child run with return data `data`, the call fails with that data, in the
state it started from. -/
theorem callCalldata_make2_failed (σ : Trace.Strategy) (f : Nat) {core : Contract} {base : Context}
    {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address)
    {w : Nat} (hw : w < 2 ^ 256) {data : List Nat} {post : Trace.World'}
    (ho : makeOut σ core base st0 w r = .child false data post none) :
    Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0 selfAddress callerAddress 0
        (makeCalldata w) =
      some { success := false, output := byteArrayToBytes (bytesToByteArray data), state := st0 } := by
  have h0 : u256ToWord (wordToU256 0) = 0 := by decide
  have hs : (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).success = false := by
    rw [makeResp_eq, ho]
    simp [decodeCreateResponse, Trace.TOut.toCreateResponse, h0]
  have hd : (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).output =
      byteArrayToBytes (bytesToByteArray data) := by
    rw [makeResp_eq, ho]
    simp [decodeCreateResponse, Trace.TOut.toCreateResponse]
  rw [(callCalldata_make2_obs σ f hfind hbody hparams hcl hrets hrty hw).2 hs, hd]

/-- **No child ran** (balance or depth): the call fails with empty return data, in the state it
started from. -/
theorem callCalldata_make2_noChild (σ : Trace.Strategy) (f : Nat) {core : Contract} {base : Context}
    {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address)
    {w : Nat} (hw : w < 2 ^ 256) {why : Trace.NoChild}
    (ho : makeOut σ core base st0 w r = .noChild why) :
    Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0 selfAddress callerAddress 0
        (makeCalldata w) =
      some { success := false, output := [], state := st0 } := by
  have h0 : u256ToWord (EvmYul.UInt256.ofNat 0) = 0 := by decide
  have hs : (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).success = false := by
    rw [makeResp_eq, ho]
    simp [decodeCreateResponse, Trace.TOut.toCreateResponse, h0]
  have hd : (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).output = [] := by
    rw [makeResp_eq, ho]
    simp [decodeCreateResponse, Trace.TOut.toCreateResponse, CallNode.byteArrayToBytes_eq]
  rw [(callCalldata_make2_obs σ f hfind hbody hparams hcl hrets hrty hw).2 hs, hd]

/-! ## Non-vacuity -/

/-- A runtime whose local `s` holds the word 5. -/
def rtS : Runtime := { state := State.empty, locals := [[("s", .word 5)]] }

theorem rtS_lookup : rtS.lookupLocal? "s" = some (.word 5) := by
  simp [rtS, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]

/-- `eval_cleanupAssign`'s premises hold together. -/
example : Stmt.eval 2 [] ({} : Contract).context rtS
    (.assign (.var "s") (.castOp .uintCleanup 256 (.var "s"))) = pure (.normal rtS) :=
  eval_cleanupAssign 0 [] _ rtS "s" (by decide) rtS_lookup

/-- `eval_createFnBody2_word`'s premises hold together. -/
example : Stmt.eval 3 [] ({} : Contract).context rtS (createFnBody2 "Child" "s" true) =
    .request (.external (snapshotWorld ({} : Contract).context rtS.state)
        (.create (buildCreateRequest ({} : Contract).context "Child" [] 0 (some 5))))
      (fun resp => .done (.ok (((createRes ({} : Contract).context rtS.pushScope.pushScope "Child" 0 (some 5)
        resp).mapRuntime Runtime.popScope).mapRuntime Runtime.popScope))) :=
  eval_createFnBody2_word 0 [] _ rtS "Child" "s" true (by decide) rtS_lookup

/-- `foldAns_createFnBody2_word`'s premises hold together, for the always-failing strategy. -/
example : foldAns (Trace.ansOf Trace.σFail) [] (Stmt.eval 3 [] ({} : Contract).context rtS
    (createFnBody2 "Child" "s" true)) =
      some (((createRes ({} : Contract).context rtS.pushScope.pushScope "Child" 0 (some 5)
        (createAns Trace.σFail [] ({} : Contract).context rtS "Child" 5)).mapRuntime
          Runtime.popScope).mapRuntime Runtime.popScope) :=
  foldAns_createFnBody2_word Trace.σFail [] 0 [] _ rtS "Child" "s" true (by decide) rtS_lookup

/-- `make(uint256)` as type checking gives it for the fixture (Factory2.sol): selector `0x516517ab`,
the `uint256` parameter `s` with cleanup `uint 256`, the `address` return `_ret0`, and the
word-salt body. -/
def makeFn : FunctionDef :=
  { name := "make", selector? := some 0x516517ab, params := [{ name := "s", ty := .uint256 }],
    paramAbiCleanups := [.uint 256], returns := [{ name := "_ret0", ty := .address }],
    body := createFnBody2 "Child" "s" true }

/-- The return binding of `makeFn`. -/
def makeRet : BindingDecl := { name := "_ret0", ty := .address }

/-- A contract whose one function is `makeFn`. -/
def factoryCore : Contract := { functions := [makeFn] }

theorem factoryCore_find : factoryCore.findFunctionBySelector? 0x516517ab = some makeFn := by
  simp [factoryCore, Contract.findFunctionBySelector?, makeFn, wordEq, SolidCore.Solidity.Shared.norm]

/-- A strategy whose every creation succeeds with the address `0x1234`. -/
def σMake : Trace.Strategy := fun _ _ sent => .child true [] sent (some 0x1234)

/-- `callCalldata_make2`, `callCalldata_make2_obs` and `callCalldata_make2_created`: every premise
holds at once for `factoryCore` and `σMake`, and the call shows the address `0x1234`. -/
example : Source.ABI.Oracle.callCalldata (Trace.ansOf σMake) 3 factoryCore factoryCore.context State.empty
      selfAddress callerAddress 0 (makeCalldata 7) =
    some { success := true
           output := ABI.encodeWord 0x1234
           state := makeState σMake factoryCore factoryCore.context State.empty 7 makeRet } :=
  callCalldata_make2_created σMake 0 factoryCore_find rfl rfl rfl rfl rfl (by decide) rfl (by decide) (by decide)

/-- The success branch of `callCalldata_make2_obs` is reachable: under `σMake` the decoded creation
succeeds with an address that fits in 160 bits. -/
example : (decodeCreateResponse (makeResp σMake factoryCore factoryCore.context State.empty 7
      { name := "_ret0", ty := .address }) "Child" [] 0 (some 7)).success = true ∧
    (decodeCreateResponse (makeResp σMake factoryCore factoryCore.context State.empty 7
      { name := "_ret0", ty := .address }) "Child" [] 0 (some 7)).address < 2 ^ 160 := by
  have hu : u256ToWord (wordToU256 0x1234) = 0x1234 := by decide
  simp [makeResp, createAns, σMake, Trace.TOut.toCreateResponse, decodeCreateResponse, hu]

/-- `callCalldata_make2_failed`'s premises hold together: the always-failing strategy reverts
`make(7)` with empty return data. -/
example : Source.ABI.Oracle.callCalldata (Trace.ansOf Trace.σFail) 3 factoryCore factoryCore.context
      State.empty selfAddress callerAddress 0 (makeCalldata 7) =
    some { success := false, output := byteArrayToBytes (bytesToByteArray []), state := State.empty } :=
  callCalldata_make2_failed Trace.σFail 0 factoryCore_find rfl rfl rfl rfl rfl (by decide) rfl

/-- `callCalldata_make2_noChild`'s premises hold together. -/
example : Source.ABI.Oracle.callCalldata (Trace.ansOf (fun _ _ _ => .noChild .depth)) 3 factoryCore
      factoryCore.context State.empty selfAddress callerAddress 0 (makeCalldata 7) =
    some { success := false, output := [], state := State.empty } :=
  callCalldata_make2_noChild _ 0 factoryCore_find rfl rfl rfl rfl rfl (by decide) rfl

/-- info: 'SolidCore.Refinement.TraceCreate.eval_cleanupAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_cleanupAssign

/-- info: 'SolidCore.Refinement.TraceCreate.eval_createFnBody2_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_createFnBody2_word

/-- info: 'SolidCore.Refinement.TraceCreate.foldAns_createFnBody2_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms foldAns_createFnBody2_word

/-- info: 'SolidCore.Refinement.TraceCreate.callCalldata_make2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callCalldata_make2

/-- info: 'SolidCore.Refinement.TraceCreate.callCalldata_make2_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callCalldata_make2_obs

/-- info: 'SolidCore.Refinement.TraceCreate.callCalldata_make2_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callCalldata_make2_created

/-- info: 'SolidCore.Refinement.TraceCreate.callCalldata_make2_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callCalldata_make2_failed

/-- info: 'SolidCore.Refinement.TraceCreate.callCalldata_make2_noChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callCalldata_make2_noChild

/-- info: 'SolidCore.Refinement.TraceCreate.frame_assign_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms frame_assign_same

/-- info: 'SolidCore.Refinement.TraceCreate.frame_assign_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms frame_assign_none

/-- info: 'SolidCore.Refinement.TraceCreate.localEnv_assign_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms localEnv_assign_same

/-- info: 'SolidCore.Refinement.TraceCreate.assignLocal_same_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assignLocal_same_word

/-- info: 'SolidCore.Refinement.TraceCreate.cleanup256_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cleanup256_any

/-- info: 'SolidCore.Refinement.TraceCreate.ibind_pureS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ibind_pureS

/-- info: 'SolidCore.Refinement.TraceCreate.lookup_pushScope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lookup_pushScope

/-- info: 'SolidCore.Refinement.TraceCreate.eval_var_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_var_word

/-- info: 'SolidCore.Refinement.TraceCreate.makeEntry_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms makeEntry_lookup

/-- info: 'SolidCore.Refinement.TraceCreate.deref_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deref_word

/-- info: 'SolidCore.Refinement.TraceCreate.revert_raw_bytesC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revert_raw_bytesC

/-- info: 'SolidCore.Refinement.TraceCreate.makeResp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms makeResp_eq

/-- info: 'SolidCore.Refinement.TraceCreate.rtS_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rtS_lookup

/-- info: 'SolidCore.Refinement.TraceCreate.factoryCore_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms factoryCore_find

end SolidCore.Refinement.TraceCreate
