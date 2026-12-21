import SolidCore.Refinement.Generic.CallSource
import SolidCore.Refinement.Generic.Event
import SolidCore.Refinement.Trace.Create

/-!
# SolidCore's creation statement

On the call-trace base, Trace.ansOf answers the request it asks from the strategy
(TReq.ofCreate, TOut.toCreateResponse).

`eval_createStmt`: the creation statement of the fragment, `return new C{value: v, salt: s}()`
with no constructor arguments (`Stmt.returnValues` of one `Expr.contractCreate` whose arguments
are `abi.encode()`), whose value and salt evaluate to words without a request and without
changing the runtime, evaluates to one request node: the creation of the sent world
(`snapshotWorld`) by `buildCreateRequest`, of the child's name and no arguments, continued by
`createResult`: a creation that answers an address other than 0 returns that address with the
adopted world (the interaction recorded); one that answers 0 reverts with the answer's return
data (Solidity's `new` bubbles the child's revert).

`decode_creationInitCode`: the init code a source creation names decodes back to the child's name
and its constructor's argument bytes, which is how `kidInit` reads it through the children table.
-/

namespace SolidCore.Refinement.TraceCreate
open SolidCore.Refinement.Generic
open SolidCore.Solidity.Source SolidCore.Refinement EvmCompiler.Simulation

theorem ibind_doneK {ε α β : Type} (a : α) (f : α → Interaction ε β) :
    (Interaction.done (Except.ok a)).bind f = f a := rfl

/-- What a creation expression continues with once the creation answered: the created address
as a word, with the adopted world and the creation recorded, or a revert with the answer's
return data when the creation failed (address 0). -/
def createTail (ctx : Context) (rt : Runtime) (name : String) (args : List Byte) (value : Word)
    (salt? : Option Word) (resp : CreateResponse) : SolI (Value × Runtime) :=
  if (decodeCreateResponse resp name args value salt?).success then
    .done (.ok (.word (decodeCreateResponse resp name args value salt?).address,
      { rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
        (.contractCreation (decodeCreateResponse resp name args value salt?))))
  else .done (.error (.revert (RevertData.fromRawBytes (decodeCreateResponse resp name args value salt?).output)))

/-- The creation expression of a child with no salt (`CREATE`), whose value and arguments
evaluate without a request and without changing the runtime, asks one creation of the sent
world. -/
theorem eval_create_none (n : Nat) (ctx : Context) (rt : Runtime) (name : String) (a v : Expr) (b : Bool)
    {vv av : Value} {value : Word} {bytes : List Byte}
    (hv : Expr.evalFuel n ctx rt v = .done (.ok (vv, rt))) (hvw : vv.expectWord = .ok value)
    (ha : Expr.evalFuel n ctx rt a = .done (.ok (av, rt))) (hab : av.asBytes? = some bytes) :
    Expr.evalFuel (n + 1) ctx rt (.contractCreate name a v none b) =
      .request (.external (snapshotWorld ctx rt.state) (.create (buildCreateRequest ctx name bytes value none)))
        (fun resp => createTail ctx rt name bytes value none resp) := by
  rw [Expr.evalFuel]
  simp only [hv, hvw, ha, hab, CallNode.ipure_bind, ibind_doneK, bind, pure, liftM, monadLift,
    MonadLift.monadLift, SolI.ofExcept, emitContractCreation]
  rfl

/-- The creation expression of a child with a salt (`CREATE2`), whose value, salt and arguments
evaluate without a request and without changing the runtime, asks one creation of the sent
world, in either order of the value and the salt. -/
theorem eval_create_some (n : Nat) (ctx : Context) (rt : Runtime) (name : String) (a v s : Expr) (b : Bool)
    {vv av sv : Value} {value salt : Word} {bytes : List Byte}
    (hv : Expr.evalFuel n ctx rt v = .done (.ok (vv, rt))) (hvw : vv.expectWord = .ok value)
    (hs : Expr.evalFuel n ctx rt s = .done (.ok (sv, rt))) (hsw : sv.expectWord = .ok salt)
    (ha : Expr.evalFuel n ctx rt a = .done (.ok (av, rt))) (hab : av.asBytes? = some bytes) :
    Expr.evalFuel (n + 1) ctx rt (.contractCreate name a v (some s) b) =
      .request (.external (snapshotWorld ctx rt.state) (.create (buildCreateRequest ctx name bytes value (some salt))))
        (fun resp => createTail ctx rt name bytes value (some salt) resp) := by
  rw [Expr.evalFuel]
  cases b <;>
  simp only [hv, hvw, hs, hsw, ha, hab, CallNode.ipure_bind, ibind_doneK, bind, pure, liftM, monadLift,
    MonadLift.monadLift, SolI.ofExcept, emitContractCreation, ite_true, ite_false, Bool.false_eq_true] <;>
  rfl

/-- `abi.encode()` evaluates to no bytes, changing nothing. -/
theorem eval_encode_nil (ctx : Context) (rt : Runtime) (m : Nat) (hm : 2 ≤ m) :
    Expr.evalFuel m ctx rt (.encode .plain none [] [] []) = .done (.ok (.bytes [], rt)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [Expr.evalFuel]
  simp [Expr.evalListFuel, Runtime.materializeForValueUseList, bind, pure, liftM, monadLift,
    MonadLift.monadLift, SolI.ofExcept, CallNode.ipure_bind, abiEncodeValues?,
    Ty.listAbiHeadWords?, abiEncodeValuesAux?]
  rfl

theorem length_wordToBytesBE : ∀ (k a : Nat), (wordToBytesBE k a).length = k
  | 0, _ => rfl
  | k + 1, a => by simp [wordToBytesBE, length_wordToBytesBE k]

/-- `bytes32(w)` of a word is the word, as a `bytes32`. -/
theorem fixedBytesCast_word {w : Nat} (hw : w < wordSize) :
    fixedBytesCast? 32 32 (SolidCore.Solidity.Shared.norm w) = .ok (.fixedBytes 32 w) := by
  rw [norm_lt hw]
  have hp : bytesPrefixRightPadded 32 (wordToBytesBE 32 w) = wordToBytesBE 32 w := by
    simp [bytesPrefixRightPadded, normByte_wordToBytesBE, length_wordToBytesBE]
  simp only [fixedBytesCast?, hp]
  rw [show (32 : Nat) = wordBytes from rfl, bytesToWord_wordToBytes hw]
  rfl

/-- `bytes32(e)` of an expression that evaluates to a word, changing nothing, evaluates to the
word as a `bytes32`, changing nothing. -/
theorem eval_salt (ctx : Context) (rt : Runtime) (e : Expr) {w : Nat} (hw : w < wordSize)
    (he : ∀ m, Expr.orderFuel e < m → Expr.evalFuel m ctx rt e = .done (.ok (.word w, rt))) :
    ∀ m, Expr.orderFuel (.castOp (.fixedBytes 32) 32 e) < m →
      Expr.evalFuel m ctx rt (.castOp (.fixedBytes 32) 32 e) = .done (.ok (.fixedBytes 32 w, rt)) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : Expr.orderFuel e < k := by simp only [Expr.orderFuel] at hm; omega
  rw [Expr.evalFuel]
  simp only [he k hk, ibind_doneK, bind, pure, Value.expectWord, SolI.ofExcept, liftM, monadLift,
    MonadLift.monadLift, fixedBytesCast_word hw]
  rfl

/-- How a creation statement ends once the creation answered: a return of the created address,
with the adopted world and the creation recorded, or, when the creation failed (address 0), a
revert with the answer's return data. -/
def createResult (ctx : Context) (rt : Runtime) (name : String) (value : Word) (salt? : Option Word)
    (resp : CreateResponse) : SolI Result :=
  if (decodeCreateResponse resp name [] value salt?).success then
    .done (.ok (.returned
      ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
        (.contractCreation (decodeCreateResponse resp name [] value salt?)))
      [.word (decodeCreateResponse resp name [] value salt?).address]))
  else .done (.ok (.reverted rt (RevertData.fromRawBytes (decodeCreateResponse resp name [] value salt?).output)))

/-- The salt expression of a creation evaluates to the salt word: none for none, and for a salt
expression a `bytes32` of the word, changing nothing, with enough fuel. -/
def SaltEval (ctx : Context) (rt : Runtime) : Option Expr → Option Word → Prop
  | none, none => True
  | some e, some w => w < wordSize ∧
    ∀ m, Expr.orderFuel e < m → Expr.evalFuel m ctx rt e = .done (.ok (.fixedBytes 32 w, rt))
  | _, _ => False

theorem evalReturnListFuel_nil (k : Nat) (ctx : Context) (rt : Runtime) :
    Expr.evalReturnListFuel (k + 1) ctx rt [] = .done (.ok ([], rt)) := by
  rw [Expr.evalReturnListFuel]
  rfl

theorem caught_request {α : Type} (q : Query) (k : Answer q → SolI α) :
    SolI.caught (.request q k) = .request q (fun a => SolI.caught (k a)) := rfl

/-- **The creation statement**: `return new C{value: v, salt: s}()` with no constructor
arguments, whose value and salt evaluate to words without changing the runtime, asks the
creation of the child of the sent world, and ends as `createResult` says. -/
theorem eval_createStmt (f : Nat) (tbl : FunctionTable) (ctx : Context) (rt : Runtime) (name : String)
    (valE : Expr) (saltE? : Option Expr) (b : Bool) {value : Word} {salt? : Option Word}
    (hvl : value < wordSize)
    (hv : ∀ m, Expr.orderFuel valE < m → Expr.evalFuel m ctx rt valE = .done (.ok (.word value, rt)))
    (hs : SaltEval ctx rt saltE? salt?) :
    Stmt.eval (f + 1) tbl ctx rt
        (.returnValues [.contractCreate name (.encode .plain none [] [] []) valE saltE? b]) =
      .request (.external (snapshotWorld ctx rt.state) (.create (buildCreateRequest ctx name [] value salt?)))
        (fun resp => createResult ctx rt name value salt? resp) := by
  have hvw : (Value.word value).expectWord = .ok value := by
    simp [Value.expectWord, norm_lt hvl]
  have hab : (Value.bytes []).asBytes? = some [] := rfl
  have hexpr : Expr.evalFuel (Expr.orderFuel
        (.contractCreate name (.encode .plain none [] [] []) valE saltE? b) + 1) ctx rt
        (.contractCreate name (.encode .plain none [] [] []) valE saltE? b) =
      .request (.external (snapshotWorld ctx rt.state) (.create (buildCreateRequest ctx name [] value salt?)))
        (fun resp => createTail ctx rt name [] value salt? resp) := by
    cases saltE? with
    | none =>
      cases salt? with
      | some _ => exact absurd hs (by simp [SaltEval])
      | none =>
        exact eval_create_none _ ctx rt name _ valE b (hv _ (by simp [Expr.orderFuel]; omega)) hvw
          (eval_encode_nil ctx rt _ (by simp [Expr.orderFuel, Expr.listEvalFuel]; omega)) hab
    | some s =>
      cases salt? with
      | none => exact absurd hs (by simp [SaltEval])
      | some w =>
        obtain ⟨hw, hse⟩ := hs
        have hsw : (Value.fixedBytes 32 w).expectWord = .ok w := by
          simp [Value.expectWord, norm_lt hw]
        exact eval_create_some _ ctx rt name _ valE s b (hv _ (by simp [Expr.orderFuel]; omega)) hvw
          (hse _ (by simp [Expr.orderFuel]; omega)) hsw
          (eval_encode_nil ctx rt _ (by simp [Expr.orderFuel, Expr.listEvalFuel]; omega)) hab
  rw [Stmt.eval]
  simp only [Expr.evalReturnList, Expr.listEvalFuel]
  rw [Expr.evalReturnListFuel]
  simp only [Expr.evalReturnValue, Expr.eval, hexpr, CallNode.bind_request, caught_request]
  congr 1
  funext resp
  unfold createTail createResult
  split
  · simp only [bind, ibind_doneK, evalReturnListFuel_nil]
    rfl
  · rfl

theorem bytes_roundtrip (l : List Nat) (h : ∀ x ∈ l, x < 256) : byteArrayToBytes (bytesToByteArray l) = l := by
  simp only [byteArrayToBytes, CallNode.toList_eq_data, bytesToByteArray, List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  simp [Nat.mod_eq_of_lt (h x hx)]

theorem bytesToByteArray_utf8 (s : String) : bytesToByteArray (s.toUTF8.toList.map UInt8.toNat) = s.toUTF8 := by
  simp only [bytesToByteArray, List.map_map, CallNode.toList_eq_data]
  have : (UInt8.ofNat ∘ UInt8.toNat) = id := by funext x; simp
  rw [this, List.map_id]

theorem wordToBytesBE_lt : ∀ (k a : Nat), ∀ x ∈ wordToBytesBE k a, x < 256
  | 0, _ => by simp [wordToBytesBE]
  | k + 1, a => by
    intro x hx
    simp only [wordToBytesBE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl
    · exact wordToBytesBE_lt k _ x hx
    · simp only [normByte, SolidCore.Solidity.Shared.Account.byte]; exact Nat.mod_lt _ (by decide)

theorem map_normByte_lt (l : List Nat) (h : ∀ x ∈ l, x < 256) : l.map normByte = l := by
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  simp [normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_eq_of_lt (h x hx)]

/-- **The init code a source creation names decodes back** to the child's name and the
constructor's argument bytes, for a name of fewer than `2 ^ 256` bytes. -/
theorem decode_creationInitCode (name : String) (args : List Byte) (hargs : ∀ x ∈ args, x < 256)
    (hsz : name.toUTF8.size < 2 ^ 256) :
    decodeCreationInitCode? (creationInitCode name args) = some (name, args) := by
  have hnb : ∀ x ∈ name.toUTF8.toList.map UInt8.toNat, x < 256 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    exact b.toNat_lt
  have hlen : (name.toUTF8.toList.map UInt8.toNat).length = name.toUTF8.size := by
    rw [List.length_map, CallNode.toList_eq_data, Array.length_toList]
    rfl
  have hall : ∀ x ∈ wordToBytesBE 32 (name.toUTF8.toList.map UInt8.toNat).length ++
      name.toUTF8.toList.map UInt8.toNat ++ args, x < 256 := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact wordToBytesBE_lt _ _ x hx
    · exact hnb x hx
    · exact hargs x hx
  unfold decodeCreationInitCode? creationInitCode
  simp only [bytes_roundtrip _ hall]
  have hw32 := length_wordToBytesBE 32 (name.toUTF8.toList.map UInt8.toNat).length
  have h1 : readBytes? (wordToBytesBE 32 (name.toUTF8.toList.map UInt8.toNat).length ++
      name.toUTF8.toList.map UInt8.toNat ++ args) 0 32 =
      some (wordToBytesBE 32 (name.toUTF8.toList.map UInt8.toNat).length) := by
    simp only [readBytes?, List.drop_zero, List.length_append, hw32]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), List.append_assoc, List.take_left' hw32,
      map_normByte_lt _ (wordToBytesBE_lt _ _)]
  have h2 : bytesToWordBE (wordToBytesBE 32 (name.toUTF8.toList.map UInt8.toNat).length) =
      (name.toUTF8.toList.map UInt8.toNat).length := by
    rw [show (32 : Nat) = wordBytes from rfl, bytesToWord_wordToBytes (by rw [hlen]; exact hsz)]
  have h3 : readBytes? (wordToBytesBE 32 (name.toUTF8.toList.map UInt8.toNat).length ++
      name.toUTF8.toList.map UInt8.toNat ++ args) 32 (name.toUTF8.toList.map UInt8.toNat).length =
      some (name.toUTF8.toList.map UInt8.toNat) := by
    simp only [readBytes?, List.append_assoc]
    rw [List.drop_left' hw32, ite_eq_left_of_eq_true _ _ (eq_true (by simp)), List.take_left' rfl, map_normByte_lt _ hnb]
  have h4 : (wordToBytesBE 32 (name.toUTF8.toList.map UInt8.toNat).length ++
      name.toUTF8.toList.map UInt8.toNat ++ args).drop (32 + (name.toUTF8.toList.map UInt8.toNat).length) = args := by
    rw [List.append_assoc, ← List.drop_drop, List.drop_left' hw32, List.drop_left' rfl]
  have h5 : String.fromUTF8? name.toUTF8 = some name := by
    have h : name.toUTF8.IsValidUTF8 := name.isValidUTF8
    simp only [String.fromUTF8?, h, dite_true]
    rfl
  simp only [h1, h2, h3, h4, bytesToByteArray_utf8, h5]

/-! ## The creation under a strategy -/

/-- **A creation request folds by the strategy.** Folding the request node of a creation with
`Trace.ansOf σ` answers it with the strategy's outcome for `TReq.ofCreate req` from the sent world,
read as a creation response. -/
theorem foldAns_create {α : Type} (σ : Trace.Strategy) (h : List Interaction.Exchange)
    (world : Trace.World') (req : CreateRequest) (k : CreateResponse → SolI α) :
    foldAns (Trace.ansOf σ) h (.request (.external world (.create req)) k) =
      foldAns (Trace.ansOf σ)
        (h ++ [⟨.external world (.create req),
          (σ (Trace.histOf h) (Trace.TReq.ofCreate req) world).toCreateResponse world⟩])
        (k ((σ (Trace.histOf h) (Trace.TReq.ofCreate req) world).toCreateResponse world)) := rfl

/-- A creation that ran no child reverts the statement with empty return data. -/
theorem createTail_noChild (ctx : Context) (rt : Runtime) (name : String) (args : List Byte)
    (value : Word) (salt? : Option Word) (sent : Trace.World') (why : Trace.NoChild) :
    createTail ctx rt name args value salt? ((Trace.TOut.noChild why).toCreateResponse sent) =
      .done (.error (.revert (RevertData.fromRawBytes (byteArrayToBytes ByteArray.empty)))) := by
  have h0 : u256ToWord (EvmYul.UInt256.ofNat 0) = 0 := by decide
  simp [createTail, Trace.TOut.toCreateResponse, decodeCreateResponse, h0]

/-- A failed child that created nothing reverts the statement with the child's return data. -/
theorem createTail_failed (ctx : Context) (rt : Runtime) (name : String) (args : List Byte)
    (value : Word) (salt? : Option Word) (sent post : Trace.World') (data : List Nat) :
    createTail ctx rt name args value salt?
        ((Trace.TOut.child false data post none).toCreateResponse sent) =
      .done (.error (.revert (RevertData.fromRawBytes (byteArrayToBytes (bytesToByteArray data))))) := by
  have h0 : u256ToWord (wordToU256 0) = 0 := by decide
  simp [createTail, Trace.TOut.toCreateResponse, decodeCreateResponse, h0]

/-- **A lawful failed child created nothing**, so by `createTail_failed` the statement reverts with
its return data. -/
theorem createTail_lawful_failed {self : Nat} {r : Trace.TReq} {sent post : Trace.World'}
    {data : List Nat} {created : Option Nat} (hr : r.kind.isCreate = true)
    (hok : Trace.CreateReplyOk self r sent (.child false data post created)) :
    created = none := by
  obtain ⟨_, hiff, _⟩ := hok hr
  cases created with
  | none => rfl
  | some a => simp at hiff

/-- **A child that created a nonzero address**: the statement returns that address as a word, with
the world the child left adopted and the creation recorded. -/
theorem createTail_succeeded (ctx : Context) (rt : Runtime) (name : String) (args : List Byte)
    (value : Word) (salt? : Option Word) (sent post : Trace.World') (data : List Nat) (a : Nat)
    (ha : u256ToWord (wordToU256 a) ≠ 0) :
    createTail ctx rt name args value salt?
        ((Trace.TOut.child true data post (some a)).toCreateResponse sent) =
      .done (.ok (.word (u256ToWord (wordToU256 a)),
        { rt with state := adoptWorld post ctx rt.state }.recordExternalInteraction
          (.contractCreation (decodeCreateResponse
            ((Trace.TOut.child true data post (some a)).toCreateResponse sent)
            name args value salt?)))) := by
  have hs : (decodeCreateResponse ((Trace.TOut.child true data post (some a)).toCreateResponse sent)
      name args value salt?).success = true := by
    simp [decodeCreateResponse, Trace.TOut.toCreateResponse, ha]
  unfold createTail
  simp only [hs, ↓reduceIte]
  rfl

/-! ## The creation statement under a strategy -/

/-- **The creation statement folds by the strategy**: its one creation request is answered by the
strategy's outcome for `TReq.ofCreate` of the request, from the sent world, and the statement ends
as `createResult` of that answer. -/
theorem foldAns_createStmt (σ : Trace.Strategy) (h : List Interaction.Exchange) (f : Nat)
    (tbl : FunctionTable) (ctx : Context) (rt : Runtime) (name : String) (valE : Expr)
    (saltE? : Option Expr) (b : Bool) {value : Word} {salt? : Option Word} (hvl : value < wordSize)
    (hv : ∀ m, Expr.orderFuel valE < m → Expr.evalFuel m ctx rt valE = .done (.ok (.word value, rt)))
    (hs : SaltEval ctx rt saltE? salt?) :
    foldAns (Trace.ansOf σ) h (Stmt.eval (f + 1) tbl ctx rt
        (.returnValues [.contractCreate name (.encode .plain none [] [] []) valE saltE? b])) =
      foldAns (Trace.ansOf σ)
        (h ++ [⟨.external (snapshotWorld ctx rt.state)
            (.create (buildCreateRequest ctx name [] value salt?)),
          (σ (Trace.histOf h) (Trace.TReq.ofCreate (buildCreateRequest ctx name [] value salt?))
            (snapshotWorld ctx rt.state)).toCreateResponse (snapshotWorld ctx rt.state)⟩])
        (createResult ctx rt name value salt?
          ((σ (Trace.histOf h) (Trace.TReq.ofCreate (buildCreateRequest ctx name [] value salt?))
            (snapshotWorld ctx rt.state)).toCreateResponse (snapshotWorld ctx rt.state))) := by
  rw [eval_createStmt f tbl ctx rt name valE saltE? b hvl hv hs]
  rfl

/-- No child ran: the statement reverts with empty return data. -/
theorem foldAns_createResult_noChild (ans : Ans) (h : List Interaction.Exchange) (ctx : Context)
    (rt : Runtime) (name : String) (value : Word) (salt? : Option Word) (sent : Trace.World')
    (why : Trace.NoChild) :
    foldAns ans h (createResult ctx rt name value salt? ((Trace.TOut.noChild why).toCreateResponse sent)) =
      some (.reverted rt (RevertData.fromRawBytes (byteArrayToBytes ByteArray.empty))) := by
  have h0 : u256ToWord (EvmYul.UInt256.ofNat 0) = 0 := by decide
  simp [createResult, Trace.TOut.toCreateResponse, decodeCreateResponse, h0, foldAns]

/-- A child failed and created nothing: the statement reverts with the child's return data. -/
theorem foldAns_createResult_failed (ans : Ans) (h : List Interaction.Exchange) (ctx : Context)
    (rt : Runtime) (name : String) (value : Word) (salt? : Option Word) (sent post : Trace.World')
    (data : List Nat) :
    foldAns ans h (createResult ctx rt name value salt?
        ((Trace.TOut.child false data post none).toCreateResponse sent)) =
      some (.reverted rt (RevertData.fromRawBytes (byteArrayToBytes (bytesToByteArray data)))) := by
  have h0 : u256ToWord (wordToU256 0) = 0 := by decide
  simp [createResult, Trace.TOut.toCreateResponse, decodeCreateResponse, h0, foldAns]

/-- A child created a nonzero address: the statement returns it as a word, with the world the child
left adopted and the creation recorded. -/
theorem foldAns_createResult_succeeded (ans : Ans) (h : List Interaction.Exchange) (ctx : Context)
    (rt : Runtime) (name : String) (value : Word) (salt? : Option Word) (sent post : Trace.World')
    (data : List Nat) (a : Nat) (ha : u256ToWord (wordToU256 a) ≠ 0) :
    foldAns ans h (createResult ctx rt name value salt?
        ((Trace.TOut.child true data post (some a)).toCreateResponse sent)) =
      some (.returned
        ({ rt with state := adoptWorld post ctx rt.state }.recordExternalInteraction
          (.contractCreation (decodeCreateResponse
            ((Trace.TOut.child true data post (some a)).toCreateResponse sent) name [] value salt?)))
        [.word (u256ToWord (wordToU256 a))]) := by
  have hs : (decodeCreateResponse ((Trace.TOut.child true data post (some a)).toCreateResponse sent)
      name [] value salt?).success = true := by
    simp [decodeCreateResponse, Trace.TOut.toCreateResponse, ha]
  unfold createResult
  simp only [hs, ↓reduceIte]
  rfl

/-! ## Stopgap: a function whose body is one creation (source level only)

Source level only. The trace erasure (`eraseFnT`) does not take creation yet; once the trace tree
has a create node, this section is replaced by that node's run case.
Until then `createFnShape?` recognises exactly one function shape, the one type checking gives
`function f(bytes32 x) ... { return address(new C{salt: x}()); }` with no constructor arguments and no
value: a block of two skips around a block holding that return. Every other shape is `none` (refused).
Nothing here reaches MIR or bytes; no statement of the certify pipeline uses it yet. -/

/-- The result `createResult` ends with, as a value. -/
def createRes (ctx : Context) (rt : Runtime) (name : String) (value : Word) (salt? : Option Word)
    (resp : CreateResponse) : Result :=
  if (decodeCreateResponse resp name [] value salt?).success then
    .returned
      ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
        (.contractCreation (decodeCreateResponse resp name [] value salt?)))
      [.word (decodeCreateResponse resp name [] value salt?).address]
  else .reverted rt (RevertData.fromRawBytes (decodeCreateResponse resp name [] value salt?).output)

theorem createResult_eq (ctx : Context) (rt : Runtime) (name : String) (value : Word)
    (salt? : Option Word) (resp : CreateResponse) :
    createResult ctx rt name value salt? resp = .done (.ok (createRes ctx rt name value salt? resp)) := by
  unfold createResult createRes
  split <;> rfl

/-- The one function body shape the stopgap takes: the creation's child, the salt local and the
option order, or `none`. -/
def createFnShape? : Stmt → Option (String × String × Bool)
  | .block [.skip, .skip, .block [.returnValues
      [.contractCreate name (.encode .plain none [] [] []) (.word 0) (some (.var x)) b]]] =>
    some (name, x, b)
  | _ => none

/-- The body a recognised shape stands for. -/
def createFnBody (name x : String) (b : Bool) : Stmt :=
  .block [.skip, .skip, .block [.returnValues
    [.contractCreate name (.encode .plain none [] [] []) (.word 0) (some (.var x)) b]]]

theorem createFnShape?_sound {s : Stmt} {name x : String} {b : Bool}
    (h : createFnShape? s = some (name, x, b)) : s = createFnBody name x b := by
  unfold createFnShape? at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · simp at h

/-- **The stopgap's run.** A body of the recognised shape, with the salt local holding the word
`salt` in the body's inner scope, sends one CREATE2 of the child with value 0 from the sent world and
ends with `createRes` of the answer, both scopes popped. -/
theorem eval_createFnBody (f : Nat) (tbl : FunctionTable) (ctx : Context) (rt : Runtime)
    (name x : String) (b : Bool) {salt : Word} (hsl : salt < wordSize)
    (hsalt : ∀ m, Expr.orderFuel (.var x) < m →
      Expr.evalFuel m ctx rt.pushScope.pushScope (.var x) =
        .done (.ok (.fixedBytes 32 salt, rt.pushScope.pushScope))) :
    Stmt.eval (f + 3) tbl ctx rt (createFnBody name x b) =
      .request (.external (snapshotWorld ctx rt.state)
          (.create (buildCreateRequest ctx name [] 0 (some salt))))
        (fun resp => .done (.ok (((createRes ctx rt.pushScope.pushScope name 0 (some salt) resp).mapRuntime
          Runtime.popScope).mapRuntime Runtime.popScope))) := by
  have hv : ∀ m, Expr.orderFuel (.word 0) < m →
      Expr.evalFuel m ctx rt.pushScope.pushScope (.word 0) = .done (.ok (.word 0, rt.pushScope.pushScope)) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp [Expr.orderFuel] at hm; omega⟩
    rw [Expr.evalFuel]
    rfl
  have hin := eval_createStmt f tbl ctx rt.pushScope.pushScope name (.word 0) (some (.var x)) b
    (value := 0) (salt? := some salt) (by decide) hv ⟨hsl, hsalt⟩
  have hskip : ∀ (n : Nat) (r : Runtime), Stmt.eval (n + 1) tbl ctx r .skip = pure (.normal r) := by
    intro n r; rw [Stmt.eval]
  have hblock : ∀ (n : Nat) (r : Runtime) (body : List Stmt), Stmt.eval (n + 1) tbl ctx r (.block body) =
      (do let res ← Stmt.evalList n tbl ctx r.pushScope body; pure (res.mapRuntime Runtime.popScope)) := by
    intro n r body; rw [Stmt.eval]
  unfold createFnBody
  rw [hblock (f + 2)]
  simp only [Stmt.evalList, hskip, hblock, CallNode.sbind_pure]
  rw [hin]
  simp only [CallNode.bind_request]
  congr 1
  funext resp
  unfold createResult createRes
  by_cases hs : (decodeCreateResponse resp name [] 0 (some salt)).success = true <;>
    simp only [hs, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-- The stopgap's second shape, the one type checking gives
`function f(uint256 x) ... { return address(new C{salt: bytes32(x)}()); }`: the parameter's cleanup
assignment, a skip and the creation with salt `bytes32(x)`. Every other shape is `none`. -/
def createFnShape2? : Stmt → Option (String × String × Bool)
  | .block [.assign (.var x) (.castOp .uintCleanup 256 (.var x')), .skip, .block [.returnValues
      [.contractCreate name (.encode .plain none [] [] []) (.word 0)
        (some (.castOp (.fixedBytes 32) 32 (.var x''))) b]]] =>
    if x = x' ∧ x' = x'' then some (name, x, b) else none
  | _ => none

/-- The body the second shape stands for. -/
def createFnBody2 (name x : String) (b : Bool) : Stmt :=
  .block [.assign (.var x) (.castOp .uintCleanup 256 (.var x)), .skip, .block [.returnValues
    [.contractCreate name (.encode .plain none [] [] []) (.word 0)
      (some (.castOp (.fixedBytes 32) 32 (.var x))) b]]]

theorem createFnShape2?_sound {s : Stmt} {name x : String} {b : Bool}
    (h : createFnShape2? s = some (name, x, b)) : s = createFnBody2 name x b := by
  unfold createFnShape2? at h
  split at h
  · split at h
    · rename_i hx
      obtain ⟨rfl, rfl⟩ := hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    · simp at h
  · simp at h

/-- **The second shape's run, given its cleanup assignment.** If the parameter's cleanup assignment
ends normally in `rt1` (for a word parameter it leaves the local as it is; that is the erasure's
assignment lemma, the premise here), and the local `x` holds the word `salt` in the inner scope, the
body sends one CREATE2 of the child with value 0 and salt `bytes32(x)` from the sent world, and ends
with `createRes` of the answer, both scopes popped. -/
theorem eval_createFnBody2 (f : Nat) (tbl : FunctionTable) (ctx : Context) (rt : Runtime)
    (name x : String) (b : Bool) {rt1 : Runtime} {salt : Word} (hsl : salt < wordSize)
    (hpre : Stmt.eval (f + 2) tbl ctx rt.pushScope (.assign (.var x) (.castOp .uintCleanup 256 (.var x))) =
      pure (.normal rt1))
    (hsalt : ∀ m, Expr.orderFuel (.var x) < m →
      Expr.evalFuel m ctx rt1.pushScope (.var x) = .done (.ok (.word salt, rt1.pushScope))) :
    Stmt.eval (f + 3) tbl ctx rt (createFnBody2 name x b) =
      .request (.external (snapshotWorld ctx rt1.state)
          (.create (buildCreateRequest ctx name [] 0 (some salt))))
        (fun resp => .done (.ok (((createRes ctx rt1.pushScope name 0 (some salt) resp).mapRuntime
          Runtime.popScope).mapRuntime Runtime.popScope))) := by
  have hv : ∀ m, Expr.orderFuel (.word 0) < m →
      Expr.evalFuel m ctx rt1.pushScope (.word 0) = .done (.ok (.word 0, rt1.pushScope)) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp [Expr.orderFuel] at hm; omega⟩
    rw [Expr.evalFuel]
    rfl
  have hin := eval_createStmt f tbl ctx rt1.pushScope name (.word 0)
    (some (.castOp (.fixedBytes 32) 32 (.var x))) b (value := 0) (salt? := some salt) (by decide) hv
    ⟨hsl, eval_salt ctx rt1.pushScope (.var x) hsl hsalt⟩
  have hskip : ∀ (n : Nat) (r : Runtime), Stmt.eval (n + 1) tbl ctx r .skip = pure (.normal r) := by
    intro n r; rw [Stmt.eval]
  have hblock : ∀ (n : Nat) (r : Runtime) (body : List Stmt), Stmt.eval (n + 1) tbl ctx r (.block body) =
      (do let res ← Stmt.evalList n tbl ctx r.pushScope body; pure (res.mapRuntime Runtime.popScope)) := by
    intro n r body; rw [Stmt.eval]
  unfold createFnBody2
  rw [hblock (f + 2)]
  simp only [Stmt.evalList, hpre, hskip, hblock, CallNode.sbind_pure]
  rw [hin]
  simp only [CallNode.bind_request]
  congr 1
  funext resp
  unfold createResult createRes
  by_cases hs : (decodeCreateResponse resp name [] 0 (some salt)).success = true <;>
    simp only [hs, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-- info: 'SolidCore.Refinement.TraceCreate.eval_create_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_create_none

/-- info: 'SolidCore.Refinement.TraceCreate.eval_create_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_create_some

/-- info: 'SolidCore.Refinement.TraceCreate.eval_createStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_createStmt

/-- info: 'SolidCore.Refinement.TraceCreate.decode_creationInitCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_creationInitCode

/-- info: 'SolidCore.Refinement.TraceCreate.foldAns_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms foldAns_create

/-- info: 'SolidCore.Refinement.TraceCreate.createTail_noChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms createTail_noChild

/-- info: 'SolidCore.Refinement.TraceCreate.createTail_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms createTail_failed

/-- info: 'SolidCore.Refinement.TraceCreate.createTail_lawful_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms createTail_lawful_failed

/-- info: 'SolidCore.Refinement.TraceCreate.createTail_succeeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms createTail_succeeded

/-- info: 'SolidCore.Refinement.TraceCreate.foldAns_createStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms foldAns_createStmt

/-- info: 'SolidCore.Refinement.TraceCreate.foldAns_createResult_noChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms foldAns_createResult_noChild

/-- info: 'SolidCore.Refinement.TraceCreate.foldAns_createResult_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms foldAns_createResult_failed

/-- info: 'SolidCore.Refinement.TraceCreate.foldAns_createResult_succeeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms foldAns_createResult_succeeded

/-- info: 'SolidCore.Refinement.TraceCreate.createResult_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms createResult_eq

/-- info: 'SolidCore.Refinement.TraceCreate.createFnShape?_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms createFnShape?_sound

/-- info: 'SolidCore.Refinement.TraceCreate.eval_createFnBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_createFnBody

/-- info: 'SolidCore.Refinement.TraceCreate.createFnShape2?_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms createFnShape2?_sound

/-- info: 'SolidCore.Refinement.TraceCreate.eval_createFnBody2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_createFnBody2

end SolidCore.Refinement.TraceCreate
