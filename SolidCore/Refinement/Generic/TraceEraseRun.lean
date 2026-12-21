import SolidCore.Refinement.Generic.TraceErase
import SolidCore.Refinement.Generic.CallNode
import Contracts.CallFamilies.SyncSource
import SolidCore.Refinement.Generic.CallSourceRun
import SolidCore.Refinement.Trace.World

/-!
# SolidCore runs a function with zero-value calls as its trace tree (slice 1)

The run theorem of `eraseFnT` (Generic/TraceErase.lean), built in steps.

**Step 1 (this part): what survives a call.** At a call the erasure starts the continuation from a
fresh symbolic state over the resumed valuation `ρ.resumed m a`, keeping the locals it had. That
is sound because the locals read no storage and no argument past `m`:

* `WExpr.eval_resumed`: a word that reads no storage and only arguments below `m` has the same
  value over `ρ.resumed m a` as over `ρ`;
* `frameOfT_resumed`, `scopes_resumed`: so do the frames SolidCore holds for the locals of a state
  that is safe at a call (`SymState.callSafe`), when `m` is at least `Scopes.argBound`.

The next steps relate one call statement (`TCallRun`, after `CallSourceRun.CallRun`), sequences,
blocks, and the function.

A call's input is its selector and its `uint256` argument words (`tw_encode_args_eval`, `tw_input_args`:
SolidCore's `abi.encodeWithSelector` bytes are the request's `selBytes sel ++ vs.flatMap wordOBytes`),
and its target is named without an address mask (`tw_stripAddr_eval`: the same address). A fresh
position carries `Fresh`: the sent world holds the symbolic storage and the state's storage map is
well formed; local declarations, word declarations with an initializer (`tw_eval_varDecl_state`) and word
assignments to locals change no state (`tw_eval_assignVar_state`), and after an assignment to a storage field SolidCore rebuilds the world
it sends from its state (`tw_eval_assignStorage_state`), so both keep a position fresh (`fresh_keep`).
-/

namespace SolidCore.Refinement.Generic
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.CallNode EvmCompiler.Simulation

/-- **A word that reads no storage and only arguments below `m` has the same value after a call.** -/
theorem WExpr.eval_resumed (ρ : Val) (m : Nat) (a : TAns) : ∀ e : WExpr, e.storageFree = true →
    e.argBound ≤ m → e.eval (ρ.resumed m a) = e.eval ρ
  | .lit _, _, _ => rfl
  | .caller, _, _ => rfl
  | .arg i, _, hb => by
    simp only [WExpr.argBound] at hb
    simp only [WExpr.eval, resumed_arg ρ m a (show i < m by omega)]
  | .init _, hf, _ => by simp [WExpr.storageFree] at hf
  | .sinit _, hf, _ => by simp [WExpr.storageFree] at hf
  | .un op x, hf, hb => by
    simp only [WExpr.storageFree, WExpr.argBound] at hf hb
    simp only [WExpr.eval, WExpr.eval_resumed ρ m a x hf hb]
  | .bin op x y, hf, hb => by
    simp only [WExpr.storageFree, WExpr.argBound, Bool.and_eq_true] at hf hb
    simp only [WExpr.eval, WExpr.eval_resumed ρ m a x hf.1 (by omega),
      WExpr.eval_resumed ρ m a y hf.2 (by omega)]
  | .sel c x y, hf, hb => by
    simp only [WExpr.storageFree, WExpr.argBound, Bool.and_eq_true] at hf hb
    simp only [WExpr.eval, WExpr.eval_resumed ρ m a c hf.1.1 (by omega),
      WExpr.eval_resumed ρ m a x hf.1.2 (by omega), WExpr.eval_resumed ρ m a y hf.2 (by omega)]
  | .hash x y, hf, hb => by
    simp only [WExpr.storageFree, WExpr.argBound, Bool.and_eq_true] at hf hb
    simp only [WExpr.eval, resumed_hash, WExpr.eval_resumed ρ m a x hf.1 (by omega),
      WExpr.eval_resumed ρ m a y hf.2 (by omega)]

theorem le_foldr_max {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | _ :: _, .head _ => Nat.le_max_left _ _
  | _ :: _, .tail _ h => Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

/-- Every local of the scopes reads arguments below `Scopes.argBound`. -/
theorem Scopes.argBound_le {sc : Scopes} {L : Locals} {p : String × WExpr} (hL : L ∈ sc) (hp : p ∈ L) :
    p.2.argBound ≤ Scopes.argBound sc := by
  unfold Scopes.argBound
  have h1 : p.2.argBound ∈ L.map (fun q => q.2.argBound) := List.mem_map.mpr ⟨p, hp, rfl⟩
  have h2 : (L.map fun q => q.2.argBound).foldr max 0 ∈
      sc.map (fun L => (L.map fun q => q.2.argBound).foldr max 0) := List.mem_map.mpr ⟨L, hL, rfl⟩
  exact Nat.le_trans (le_foldr_max h1) (le_foldr_max h2)

/-- **The frame of a scope of storage-free locals is the same after a call.** -/
theorem frameOfT_resumed (ρ : Val) (m : Nat) (a : TAns) (T : Tags) (L : Locals)
    (h : ∀ p ∈ L, p.2.storageFree = true ∧ p.2.argBound ≤ m) :
    frameOfT (ρ.resumed m a) T L = frameOfT ρ T L := by
  unfold frameOfT
  apply List.map_congr_left
  intro p hp
  obtain ⟨hf, hb⟩ := h p hp
  rw [WExpr.eval_resumed ρ m a p.2 hf hb]

/-- **The frames of a state that is safe at a call are the same after it**, when the call keeps the
arguments its locals read. -/
theorem scopes_resumed (ρ : Val) (a : TAns) {S : SymState} (hS : S.callSafe = true) {m : Nat}
    (hm : Scopes.argBound S.scopes ≤ m) :
    S.scopes.map (frameOfT (ρ.resumed m a) S.tags) = S.scopes.map (frameOfT ρ S.tags) := by
  apply List.map_congr_left
  intro L hL
  apply frameOfT_resumed
  intro p hp
  simp only [SymState.callSafe, Bool.and_eq_true, List.all_eq_true] at hS
  exact ⟨hS.2 L hL p hp, Nat.le_trans (Scopes.argBound_le hL hp) hm⟩

/-- The caller word of a state safe at a call keeps its value when it reads no argument past `m`. -/
theorem caller_resumed (ρ : Val) (a : TAns) {S : SymState} (hS : S.callSafe = true) {m : Nat}
    (hm : S.caller.argBound ≤ m) : S.caller.eval (ρ.resumed m a) = S.caller.eval ρ := by
  simp only [SymState.callSafe, Bool.and_eq_true] at hS
  exact WExpr.eval_resumed ρ m a _ hS.1.2 hm

/-- Facts that survive a call still hold after it. -/
theorem Facts.hold_resumed {ρ : Val} {m : Nat} (a : TAns) {K : Facts} (hK : K.Hold ρ)
    (hs : factsSafe K m = true) : K.Hold (ρ.resumed m a) := fun p hp => by
  simp only [factsSafe, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rw [WExpr.eval_resumed ρ m a p.1 (hs p hp).1 (hs p hp).2]
  exact hK p hp

/-! ## Step 2a: requests and answers of a zero-value call -/

/-- What SolidCore sends for a call node's request: a `CALL` of the target, with no value, and the
input bytes. -/
structure TReqOK (ρ : Val) (r : CReq) (request : EvmCompiler.Simulation.CallRequest) : Prop where
  kind : request.kind = .call
  callee : addressToWord request.codeAddress = r.target.eval ρ % 2 ^ 160
  value : u256ToWord request.transferValue = 0
  input : byteArrayToBytes request.calldata = r.input.map (OByte.eval ρ)

/-- An answer as the trace tree's callee answer: its success, return data, and the caller's storage
in the answered world (read as words). -/
def toTAns (resp : EvmCompiler.Simulation.CallResponse) : TAns :=
  ⟨resp.success, byteArrayToBytes resp.returnData,
    fun k => storageIn resp.postWorld (k % wordSize) % wordSize⟩

/-- **The resumed valuation of an answer is well formed**: every slot reads a word. -/
theorem resumed_ok (ρ : Val) (m : Nat) (resp : EvmCompiler.Simulation.CallResponse) :
    (ρ.resumed m (toTAns resp)).Ok := by
  intro k
  simp only [Val.resumed, toTAns, Nat.mod_mod]

theorem wf_foldl_gen {β : Type} (fk fv : β → Nat) : ∀ (l : List β) (m : StorageMap), StorageMap.WF m →
    StorageMap.WF (l.foldl (fun acc kv => acc.insertLoop (fk kv) (fv kv)) m)
  | [], _, hm => hm
  | kv :: l, m, hm => wf_foldl_gen fk fv l _ (CallNode.wf_insertLoop m hm (fk kv) (fv kv))

/-- The storage map SolidCore reads from an account is well formed: its keys and values are words. -/
theorem tw_storageToWordMap_wf (s : EvmYul.Storage) : StorageMap.WF (storageToWordMap s) := by
  have h0 : StorageMap.WF ({} : StorageMap) :=
    CallNode.wf_of_toList_nil _ Std.HashMap.toList_empty
  unfold storageToWordMap
  exact wf_foldl_gen (β := EvmYul.UInt256 × EvmYul.UInt256) (fun kv => u256ToWord kv.1)
    (fun kv => u256ToWord kv.2) _ _ h0

/-- A slot of a storage map SolidCore reads from an account reads a word. -/
theorem storageMap_lt (s : EvmYul.Storage) (j : Nat) :
    (StorageMap.lookup? (storageToWordMap s) j).getD 0 < wordSize := by
  have h0 : StorageMap.WF ({} : StorageMap) :=
    CallNode.wf_of_toList_nil _ Std.HashMap.toList_empty
  have hwf : StorageMap.WF (storageToWordMap s) := by
    unfold storageToWordMap
    exact wf_foldl_gen (β := EvmYul.UInt256 × EvmYul.UInt256) (fun kv => u256ToWord kv.1)
      (fun kv => u256ToWord kv.2) _ _ h0
  cases hl : StorageMap.lookup? (storageToWordMap s) j with
  | none => exact (show (0 : Nat) < wordSize by decide)
  | some v =>
    unfold StorageMap.lookup? at hl
    have hmem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr
      (by rw [← Std.HashMap.get?_eq_getElem?]; exact hl)
    have hv : SolidCore.Solidity.Shared.norm v = v := (hwf _ hmem).2
    simp only [Option.getD_some]
    rw [← hv]
    exact Nat.mod_lt _ (by decide)

/-- **A slot of a world's account reads a word.** -/
theorem storageIn_lt (w : SolidCore.Solidity.Shared.OpenWorld) (j : Nat) : storageIn w j < wordSize :=
  storageMap_lt _ j

/-- Below `2 ^ 256` the resumed storage is the answered world's. -/
theorem toTAns_store (resp : EvmCompiler.Simulation.CallResponse) {j : Nat} (hj : j < wordSize) :
    (toTAns resp).store j = storageIn resp.postWorld j := by
  simp only [toTAns, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (storageIn_lt _ j)]

/-! ## Step 2b: the state after a call -/

theorem callSafe_parts {S : SymState} (h : S.callSafe = true) :
    S.logs = [] ∧ S.mem = [] ∧ S.caller.storageFree = true := by
  simp only [SymState.callSafe, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- **SolidCore's state after a successful call is the fresh symbolic state over the resumed
valuation**: the runtime that adopted the answered world, recorded the interaction and bound the
returned word `w` to `x` relates to the state with no writes and no logs, `x` the answer's first
word, and the same locals, which read no storage. -/
theorem stmtRel_after_call {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) (hS : S.callSafe = true) {m : Nat}
    (hm : Scopes.argBound S.scopes ≤ m) (hcm : S.caller.argBound ≤ m) (hfs : factsSafe E.facts m = true)
    (hctxs : ctx.self = selfAddress) {x : String} (htag : S.tags.get x = .word)
    (resp : EvmCompiler.Simulation.CallResponse) (ia : ExternalInteraction) {w : Nat}
    (hw : (WExpr.arg (m + 1)).eval (ρ.resumed m (toTAns resp)) = w) :
    StmtRel (ρ.resumed m (toTAns resp)) E ctx
      (({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction ia).withFrame
        [(x, Value.word w)])
      { S with scopes := [(x, .arg (m + 1))] :: S.scopes, writes := [], logs := [] } := by
  obtain ⟨hlogs, hmem, -⟩ := callSafe_parts hS
  exact
    { fields := hrel.fields, events := hrel.events, checked := hrel.checked
      sender := by rw [caller_resumed ρ _ hS hcm]; exact hrel.sender
      hash := hrel.hash
      ok := resumed_ok ρ m resp
      facts := Facts.hold_resumed _ hrel.facts hfs
      frames := by
        simp only [Runtime.withFrame, Runtime.recordExternalInteraction, hrel.frames, List.map_cons,
          scopes_resumed ρ (toTAns resp) hS hm]
        simp only [frameOfT, htag, Tag.val_word, List.map_cons, List.map_nil, hw]
      store := fun j hj => by
        show (adoptWorld resp.postWorld ctx rt.state).loadSlot j = _
        rw [SolidCore.Refinement.CallFamilies.adopt_load hctxs]
        exact (toTAns_store resp hj).symm
      logs := by
        simp only [Runtime.withFrame, Runtime.recordExternalInteraction, adoptWorld]
        rw [hrel.logs, hlogs]
        rfl
      mem := fun id ws h => by simp [hmem] at h
      next := hrel.next }

/-- info: 'SolidCore.Refinement.Generic.stmtRel_after_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stmtRel_after_call

/-! ## Step 2c: how a computation with calls runs -/

/-- A fact a normal end carries beside `LeafRel`: `Q` of the valuation, the runtime and the
symbolic state there (other ends carry nothing). -/
def LeafOK (Q : Val → Runtime → SymState → Prop) (ρ : Val) : Result → Leaf → Prop
  | .normal rt, .normal S => Q ρ rt S
  | _, _ => True

theorem LeafOK.of_not_normal {Q : Val → Runtime → SymState → Prop} {ρ : Val} {res : Result} {l : Leaf}
    (h : ∀ S, l ≠ .normal S) : LeafOK Q ρ res l := by
  cases l with
  | normal S => exact absurd rfl (h S)
  | returned _ _ _ => cases res <;> trivial
  | reverted _ | raised _ => cases res <;> trivial

theorem LeafOK.of_all {Q : Val → Runtime → SymState → Prop} (hQ : ∀ ρ rt S, Q ρ rt S) {ρ : Val}
    {res : Result} {l : Leaf} : LeafOK Q ρ res l := by
  cases res <;> cases l <;> first | trivial | exact hQ _ _ _

theorem LeafOK.pop {Q : Val → Runtime → SymState → Prop} (hQ : ∀ ρ rt S, Q ρ rt S → Q ρ rt.popScope S.pop)
    {ρ : Val} {res : Result} {l : Leaf} (h : LeafOK Q ρ res l) :
    LeafOK Q ρ (res.mapRuntime Runtime.popScope) (l.mapS SymState.pop) := by
  cases res <;> cases l <;> simp only [LeafOK, Result.mapRuntime, Leaf.mapS] at h ⊢
  all_goals first | trivial | exact hQ _ _ _ h

/-- **How a computation with calls runs**, by the trace branch `T` it erases to: a branch tree ends
with a result its leaf describes; a branch on a word follows the word; a call node asks the call of
a world sent with the storage the writes before it leave, with the request the node describes,
and every answer that fits finishes it: a success as the continuation, over the resumed valuation;
a failure with a revert of the callee's return data. -/
def TCallRun (E : EraseEnv) (ctx : Context) (Q : Val → Runtime → SymState → Prop) :
    Val → TBr → SolI Result → Prop
  | ρ, .br b, t => ∃ res, t = .done (.ok res) ∧ LeafRel ρ E ctx res (b.eval ρ) ∧ LeafOK Q ρ res (b.eval ρ)
  | ρ, .ite c a b, t => if c.eval ρ = 0 then TCallRun E ctx Q ρ b t else TCallRun E ctx Q ρ a t
  | ρ, .call r ws m k, t =>
    ∃ world request kont, t = .request (.external world (.call request)) kont ∧ TReqOK ρ r request ∧
      (∀ slot < 2 ^ 256, storageIn world slot = Writes.store ρ ws slot) ∧
      ∀ resp : EvmCompiler.Simulation.CallResponse, resp.returnData.size < 2 ^ 256 →
        (resp.success = true → TCallRun E ctx Q (ρ.resumed m (toTAns resp)) k (kont resp)) ∧
        (resp.success = false → ∃ rt', kont resp =
          .done (.ok (.reverted rt' (RevertData.fromRawBytes (byteArrayToBytes resp.returnData)))))

/-- What binding a branch tree's normal ends does at one valuation: the branch the valuation takes,
continued by `f` at a normal end, or the end itself. -/
theorem brBindT_spec {E : EraseEnv} {ctx : Context} {Q : Val → Runtime → SymState → Prop} (ρ : Val)
    {f : SymState → Option TBr} :
    ∀ {b : Br} {T' : TBr}, brBindT b f = some T' →
      ∃ T'', (∀ S, b.eval ρ = .normal S → f S = some T'') ∧
        ((∀ S, b.eval ρ ≠ .normal S) → T'' = .br (.leaf (b.eval ρ))) ∧
        ∀ x, TCallRun E ctx Q ρ T' x ↔ TCallRun E ctx Q ρ T'' x
  | .leaf (.normal S0), T', h => by
    refine ⟨T', fun S hS => ?_, fun hn => absurd rfl (hn S0), fun _ => Iff.rfl⟩
    simp only [Br.eval, Leaf.normal.injEq] at hS
    subst hS; exact h
  | .leaf (.returned S0 vs ts), T', h => by
    simp only [brBindT, Option.some.injEq] at h
    subst h
    exact ⟨_, fun S hS => by simp [Br.eval] at hS, fun _ => rfl, fun _ => Iff.rfl⟩
  | .leaf (.reverted _), T', h | .leaf (.raised _), T', h => by
    simp only [brBindT, Option.some.injEq] at h
    subst h
    exact ⟨_, fun S hS => by simp [Br.eval] at hS, fun _ => rfl, fun _ => Iff.rfl⟩
  | .ite c t e, T', h => by
    simp only [brBindT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, e', he, rfl⟩ := h
    by_cases h0 : c.eval ρ = 0
    · obtain ⟨T'', h1, h2, h3⟩ := brBindT_spec ρ he
      refine ⟨T'', fun S hS => h1 S (by simpa [Br.eval, h0] using hS),
        fun hn => by simpa [Br.eval, h0] using h2 (fun S hS => hn S (by simpa [Br.eval, h0] using hS)),
        fun x => ?_⟩
      simp only [TCallRun, h0, ↓reduceIte]
      exact h3 x
    · obtain ⟨T'', h1, h2, h3⟩ := brBindT_spec ρ ht
      refine ⟨T'', fun S hS => h1 S (by simpa [Br.eval, h0] using hS),
        fun hn => by simpa [Br.eval, h0] using h2 (fun S hS => hn S (by simpa [Br.eval, h0] using hS)),
        fun x => ?_⟩
      simp only [TCallRun, h0, ↓reduceIte]
      exact h3 x

/-- **Sequencing a computation with calls**: continuing a computation that runs as `T` with `g`
runs as `T` bound to `f`, when `g` continues each normal end as `f` does (at the valuation of
that end, after any calls on its path), passes other ends on, and passes reverts on. -/
theorem TCallRun.bind {E : EraseEnv} {ctx : Context} {Q Q' : Val → Runtime → SymState → Prop}
    {f : SymState → Option TBr} {g : Result → SolI Result}
    (hn : ∀ ρ' res S T'', LeafRel ρ' E ctx res (.normal S) → LeafOK Q ρ' res (.normal S) → f S = some T'' →
      TCallRun E ctx Q' ρ' T'' (g res))
    (ho : ∀ ρ' res l, (∀ S, l ≠ .normal S) → LeafRel ρ' E ctx res l →
      ∃ res', g res = .done (.ok res') ∧ LeafRel ρ' E ctx res' l)
    (hrev : ∀ rt d, ∃ rt', g (.reverted rt d) = .done (.ok (.reverted rt' d))) :
    ∀ (T : TBr) {T' : TBr} (ρ : Val) {t : SolI Result}, TCallRun E ctx Q ρ T t → T.bind f = some T' →
      TCallRun E ctx Q' ρ T' (t >>= g)
  | .br b, T', ρ, t, ht, hb => by
    obtain ⟨res, rfl, hleaf, hok⟩ := ht
    obtain ⟨T'', h1, h2, h3⟩ := brBindT_spec (E := E) (ctx := ctx) (Q := Q') ρ hb
    rw [h3]
    show TCallRun E ctx Q' ρ T'' (g res)
    by_cases hnorm : ∃ S, b.eval ρ = .normal S
    · obtain ⟨S, hS⟩ := hnorm
      rw [hS] at hleaf hok
      exact hn ρ res S T'' hleaf hok (h1 S hS)
    · have hne : ∀ S, b.eval ρ ≠ .normal S := fun S hS => hnorm ⟨S, hS⟩
      rw [h2 hne]
      obtain ⟨res', hg, hl'⟩ := ho ρ res _ hne hleaf
      exact ⟨res', hg, hl', LeafOK.of_not_normal hne⟩
  | .ite c a b, T', ρ, t, ht, hb => by
    simp only [TBr.bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hb
    obtain ⟨a', ha, b', hb', rfl⟩ := hb
    simp only [TCallRun] at ht ⊢
    split
    · rename_i h0
      simp only [h0, ↓reduceIte] at ht
      exact TCallRun.bind hn ho hrev b ρ ht hb'
    · rename_i h0
      simp only [h0, ↓reduceIte] at ht
      exact TCallRun.bind hn ho hrev a ρ ht ha
  | .call r ws m k, T', ρ, t, ht, hb => by
    simp only [TBr.bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hb
    obtain ⟨k', hk, rfl⟩ := hb
    obtain ⟨world, request, kont, rfl, hreq, hsent, hans⟩ := ht
    refine ⟨world, request, fun a => kont a >>= g, by rw [CallNode.bind_request], hreq, hsent,
      fun resp hsz => ⟨fun hs => ?_, fun hf => ?_⟩⟩
    · exact TCallRun.bind hn ho hrev k _ ((hans resp hsz).1 hs) hk
    · obtain ⟨rt', hres⟩ := (hans resp hsz).2 hf
      obtain ⟨rt'', hg⟩ := hrev rt' _
      exact ⟨rt'', by simp only [hres]; exact hg⟩

/-- info: 'SolidCore.Refinement.Generic.TCallRun.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TCallRun.bind

/-! ## Step 3a: call-free statements, and the storage a call is sent with -/

/-- A call-free statement runs as its branch tree (`eval_stmt`). -/
theorem tcallRun_plain {ρ : Val} {E : EraseEnv} {ctx : Context} {n : Nat} {s : Stmt} {S : SymState}
    {b : Br} (h : eraseStmt E n s S = some b) {rt : Runtime} (hrel : StmtRel ρ E ctx rt S)
    {Q : Val → Runtime → SymState → Prop} (hQ : ∀ ρ' rt' S', Q ρ' rt' S') :
    TCallRun E ctx Q ρ (.br b) (Stmt.eval n E.tbl ctx rt s) := by
  obtain ⟨r, hr, hl⟩ := eval_stmt ρ E ctx n s S b h rt hrel
  exact ⟨r, hr, hl, LeafOK.of_all hQ⟩

/-- **The storage a call is sent with, when SolidCore rebuilds the contract's account**: before any
adoption, or after a write since the last one, the sent world's slots are the state's. -/
theorem sent_storage {ctx : Context} (hctxs : ctx.self = selfAddress) (s : State)
    (hwf : StorageMap.WF s.storage) (h : s.envWorld? = none ∨ s.worldMutatedSinceAdoption = true)
    (j : Nat) : storageIn (snapshotWorld ctx s) j = SolidCore.Solidity.Shared.norm (s.loadSlot j) := by
  have hf := SolidCore.Solidity.Source.snapshotWorld_find_self ctx s h
  rw [hctxs] at hf
  unfold storageIn accountIn
  rw [hf]
  simp only [Option.getD_some, snapshotSelfAccount]
  rw [SolidCore.Solidity.Source.lookup?_roundtrip s.storage hwf j]
  unfold State.loadSlot
  cases StorageMap.lookup? s.storage j with
  | none => rfl
  | some v => rfl

/-- info: 'SolidCore.Refinement.Generic.sent_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sent_storage

/-! ## Step 3c: the storage the next call is sent with -/

/-- **What a fresh position needs**: the world SolidCore would send a call with holds, below
`2 ^ 256`, the storage the symbolic state's writes leave over the valuation. -/
def Sent (ctx : Context) (ρ : Val) (rt : Runtime) (S : SymState) : Prop :=
  ∀ slot < 2 ^ 256, storageIn (snapshotWorld ctx rt.state) slot = Writes.store ρ S.writes slot

/-- Leaving a scope keeps it: neither the state nor the writes change. -/
theorem Sent.pop {ctx : Context} {ρ : Val} {rt : Runtime} {S : SymState} (h : Sent ctx ρ rt S) :
    Sent ctx ρ rt.popScope S.pop := h

/-- **What a fresh position carries**: the sent world holds the symbolic storage (`Sent`), and the
state's storage map is well formed (its keys and values are words), which a storage write keeps
and from which SolidCore rebuilds the world it sends after one. -/
def Fresh (ctx : Context) (ρ : Val) (rt : Runtime) (S : SymState) : Prop :=
  Sent ctx ρ rt S ∧ StorageMap.WF rt.state.storage

theorem Fresh.pop {ctx : Context} {ρ : Val} {rt : Runtime} {S : SymState} (h : Fresh ctx ρ rt S) :
    Fresh ctx ρ rt.popScope S.pop := h

/-- **Right after a successful call, SolidCore sends the world it adopted**: adoption leaves no write
since it, so the next call's world is the answered one, whose slots are the resumed storage. -/
theorem sent_after_call (ctx : Context) (ρ : Val) (m : Nat) (resp : EvmCompiler.Simulation.CallResponse)
    (rt : Runtime) (ia : ExternalInteraction) (fr : Frame) (S : SymState) (x : String) :
    Sent ctx (ρ.resumed m (toTAns resp))
      (({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction ia).withFrame fr)
      { S with scopes := [(x, .arg (m + 1))] :: S.scopes, writes := [], logs := [] } := by
  intro slot hs
  have hw : snapshotWorld ctx
      (({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction ia).withFrame
        fr).state = resp.postWorld := by
    simp [snapshotWorld, Runtime.withFrame, Runtime.recordExternalInteraction, adoptWorld]
  rw [hw]
  exact (toTAns_store resp hs).symm

/-- Right after a successful call the position is fresh: the world sent next is the adopted one,
and the adopted storage map is well formed. -/
theorem fresh_after_call (ctx : Context) (ρ : Val) (m : Nat) (resp : EvmCompiler.Simulation.CallResponse)
    (rt : Runtime) (ia : ExternalInteraction) (fr : Frame) (S : SymState) (x : String) :
    Fresh ctx (ρ.resumed m (toTAns resp))
      (({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction ia).withFrame fr)
      { S with scopes := [(x, .arg (m + 1))] :: S.scopes, writes := [], logs := [] } :=
  ⟨sent_after_call ctx ρ m resp rt ia fr S x, tw_storageToWordMap_wf _⟩

/-- **A statement that leaves the state as it was keeps a fresh position fresh**: the world sent is
the same, and both symbolic states describe the same storage (`StmtRel.store`). This is the case of
local declarations (`CallSourceRun.eval_localStmt`). -/
theorem sent_local {ρ : Val} {E : EraseEnv} {ctx : Context} {rt rt' : Runtime} {S S' : SymState}
    (hrel : StmtRel ρ E ctx rt S) (hrel' : StmtRel ρ E ctx rt' S') (hst : rt'.state = rt.state)
    (h : Sent ctx ρ rt S) : Sent ctx ρ rt' S' := by
  intro slot hs
  rw [hst, h slot hs, ← hrel.store slot hs, ← hrel'.store slot hs, hst]

theorem fresh_local {ρ : Val} {E : EraseEnv} {ctx : Context} {rt rt' : Runtime} {S S' : SymState}
    (hrel : StmtRel ρ E ctx rt S) (hrel' : StmtRel ρ E ctx rt' S') (hst : rt'.state = rt.state)
    (h : Fresh ctx ρ rt S) : Fresh ctx ρ rt' S' :=
  ⟨sent_local hrel hrel' hst h.1, by rw [hst]; exact h.2⟩

/-- info: 'SolidCore.Refinement.Generic.sent_after_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sent_after_call

/-! ## Step 3b: the call statement -/

/-- **Leaving the success body's scope**: a computation that runs as `T`, its result's innermost
scope popped, runs as `T` with its ends' innermost scope popped (as `tryTail` ends). -/
theorem TCallRun.mapS {E : EraseEnv} {ctx : Context} {Q : Val → Runtime → SymState → Prop}
    (hQ : ∀ ρ rt S, Q ρ rt S → Q ρ rt.popScope S.pop) : ∀ (T : TBr) (ρ : Val) {t : SolI Result},
    TCallRun E ctx Q ρ T t →
      TCallRun E ctx Q ρ (T.mapS SymState.pop) (t >>= fun r => pure (r.mapRuntime Runtime.popScope))
  | .br b, ρ, t, ht => by
    obtain ⟨res, rfl, hleaf, hok⟩ := ht
    refine ⟨res.mapRuntime Runtime.popScope, rfl, ?_, ?_⟩
    · simp only [Br.eval_mapS]
      exact hleaf.popScope
    · simp only [Br.eval_mapS]
      exact hok.pop hQ
  | .ite c a b, ρ, t, ht => by
    simp only [TCallRun, TBr.mapS] at ht ⊢
    split
    · rename_i h0
      simp only [h0, ↓reduceIte] at ht
      exact TCallRun.mapS hQ b ρ ht
    · rename_i h0
      simp only [h0, ↓reduceIte] at ht
      exact TCallRun.mapS hQ a ρ ht
  | .call r ws m k, ρ, t, ht => by
    obtain ⟨world, request, kont, rfl, hreq, hsent, hans⟩ := ht
    refine ⟨world, request, fun a => kont a >>= fun r => pure (r.mapRuntime Runtime.popScope),
      by rw [CallNode.bind_request], hreq, hsent, fun resp hsz => ⟨fun hs => ?_, fun hf => ?_⟩⟩
    · exact TCallRun.mapS hQ k _ ((hans resp hsz).1 hs)
    · obtain ⟨rt', hres⟩ := (hans resp hsz).2 hf
      exact ⟨rt'.popScope, by simp only [hres]; rfl⟩

/-- **The call node without a self-dispatch hook**: `CallNode.eval_tryCall` with no condition on the
target, when the context installs no self-dispatch hook (`NoSelfDispatch`): a call to the contract
itself is then an open-world call like any other, as slice 1 requires. -/
theorem eval_tryCallT (n : Nat) (table : FunctionTable) (context : Context) (rt : Runtime)
    (kind : LowLevelCallKind) (tgt cdE valE : Expr) (gasFirst : Bool) (returns : List BindingDecl)
    (cleanups : List AbiCleanup) (succ : Stmt) (catches : List TryCatchClause)
    {tv vv cdv : Value} {rt1 rt2 rt3 : Runtime} {t v : Word} {cd : List Byte}
    (ht : tgt.evalWithRuntimeByContext context rt = .ok (tv, rt1)) (htw : tv.expectWord = .ok t)
    (hv : valE.evalWithRuntimeByContext context rt1 = .ok (vv, rt2)) (hvw : vv.expectWord = .ok v)
    (hc : cdE.evalWithRuntimeByContext context rt2 = .ok (cdv, rt3)) (hcb : cdv.asBytes? = some cd)
    (hnd : context.selfDispatch? = none) :
    Stmt.eval (n + 1) table context rt
        (.tryExternalCall kind tgt cdE valE none gasFirst false returns cleanups succ catches) =
      .request (.external (snapshotWorld context rt3.state)
          (.call (buildCallRequest context kind t cd v none)))
        (fun resp => CallNode.tryTail n table context rt3 returns cleanups succ catches
          (decodeCallResponse resp kind t cd v none) (adoptWorld resp.postWorld context rt3.state)) := by
  rw [Stmt.eval]
  simp only [ht, htw, hv, hvw, hc, hcb, hnd, Option.isSome_none, Bool.and_false, Bool.false_and,
    Bool.or_false, Bool.not_false, Bool.false_eq_true, ite_false]
  simp only [selfDispatchCall, hnd, ite_self, emitLowLevelCall]
  rfl

theorem callStmtT?_spec {s : Stmt} {tgt : Expr} {sel : Nat} {args : List Expr} {x : String}
    {succ : Stmt} (h : callStmtT? s = some (tgt, sel, args, x, succ)) :
    s = .tryExternalCall .call tgt
      (.encode .withSelector (some (.word sel)) [] (List.replicate args.length .uint256) args) (.word 0) none
      false false [⟨x, .uint256, false⟩] [.uint 256] succ [] := by
  unfold callStmtT? at h
  split at h
  · split at h
    · rename_i htys
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at htys
      rw [uintTys_spec htys.1, htys.2]
    · simp at h
  · simp at h

/-! ### The input of a call with word arguments -/
theorem tw_abiEncodeAux_uints (ρ : Val) : ∀ (vs : List WExpr) (off : Nat),
    abiEncodeValuesAux? (List.replicate vs.length Ty.uint256) (vs.map fun e => Value.word (e.eval ρ)) off =
      some (vs.flatMap fun e => storageWordBytes (e.eval ρ), [], off)
  | [], _ => rfl
  | e :: vs, off => by
    have hlt := e.eval_lt ρ
    rw [List.length_cons, List.replicate_succ, List.map_cons]
    simp [abiEncodeValuesAux?, Ty.isDynamicAbi, abiEncodeStaticValue?, tw_abiEncodeAux_uints ρ vs off, abiStaticBytes?, storageWordBytes]

theorem tw_listAbiHeadWords_uints : ∀ (n : Nat),
    Ty.listAbiHeadWords? (List.replicate n Ty.uint256) = some n
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ]
    simp [Ty.listAbiHeadWords?, Ty.abiHeadWords?, tw_listAbiHeadWords_uints n, Ty.isDynamicAbi, Ty.staticAbiHeadWords?, Nat.add_comm]

theorem tw_abiEncode_uints (ρ : Val) (vs : List WExpr) :
    abiEncodeValues? (List.replicate vs.length Ty.uint256) (vs.map fun e => Value.word (e.eval ρ)) =
      some (vs.flatMap fun e => storageWordBytes (e.eval ρ)) := by
  simp [abiEncodeValues?, tw_listAbiHeadWords_uints, tw_abiEncodeAux_uints, bind, Option.bind]

theorem tw_encode_args_eval {ρ : Val} {fields : List StorageField} {ctx : Context} {rt : Runtime}
    {S : SymState} (hrel : ExprRel ρ fields ctx rt S) (sel : Nat) {args : List Expr} {vs : List WExpr}
    (h : eraseExprs fields S args = some ([], vs)) :
    (Expr.encode .withSelector (some (.word sel)) [] (List.replicate args.length .uint256) args).evalWithRuntimeByContext
        ctx rt =
      .ok (.bytes (wordToBytesBE selectorBytes (SolidCore.Solidity.Shared.norm (normWord sel)) ++
        vs.flatMap fun e => storageWordBytes (e.eval ρ)), rt) := by
  have hl := eraseExprs_length h
  have h2 : eraseExprs fields S (.word sel :: args) = some ([], .lit sel :: vs) := by
    simp [eraseExprs, eraseExpr, h]
  have hlist := eval_wordList ρ fields S rt (Expr.evalListFuel · ctx) (Expr.evalFuel · ctx rt)
    (fun _ _ _ => by simp only [Expr.evalListFuel]) (fun _ => by simp only [Expr.evalListFuel])
    (fun n e g v he hn => eval_erase ρ fields ctx rt S hrel e g v n he hn) _ [] _
    (Expr.orderFuel (.word sel) + Expr.listEvalFuel args + 1) h2 (by simp [Expr.listEvalFuel])
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte] at hlist
  simp only [Expr.evalWithRuntimeByContext, Expr.eval, Expr.orderFuel]
  rw [Expr.evalFuel]
  simp only [Expr.orderFuel] at hlist
  rw [hlist, ← hl]
  simp only [List.map_cons, WExpr.eval, bind_done_ok, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept,
    Value.expectWord, materialize_words, tw_abiEncode_uints, pure]
  simp only [EvmCompiler.Simulation.Interaction.pure, bind_done_ok, materialize_words, tw_abiEncode_uints]
  rw [foldExpr_done]
  rfl

theorem tw_bytes_roundtrip (l : List Nat) :
    byteArrayToBytes (bytesToByteArray l) = l.map normByte := by
  simp [byteArrayToBytes, bytesToByteArray, normByte,
    SolidCore.Solidity.Shared.Account.byte]

theorem tw_wordToBytesBE_abi : ∀ (n v : Nat), wordToBytesBE n v = ABI.wordToBytesBE n v
  | 0, _ => rfl
  | n + 1, v => by
    simp only [wordToBytesBE, ABI.wordToBytesBE, tw_wordToBytesBE_abi n (v / 256)]

theorem tw_storageWordBytes_eval (ρ : Val) (e : WExpr) :
    storageWordBytes (e.eval ρ) = (wordOBytes e).map (OByte.eval ρ) := by
  rw [← encodeWord_eval]
  simp [storageWordBytes, ABI.encodeWord, ABI.wordBytes, Solidity.Source.wordBytes, tw_wordToBytesBE_abi, norm_lt (e.eval_lt ρ)]

theorem tw_input_args (ρ : Val) (sel : Nat) (hsel : sel < 2 ^ 32) (vs : List WExpr) :
    byteArrayToBytes (bytesToByteArray ((wordToBytesBE selectorBytes
        (SolidCore.Solidity.Shared.norm (normWord sel)) ++
      vs.flatMap fun e => storageWordBytes (e.eval ρ)).map normByte)) =
      (selBytes sel ++ vs.flatMap wordOBytes).map (OByte.eval ρ) := by
  have h1 := input_selBytes ρ sel hsel
  rw [tw_bytes_roundtrip] at h1
  rw [tw_bytes_roundtrip, List.map_append, List.map_append, List.map_append, h1]
  congr 1
  rw [List.map_flatMap, List.map_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro e _
  rw [tw_storageWordBytes_eval, List.map_map, List.map_map]
  apply List.map_congr_left
  intro b _
  cases b <;> simp [OByte.eval, normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_mod]

/-- The target a request names reads the same address as the call's target. -/
theorem tw_stripAddr_eval (ρ : Val) (t : WExpr) : (stripAddr t).eval ρ % 2 ^ 160 = t.eval ρ % 2 ^ 160 := by
  unfold stripAddr
  split
  · split
    · rename_i hm
      subst hm
      simp only [WExpr.eval, BinOp.eval]
      rw [Nat.mod_eq_of_lt (show 2 ^ 160 - 1 < wordSize by decide), Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide) : _ % 2 ^ 160 < wordSize),
        Nat.mod_mod]
    · rfl
  · rfl

theorem resumed_args (ρ : Val) (m : Nat) (a : TAns) : (ρ.resumed m a).args = (ρ.withAns m a.c).args := rfl

theorem toTAns_len (resp : EvmCompiler.Simulation.CallResponse) :
    (toTAns resp).c.data.length = resp.returnData.size := by
  simp [toTAns, TAns.c, CallNode.byteArrayToBytes_eq]

/-- The answer's size word, after the kept arguments. -/
theorem resumed_size (ρ : Val) (m : Nat) (resp : EvmCompiler.Simulation.CallResponse)
    (hsz : resp.returnData.size < 2 ^ 256) :
    (WExpr.arg m).eval (ρ.resumed m (toTAns resp)) = resp.returnData.size := by
  have e := withAns_size ρ m (toTAns resp).c
  simp only [WExpr.eval, resumed_args, e, toTAns_len, Nat.mod_eq_of_lt hsz]

/-- The answer's first word, after its size word. -/
theorem resumed_word (ρ : Val) (m : Nat) (resp : EvmCompiler.Simulation.CallResponse)
    (h32 : 32 ≤ resp.returnData.size) :
    (WExpr.arg (m + 1)).eval (ρ.resumed m (toTAns resp)) =
      bytesToWordBE ((byteArrayToBytes resp.returnData).map normByte |>.take 32) := by
  have e := withAns_word ρ m (toTAns resp).c (k := 0) (by rw [toTAns_len]; omega)
  simp only [Nat.add_zero, Nat.mul_zero] at e
  simp only [WExpr.eval, resumed_args, e]
  simp only [toTAns, TAns.c]
  rw [wordAt_zero _ (bytes_lt _) (by simp [CallNode.byteArrayToBytes_eq]; omega)]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

/-- **A zero-value call statement runs as its call node.** In a context with no self-dispatch hook,
a call statement of slice 1 whose erasure is a call node sends the node's request from the storage
the writes before it leave (`Sent`, where the statement is fresh), and every answer that fits finishes it: a success as the
node's continuation over the resumed valuation (the decoder's check, then the success body, as
`ih` runs it), a failure with a revert of the callee's return data. -/
theorem tcallRun_callStmt (ρ : Val) (E : EraseEnv) (ctx : Context) (f : Nat) {s : Stmt}
    {S : SymState} {T : TBr} {tgt : Expr} {sel : Nat} {args : List Expr} {x : String} {succ : Stmt}
    {p : TPos} (hcs : callStmtT? s = some (tgt, sel, args, x, succ))
    (h : eraseStmtT E (f + 1) p s S = some T)
    (rt : Runtime) (hrel : StmtRel ρ E ctx rt S) (hctxs : ctx.self = selfAddress)
    (hnd : ctx.selfDispatch? = none)
    (hsent : p.fr = true → Fresh ctx ρ rt S)
    {Q : Val → Runtime → SymState → Prop} (hQ : ∀ ρ rt S, Q ρ rt S → Q ρ rt.popScope S.pop)
    (ih : ∀ ρ' rt' S' k, eraseStmtT E f ⟨true, p.na + 2⟩ succ S' = some k → StmtRel ρ' E ctx rt' S' →
      Fresh ctx ρ' rt' S' → TCallRun E ctx Q ρ' k (Stmt.eval f E.tbl ctx rt' succ)) :
    TCallRun E ctx Q ρ T (Stmt.eval (f + 1) E.tbl ctx rt s) := by
  have hs := callStmtT?_spec hcs
  subst hs
  simp only [eraseStmtT, eraseNodeT, hcs] at h
  split at h
  case isFalse => simp at h
  rename_i hcond
  obtain ⟨hS, hsel, htag, hcm, hfs, hfr, hm⟩ := hcond
  have hW0 := hsent hfr
  split at h
  · rename_i t vs het hvs
    split at h
    case isFalse => simp at h
    split at h
    · rename_i k hk
      simp only [Option.some.injEq] at h
      subst h
      have heval := eval_eq ρ E.fields ctx rt S hrel.expr het
      have ht : tgt.evalWithRuntimeByContext ctx rt = .ok (.word (t.eval ρ), rt) := by
        simp only [Expr.evalWithRuntimeByContext, heval, exprResult, List.any_nil, Bool.false_eq_true,
          ↓reduceIte]
        exact foldExpr_done _ _ _
      have htw : (Value.word (t.eval ρ)).expectWord = .ok (t.eval ρ) := by
        simp [Value.expectWord, norm_word_lt (t.eval_lt ρ)]
      rw [eval_tryCallT f E.tbl ctx rt .call tgt _ (.word 0) false _ _ succ [] ht htw (word0_eval ctx rt)
        rfl (tw_encode_args_eval hrel.expr sel hvs) rfl hnd]
      refine ⟨_, _, _, rfl, ⟨rfl, ?_, ?_, ?_⟩, hW0.1, fun resp hsz => ⟨fun hsucc => ?_, fun hfail => ?_⟩⟩
      · rw [tw_stripAddr_eval]; simp [buildCallRequest, addressToWord_wordToAddress]
      · simp [buildCallRequest, u256ToWord, wordToU256]; rfl
      · exact tw_input_args ρ sel hsel vs
      · have hsz' := resumed_size ρ (p.na) resp hsz
        simp only [CallNode.tryTail, decodeCallResponse, hsucc, ↓reduceIte, normByte_bytes, List.map_cons,
          List.map_nil]
        by_cases hlen : resp.returnData.size < 32
        · have hlen' : (byteArrayToBytes resp.returnData).length < 32 := by
            rw [byteArrayToBytes_eq, List.length_map, List.length_range]; exact hlen
          rw [decode_short _ hlen']
          have hc : (WExpr.bin .lt (.arg (p.na)) (.lit 32)).eval
              (ρ.resumed (p.na) (toTAns resp)) ≠ 0 := by
            show (if (WExpr.arg _).eval _ < (32 : Nat) % wordSize then 1 else 0) % wordSize ≠ 0
            rw [hsz', if_pos (by rw [Nat.mod_eq_of_lt (by decide)]; exact hlen)]
            decide
          simp only [TCallRun, hc, ↓reduceIte, Br.eval]
          exact ⟨_, rfl, rfl, trivial⟩
        · have h32 : 32 ≤ resp.returnData.size := by omega
          have hlen' : 32 ≤ (byteArrayToBytes resp.returnData).length := by
            rw [byteArrayToBytes_eq, List.length_map, List.length_range]; exact h32
          rw [decode_word _ hlen']
          simp only [normByte_bytes]
          have hw1 := resumed_word ρ (p.na) resp h32
          simp only [normByte_bytes] at hw1
          generalize hwd : bytesToWordBE (List.take 32 (byteArrayToBytes resp.returnData)) = w at hw1 ⊢
          have hwlt : w < 2 ^ 256 := by rw [← hwd]; exact Nat.mod_lt _ (by decide)
          have hacc : AbiCleanups.acceptOrUnspecified [AbiCleanup.uint 256] [Value.word w] = true := by
            have : AbiCleanups.accept [AbiCleanup.uint 256] [Value.word w] = true := by
              simp [AbiCleanups.accept, AbiCleanup.accepts, SolidCore.Solidity.Shared.norm]
              exact decide_eq_true (Nat.mod_lt w (by decide : 0 < Solidity.Shared.wordModulus))
            simp [AbiCleanups.acceptOrUnspecified, this]
          have hbind : BindingDecl.bindArgs? [{ name := x, ty := Ty.uint256 }] [Value.word w] =
              some [(x, Value.word w)] := by
            simp [BindingDecl.bindArgs?, BindingDecl.bindArg?, Ty.coerceValue?, SolidCore.Solidity.Shared.norm,
              Nat.mod_eq_of_lt hwlt]
          simp only [hacc, hbind, ↓reduceIte]
          have hc : (WExpr.bin .lt (.arg (p.na)) (.lit 32)).eval
              (ρ.resumed (p.na) (toTAns resp)) = 0 := by
            show (if (WExpr.arg _).eval _ < (32 : Nat) % wordSize then 1 else 0) % wordSize = 0
            rw [hsz', if_neg (by rw [Nat.mod_eq_of_lt (by decide)]; omega)]
            rfl
          simp only [TCallRun, hc, ↓reduceIte]
          exact TCallRun.mapS hQ k _ (ih _ _ _ k hk
            (stmtRel_after_call hrel hS hm hcm hfs hctxs htag resp _ hw1)
            (fresh_after_call ctx ρ _ resp rt _ _ S x))
      · simp only [CallNode.tryTail, decodeCallResponse, hfail, Bool.false_eq_true, ↓reduceIte,
          findMatch_nil, normByte_bytes]
        exact ⟨_, rfl⟩
    · simp at h
  · simp at h

/-! ## Step 3d: statement lists -/

/-- **A statement list with calls runs as its erasure**, given that each statement does: the normal
ends carry `Sent` when the list leaves the next statement fresh (`frAfter` folded over it). -/
theorem tcallRun_seq {E : EraseEnv} {ctx : Context} {f : Nat}
    (hT : ∀ p s S T rt ρ, eraseStmtT E f p s S = some T → StmtRel ρ E ctx rt S →
      (p.fr = true → Fresh ctx ρ rt S) →
      TCallRun E ctx (fun ρ' rt' S' => (frAfter f p s).fr = true → Fresh ctx ρ' rt' S') ρ T
        (Stmt.eval f E.tbl ctx rt s)) :
    ∀ (ss : List Stmt) p S T rt ρ, eraseSeqT (eraseStmtT E f) (frAfter f) p ss S = some T →
      StmtRel ρ E ctx rt S → (p.fr = true → Fresh ctx ρ rt S) →
      TCallRun E ctx (fun ρ' rt' S' => (ss.foldl (frAfter f) p).fr = true → Fresh ctx ρ' rt' S') ρ T
        (Stmt.evalList f E.tbl ctx rt ss)
  | [], p, S, T, rt, ρ, h, hrel, hsent => by
    simp only [eraseSeqT, Option.some.injEq] at h
    subst h
    rw [evalList_nil]
    exact ⟨.normal rt, rfl, hrel, hsent⟩
  | s :: rest, p, S, T, rt, ρ, h, hrel, hsent => by
    simp only [eraseSeqT, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, hbind⟩ := h
    rw [evalList_cons]
    refine TCallRun.bind ?_ ?_ ?_ b ρ (hT p s S b rt ρ hb hrel hsent) hbind
    · intro ρ' res S1 T'' hleaf hok hrest
      cases res with
      | normal rt1 =>
        exact tcallRun_seq hT rest (frAfter f p s) S1 T'' rt1 ρ' hrest hleaf hok
      | _ => simp only [LeafRel] at hleaf
    · intro ρ' res l hl hleaf
      cases res with
      | normal rt1 => cases l <;> simp only [LeafRel] at hleaf; exact absurd rfl (hl _)
      | returned rt1 vs => exact ⟨_, rfl, hleaf⟩
      | reverted rt1 d => exact ⟨_, rfl, hleaf⟩
      | _ => cases l <;> simp only [LeafRel] at hleaf
    · intro rt' d
      exact ⟨rt', rfl⟩

/-- info: 'SolidCore.Refinement.Generic.tcallRun_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tcallRun_seq

/-- info: 'SolidCore.Refinement.Generic.tcallRun_callStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tcallRun_callStmt

/-! ## Step 4a: the function's entry -/

/-- The storage the writes leave reads a word in every slot. -/
theorem Writes.store_lt {ρ : Val} (hρ : ρ.Ok) : ∀ (ws : Writes) (n : Nat), Writes.store ρ ws n < wordSize
  | [], n => hρ.word n
  | (k, e) :: rest, n => by
    simp only [Writes.store]
    split
    · exact WExpr.eval_lt ρ e
    · exact Writes.store_lt hρ rest n

/-- **At a function's entry the first position is fresh**: SolidCore marks the entry state mutated
(`CallSourceRun.call_entry_state`), so the world a call would be sent with is built from the state,
whose slots the symbolic state describes. -/
theorem sent_entry {ρ : Val} {E : EraseEnv} {ctx : Context} {rt : Runtime} {S : SymState}
    (hrel : StmtRel ρ E ctx rt S) (hctxs : ctx.self = selfAddress) (hwf : StorageMap.WF rt.state.storage)
    (hmut : rt.state.envWorld? = none ∨ rt.state.worldMutatedSinceAdoption = true) : Sent ctx ρ rt S := by
  intro slot hs
  rw [sent_storage hctxs _ hwf hmut slot, hrel.store slot hs]
  exact Nat.mod_eq_of_lt (Writes.store_lt hrel.ok _ _)

/-- info: 'SolidCore.Refinement.Generic.sent_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sent_entry

/-! ## Step 3e': statements that keep a position fresh -/
theorem tw_eraseIntCleaned_wordRhs {S : SymState} {e : Expr} (h : wordRhs e = true) :
    eraseIntCleaned S e = none := by
  cases e with
  | castOp k b a => cases k <;> simp_all [wordRhs, eraseIntCleaned]
  | _ => simp_all [wordRhs, eraseIntCleaned]

theorem tw_eraseB32_wordRhs {fields : List StorageField} {S : SymState} {e : Expr} (h : wordRhs e = true) :
    eraseB32 fields S e = none := by
  cases he : eraseB32 fields S e with
  | none => rfl
  | some v =>
    obtain ⟨x, rfl⟩ := eraseB32_keccak he
    simp [wordRhs] at h

theorem tw_encTupEff_wordRhs {fields : List StorageField} {S : SymState} {e : Expr} (h : wordRhs e = true) :
    encTupEff? fields S e = none := by
  unfold encTupEff?
  split
  · simp [wordRhs] at h
  · rfl

theorem tw_eval_assignVar_state {ρ : Val} {E : EraseEnv} {ctx : Context} {n : Nat} {x : String} {e : Expr}
    {S : SymState} {b : Br} (hw : wordRhs e = true)
    (h : eraseStmt E (n + 1) (.assign (.var x) e) S = some b) {rt : Runtime} (hrel : StmtRel ρ E ctx rt S)
    {rt' : Runtime} (hev : Stmt.eval (n + 1) E.tbl ctx rt (.assign (.var x) e) = .done (.ok (.normal rt'))) :
    rt'.state = rt.state := by
  by_cases hxi : S.tags.get x = .int
  · simp [eraseStmt, hxi, tw_eraseIntCleaned_wordRhs hw] at h
  by_cases hxb : S.tags.get x = .bytes32
  · simp [eraseStmt, hxi, hxb, tw_eraseB32_wordRhs hw, tw_encTupEff_wordRhs hw] at h
  simp only [eraseStmt, hxi, hxb, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨⟨gs, v⟩, he, L', hL', rfl⟩ := h
  obtain ⟨hxw, hL⟩ := SymState.setW_spec hL'
  obtain ⟨old, hold⟩ := Scopes.get?_of_set hL
  have hx : rt.lookupLocal? x = some (.word (old.eval ρ)) :=
    hrel.expr.locals x old (by simp [SymState.word?, hxw, hold])
  have hmem : rt.lookupMemoryRef? x = none := by simp [Runtime.lookupMemoryRef?, hx]
  have hbase : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hx]
  have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
  have hres : LValue.resolveWithRuntime (.var x) ctx rt = .done (.ok (.local x, rt)) := by
    simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel,
      Expr.resolveLValueFuel, hbase, hx]
    rfl
  have hassign : rt.assignLocal? x (.word (v.eval ρ)) =
      some { rt with locals := L'.map (frameOfT ρ S.tags) } :=
    assignLocal_word hrel.frames hxw hL
  rw [Stmt.eval] at hev
  simp only [LValue.wantsMemoryRefRhs, hmem, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, heval, caught_exprResult] at hev
  by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
  · simp only [hg, ↓reduceIte] at hev
    split at hev
    · simp [wordRhs] at hw
    · simp only [bind_done_ok] at hev
      cases hev
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hev
    split at hev
    · simp [wordRhs] at hw
    · simp only [bind_done_ok, hres, caught_done_ok, ResolvedLValue.write, hassign,
        ResolvedLValue.asStoragePath?, ite_self] at hev
      simp only [pure, EvmCompiler.Simulation.Interaction.pure, EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq, Result.normal.injEq] at hev
      rw [← hev]

theorem tw_eval_assignStorage_state {ρ : Val} {E : EraseEnv} {ctx : Context} {n : Nat} {x : String}
    {e : Expr} {S : SymState} {b : Br} (h : eraseStmt E (n + 1) (.assign (.storage x) e) S = some b)
    {rt : Runtime} (hrel : StmtRel ρ E ctx rt S) {rt' : Runtime}
    (hev : Stmt.eval (n + 1) E.tbl ctx rt (.assign (.storage x) e) = .done (.ok (.normal rt'))) :
    ∃ k w, rt'.state = rt.state.storeSlot k w := by
  have hres : LValue.resolveWithRuntime (.storage x) ctx rt =
      .done (.ok (.storageField x, rt)) := by
    simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel,
      Expr.resolveLValueFuel]
    rfl
  have byWrite : ∀ {gs v}, eraseExpr E.fields S e = some (gs, v) →
      ∀ {k w}, (∀ sx, rt.storeStorageFieldWithDeepClear ctx x (.word (v.eval ρ)) sx =
        .ok { rt with state := rt.state.storeSlot k w }) →
      ∃ k w, rt'.state = rt.state.storeSlot k w := by
    intro gs v he k w write
    have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
    rw [Stmt.eval] at hev
    simp only [LValue.wantsMemoryRefRhs, Bool.false_eq_true, ↓reduceIte, heval, caught_exprResult] at hev
    by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
    · simp only [hg, ↓reduceIte, bind_done_ok] at hev
      cases hev
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, bind_done_ok, hres, caught_done_ok,
        ResolvedLValue.write, write, ite_self] at hev
      simp only [pure, EvmCompiler.Simulation.Interaction.pure, EvmCompiler.Simulation.Interaction.done.injEq,
        Except.ok.injEq, Result.normal.injEq] at hev
      exact ⟨_, _, by rw [← hev]⟩
  cases hk : storeFieldOf? E.fields x with
  | some p =>
    obtain ⟨k, off, bytes⟩ := p
    simp only [eraseStmt, hk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨gs, v⟩, he, _⟩ := h
    obtain ⟨f, hfx, rfl, rfl, rfl⟩ := storeFieldOf?_spec hrel.fields hk
    exact byWrite he (hrel.storeField_w hfx v)
  | none =>
    simp only [eraseStmt, hk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨k, off⟩, hkb, ⟨gs, v⟩, he, h⟩ := h
    split at h
    case isFalse => simp at h
    rename_i hb
    obtain ⟨f, hfx, rfl, rfl⟩ := boolFieldOf?_spec hrel.fields hkb
    exact byWrite he (hrel.bool_w hfx v (Nat.le_trans (bound_sound hrel.facts v) hb))

/-- A word local declared with an initializer changes no state. -/
theorem tw_eval_varDecl_state {ρ : Val} {E : EraseEnv} {ctx : Context} {n : Nat} {ty : Ty} {x : String}
    {e : Expr} {S : SymState} {b : Br} (hw : wordTy ty = true)
    (h : eraseStmt E (n + 1) (.varDecl ty x (some e)) S = some b) {rt : Runtime} (hrel : StmtRel ρ E ctx rt S)
    {rt' : Runtime} (hev : Stmt.eval (n + 1) E.tbl ctx rt (.varDecl ty x (some e)) = .done (.ok (.normal rt'))) :
    rt'.state = rt.state := by
  by_cases hxw : S.tags.get x = .word
  swap
  · cases ty <;> simp_all [eraseStmt, wordTy, b32Ty]
  simp only [eraseStmt, hw, hxw, and_self, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨⟨gs, v⟩, he, rfl⟩ := h
  have heval := eval_eq ρ E.fields ctx rt S hrel.expr he
  rw [Stmt.eval] at hev
  simp only [heval, caught_exprResult] at hev
  by_cases hg : gs.any (fun g => g.eval ρ != 0) = true
  · simp only [hg, ↓reduceIte, bind_done_ok] at hev
    cases hev
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, bind_done_ok, (wordTy_coerce hw _).1] at hev
    simp only [pure, EvmCompiler.Simulation.Interaction.pure, EvmCompiler.Simulation.Interaction.done.injEq,
      Except.ok.injEq, Result.normal.injEq] at hev
    rw [← hev]
    rfl

/-- **A statement that keeps the position fresh keeps it** (`keepStmt`): a word assignment to a local
changes no state; after an assignment to a storage field SolidCore marks its state mutated, so it
sends the world it rebuilds from its state, and the state's storage map stays well formed. -/
theorem fresh_keep {ρ : Val} {E : EraseEnv} {ctx : Context} {f : Nat} {s : Stmt} {S S' : SymState}
    {b : Br} (hk : keepStmt s = true) (hb : eraseStmt E (f + 1) s S = some b) {rt rt' : Runtime}
    (hrel : StmtRel ρ E ctx rt S) (hrel' : StmtRel ρ E ctx rt' S')
    (hev : Stmt.eval (f + 1) E.tbl ctx rt s = .done (.ok (.normal rt'))) (hfr : Fresh ctx ρ rt S)
    (hctxs : ctx.self = selfAddress) : Fresh ctx ρ rt' S' := by
  cases s with
  | assign lv e =>
    cases lv with
    | var x =>
      exact fresh_local hrel hrel' (tw_eval_assignVar_state (by simpa [keepStmt] using hk) hb hrel hev) hfr
    | storage x =>
      obtain ⟨k, w, hst⟩ := tw_eval_assignStorage_state hb hrel hev
      have hwf : StorageMap.WF rt'.state.storage := by
        rw [hst]; exact CallNode.wf_insertLoop _ hfr.2 k w
      exact ⟨sent_entry hrel' hctxs hwf (Or.inr (by rw [hst]; rfl)), hwf⟩
    | _ => simp [keepStmt] at hk
  | varDecl ty x init =>
    cases init with
    | none => simp [keepStmt] at hk
    | some e =>
      exact fresh_local hrel hrel' (tw_eval_varDecl_state (by simpa [keepStmt] using hk) hb hrel hev) hfr
  | _ => simp [keepStmt] at hk

/-- info: 'SolidCore.Refinement.Generic.fresh_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fresh_keep

/-! ## Step 3e: the statement theorem -/

/-- **A statement with calls runs as its erasure.** In a context with no self-dispatch hook, every
statement whose erasure succeeds runs as its trace branch, from a runtime the symbolic state
describes and, where the statement is fresh, whose sent world holds the state's storage; its normal
ends carry the same where the next statement is fresh. -/
theorem eval_stmtT {E : EraseEnv} {ctx : Context} (hctxs : ctx.self = selfAddress)
    (hnd : ctx.selfDispatch? = none) :
    ∀ f p s S T rt ρ, eraseStmtT E f p s S = some T → StmtRel ρ E ctx rt S →
      (p.fr = true → Fresh ctx ρ rt S) →
      TCallRun E ctx (fun ρ' rt' S' => (frAfter f p s).fr = true → Fresh ctx ρ' rt' S') ρ T
        (Stmt.eval f E.tbl ctx rt s)
  | 0, _, _, _, _, _, _, h, _, _ => by simp [eraseStmtT] at h
  | f + 1, p, s, S, T, rt, ρ, h, hrel, hsent => by
    have ih := eval_stmtT (E := E) hctxs hnd f
    by_cases hb : ∃ ss, s = .block ss
    · obtain ⟨ss, rfl⟩ := hb
      simp only [eraseStmtT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨b, hb', rfl⟩ := h
      rw [CallNode.eval_block]
      exact TCallRun.mapS (fun _ _ _ hq hf => (hq hf).pop) b ρ
        (tcallRun_seq ih ss p S.push b rt.pushScope ρ hb' hrel.pushScope hsent)
    · have hnb : ∀ ss, s ≠ .block ss := fun ss e => hb ⟨ss, e⟩
      have h' := h
      rw [eraseStmtT_node hnb] at h'
      rw [frAfter_node hnb]
      cases hc : callStmtT? s with
      | some q =>
        obtain ⟨tgt, sel, args, x, succ⟩ := q
        have hnl : localStmt s = false := by rw [callStmtT?_spec hc]; rfl
        have hnk : keepStmt s = false := by rw [callStmtT?_spec hc]; rfl
        have hfr : frNode (frAfter f) p s = frAfter f ⟨true, p.na + 2⟩ succ := by
          simp [frNode, hnl, hnk, hc]
        rw [hfr]
        exact tcallRun_callStmt ρ E ctx f hc h rt hrel hctxs hnd hsent (fun _ _ _ hq hf => (hq hf).pop)
          (fun ρ' rt' S' k hk hr hs => ih ⟨true, p.na + 2⟩ succ S' k rt' ρ' hk hr (fun _ => hs))
      | none =>
        simp only [eraseNodeT, hc, Option.map_eq_some_iff] at h'
        obtain ⟨b, hb2, rfl⟩ := h'
        by_cases hl : localStmt s = true
        · obtain ⟨rt', hrt', hst⟩ := eval_localStmt f E.tbl ctx rt s hl
          obtain ⟨res, hres, hleaf⟩ := eval_stmt ρ E ctx (f + 1) s S b hb2 rt hrel
          rw [hrt'] at hres
          cases hres
          refine ⟨_, hrt', hleaf, ?_⟩
          generalize hl2 : b.eval ρ = l at hleaf ⊢
          cases l with
          | normal S' =>
            simp only [LeafOK]
            intro hf
            simp only [frNode, hl, Bool.true_or, ↓reduceIte] at hf
            exact fresh_local hrel hleaf hst (hsent hf)
          | returned _ _ _ => trivial
          | reverted _ | raised _ => trivial
        · by_cases hk : keepStmt s = true
          · have hfp : frNode (frAfter f) p s = p := by simp [frNode, hk]
            obtain ⟨res, hres, hleaf⟩ := eval_stmt ρ E ctx (f + 1) s S b hb2 rt hrel
            refine ⟨res, hres, hleaf, ?_⟩
            generalize hl2 : b.eval ρ = l at hleaf ⊢
            cases l with
            | normal S' =>
              cases res with
              | normal rt' =>
                simp only [LeafOK]
                intro hf
                rw [hfp] at hf
                exact fresh_keep hk hb2 hrel hleaf hres (hsent hf) hctxs
              | _ => simp only [LeafRel] at hleaf
            | returned _ _ _ => exact LeafOK.of_not_normal (fun _ h => by cases h)
            | reverted _ | raised _ => exact LeafOK.of_not_normal (fun _ h => by cases h)
          · have hfa : (frNode (frAfter f) p s).fr = false := by simp [frNode, hl, hk, hc]
            exact tcallRun_plain hb2 hrel (fun _ _ _ hf => by rw [hfa] at hf; cases hf)

/-- info: 'SolidCore.Refinement.Generic.eval_stmtT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_stmtT

/-! ## Step 4b: finishing the call -/

/-- **A body that ends as a leaf finishes the call as the leaf's tree, rolled back to the call's
storage on failure**: `CallSourceRun.finish_leaf` with the valuation `ρ` of the end (after any
calls, so its storage is the resumed one) separate from the call's storage `σ` (`ρ0`), which a
failed call shows. SolidCore's observable shows only the contract's own logs. -/
theorem finish_leafT {c : SolidCore.Solidity.TypeCheck.CheckedContract} {fn : FunctionDef} {ρ ρ0 : Val}
    {K : Facts} {σ : List (Nat × Nat)} (hρ0 : ρ0.store = slotValue σ)
    {ctx : Context} {st0 : SolidCore.Solidity.Source.State} {r : Result} {l : Leaf} {T' : Tree}
    (hleaf : LeafRel ρ { envOf c.core with facts := K } ctx r l) (hT' : leafTree fn K l = some T')
    (call : Call) (hcs : call.storage = σ) :
    Option.map (Source.observe call) (finishCall c.core fn (some (fn.callBodyResult st0 r))) =
      some (rollback ρ0 (T'.eval ρ)).obs := by
  simp only [finishCall]
  cases l with
  | normal S =>
    cases r <;> simp only [LeafRel] at hleaf
    rename_i rt
    have hK : K.Hold ρ := hleaf.facts
    have hρok : ρ.Ok := hleaf.ok
    simp only [leafTree, Option.bind_eq_bind, Option.bind_eq_some_iff] at hT'
    obtain ⟨ws, hws, hT'⟩ := hT'
    split at hT'
    case isFalse => simp at hT'
    rename_i hok
    simp only [Option.some.injEq] at hT'
    subst hT'
    simp only [FunctionDef.callBodyResult, FunctionDef.collectReturns, collectReturnBindings,
      collect_vals ρ rt S hK hleaf fn.returns ws hok hws, untag_vals ρ _ ws hK hok,
      encode_vals ρ hK fn.returns _ ws hok, bind, Option.bind, Option.map_some]
    simp only [Source.observe, rollback, Tree.eval, Res.obs, ↓reduceIte, logEntries_map,
      hleaf.logs, Option.some.injEq, Observable.mk.injEq, true_and]
    funext slot
    exact loadSlot_eq _ S.writes ρ hρok hleaf.store slot
  | returned S vs ts =>
    cases r <;> simp only [LeafRel] at hleaf
    rename_i rt vals
    obtain ⟨hst', rfl⟩ := hleaf
    have hK : K.Hold ρ := hst'.facts
    have hρok : ρ.Ok := hst'.ok
    by_cases hv : vs = []
    · subst hv
      simp only [retVals_nil_vals]
      simp only [leafTree, if_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hT'
      obtain ⟨ws, hws, hT'⟩ := hT'
      split at hT'
      case isFalse => simp at hT'
      rename_i hok
      simp only [Option.some.injEq] at hT'
      subst hT'
      simp only [FunctionDef.callBodyResult, List.map_nil, List.isEmpty_nil, if_true,
        FunctionDef.collectReturns, collectReturnBindings,
        collect_vals ρ rt S hK hst' fn.returns ws hok hws, untag_vals ρ _ ws hK hok,
        encode_vals ρ hK fn.returns _ ws hok, bind, Option.bind, Option.map_some]
      simp only [Source.observe, rollback, Tree.eval, Res.obs, ↓reduceIte, logEntries_map,
        hst'.logs, Option.some.injEq, Observable.mk.injEq, true_and]
      funext slot
      exact loadSlot_eq _ S.writes ρ hρok hst'.store slot
    · simp only [leafTree, hv, if_false] at hT'
      split at hT'
      case isFalse => simp at hT'
      rename_i hok
      simp only [Option.some.injEq] at hT'
      subst hT'
      have hne : (retVals ρ ts vs).isEmpty = false := by
        cases vs with
        | nil => exact absurd rfl hv
        | cons _ _ => cases ts <;> rfl
      simp only [FunctionDef.callBodyResult, hne, Bool.false_eq_true, if_false,
        FunctionDef.coerceReturnValues, coerceReturnBindings,
        coerce_vals ρ rt hK fn.returns ts vs hok, untag_vals ρ ts vs hK hok,
        encode_vals ρ hK fn.returns ts vs hok, bind, Option.bind, Option.map_some]
      simp only [Source.observe, rollback, Tree.eval, Res.obs, ↓reduceIte, logEntries_map,
        hst'.logs, Option.some.injEq, Observable.mk.injEq, true_and]
      funext slot
      exact loadSlot_eq _ S.writes ρ hρok hst'.store slot
  | raised _ => simp [leafTree] at hT'
  | reverted p =>
    cases r <;> simp only [LeafRel] at hleaf
    subst hleaf
    cases p with
    | empty =>
      simp only [leafTree, Option.some.injEq] at hT'
      subst hT'
      simp [FunctionDef.callBodyResult, RevertData.untagFixedBytes, Fail.data,
        ABI.Contract.encodeRevertData?, Source.observe, rollback, Tree.eval, Res.obs, hρ0, hcs]
    | panic c =>
      simp only [leafTree, Option.some.injEq] at hT'
      subst hT'
      simp [FunctionDef.callBodyResult, RevertData.untagFixedBytes, Fail.data, encode_panic ρ,
        Source.observe, rollback, Tree.eval, Res.obs, hρ0, hcs]
    | error m =>
      simp only [leafTree, Option.map_eq_some_iff] at hT'
      obtain ⟨bs, hbs, rfl⟩ := hT'
      simp [FunctionDef.callBodyResult, RevertData.untagFixedBytes, Fail.data, encode_error ρ _ hbs,
        Source.observe, rollback, Tree.eval, Res.obs, hρ0, hcs]

/-- info: 'SolidCore.Refinement.Generic.finish_leafT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finish_leafT

/-! ## Step 4c: the callee of a run -/

/-- The answers to the external calls of a transcript, in order. -/
def callAnswers : List Interaction.Exchange → List EvmCompiler.Simulation.CallResponse
  | [] => []
  | ⟨.external _ (.call _), a⟩ :: rest => a :: callAnswers rest
  | _ :: rest => callAnswers rest

theorem callAnswers_append : ∀ (a b : List Interaction.Exchange),
    callAnswers (a ++ b) = callAnswers a ++ callAnswers b
  | [], _ => rfl
  | ⟨.resource _, _⟩ :: a, b => callAnswers_append a b
  | ⟨.external _ (.call _), _⟩ :: a, b => by
    simp only [List.cons_append, callAnswers, callAnswers_append a b]
    rfl
  | ⟨.external _ (.create _), _⟩ :: a, b => callAnswers_append a b

/-- **The callee of a run**: the `n`-th call is answered with the run's `n`-th answer (the trace
tree reads its callee only at the requests a path reaches, in order). -/
def calleeOf (rs : List EvmCompiler.Simulation.CallResponse) : TCallee := fun th _ _ =>
  match rs[th.length]? with
  | some resp => toTAns resp
  | none => ⟨false, [], fun _ => 0⟩

theorem calleeOf_at {rs : List EvmCompiler.Simulation.CallResponse} {th : List (CReqV × TAns)}
    {resp : EvmCompiler.Simulation.CallResponse} (h : rs[th.length]? = some resp) (q : CReqV) (st : Nat → Nat) :
    calleeOf rs th q st = toTAns resp := by
  simp only [calleeOf, h]

/-- Rolling back twice is rolling back to the outer storage. -/
theorem rollback_rollback (ρ0 ρ : Val) (R : Res) : rollback ρ0 (rollback ρ R) = rollback ρ0 R := by
  unfold rollback
  by_cases h : R.success <;> simp [h]

/-- A failed call's bubble, rolled back, is the bubble over the outer storage. -/
theorem rollback_bubble (ρ0 ρ : Val) (a : CAns) : rollback ρ0 (bubbleRes ρ a) = bubbleRes ρ0 a := by
  simp [rollback, bubbleRes]

/-- **A run with calls finishes as its trace tree under the run's callee.** A computation that
runs as the trace branch `T` (from the valuation `ρ`, after the calls the trace-tree history `th`
records), folded by an answerer whose call answers fit, finishes the call as the trace tree of `T`
evaluated with the run's own answers as the callee, rolled back to the call's storage on failure. -/
theorem fold_finish {c : SolidCore.Solidity.TypeCheck.CheckedContract} {fn : FunctionDef} {K : Facts}
    {ctx : Context} {Q : Val → Runtime → SymState → Prop} {ans : Ans} {ρ0 : Val} {σ : List (Nat × Nat)}
    (hρ0 : ρ0.store = slotValue σ) {st0 : SolidCore.Solidity.Source.State} (call : Call)
    (hcs : call.storage = σ)
    (hfit : ∀ h w q (resp : EvmCompiler.Simulation.CallResponse),
      ans h (.external w (.call q)) = some resp → resp.returnData.size < 2 ^ 256) :
    ∀ (T : TBr) {T' : TTree} (ρ : Val) (th : List (CReqV × TAns)) (h : List Interaction.Exchange)
      {t : SolI Result} {res : Result} {h' : List Interaction.Exchange},
      TCallRun { envOf c.core with facts := K } ctx Q ρ T t → T.toTree fn K = some T' →
      Trace.foldAnsT ans h t = some (res, h') → th.length = (callAnswers h).length →
      Option.map (Source.observe call) (finishCall c.core fn (some (fn.callBodyResult st0 res))) =
        some (rollback ρ0 (TTree.eval (calleeOf (callAnswers h')) th ρ T')).obs
  | .br b, T', ρ, th, h, t, res, h', ht, hT, hf, _ => by
    obtain ⟨r0, rfl, hleaf, -⟩ := ht
    simp only [Trace.foldAnsT, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp only [TBr.toTree, Option.map_eq_some_iff] at hT
    obtain ⟨tr, htr, rfl⟩ := hT
    obtain ⟨T2, hT2, he⟩ := brTree_eval fn K ρ b tr htr
    rw [finish_leafT hρ0 hleaf hT2 call hcs]
    simp only [TTree.eval, he]
  | .ite c' a b, T', ρ, th, h, t, res, h', ht, hT, hf, hl => by
    simp only [TCallRun] at ht
    simp only [TBr.toTree, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨a', ha, b', hb, rfl⟩ := hT
    by_cases h0 : c'.eval ρ = 0
    · simp only [h0, ↓reduceIte] at ht
      simp only [TTree.eval, h0, ↓reduceIte]
      exact fold_finish (st0 := st0) hρ0 call hcs hfit b ρ th h ht hb hf hl
    · simp only [h0, ↓reduceIte] at ht
      simp only [TTree.eval, h0, ↓reduceIte]
      exact fold_finish (st0 := st0) hρ0 call hcs hfit a ρ th h ht ha hf hl
  | .call r ws m k, T', ρ, th, h, t, res, h', ht, hT, hf, hl => by
    obtain ⟨world, request, kont, rfl, -, -, hans⟩ := ht
    simp only [TBr.toTree, Option.map_eq_some_iff] at hT
    obtain ⟨k', hk, rfl⟩ := hT
    simp only [Trace.foldAnsT] at hf
    cases hq : ans h (.external world (.call request)) with
    | none => rw [hq] at hf; cases hf
    | some resp =>
      rw [hq] at hf
      simp only at hf
      have hsz := hfit h world request resp hq
      obtain ⟨rest, hrest⟩ := Trace.foldAnsT_prefix ans _ _ _ _ hf
      have hat : (callAnswers h')[th.length]? = some resp := by
        rw [hrest, callAnswers_append, callAnswers_append, hl]
        simp only [callAnswers, List.append_assoc]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      simp only [TTree.eval, calleeOf_at hat]
      by_cases hs : resp.success = true
      · have hok : (toTAns resp).ok = true := hs
        simp only [hok, ↓reduceIte, rollback_rollback]
        have ih := fold_finish (st0 := st0) hρ0 call hcs hfit k (ρ.resumed m (toTAns resp))
          (th ++ [(r.eval ρ, toTAns resp)]) (h ++ [⟨.external world (.call request), resp⟩])
          ((hans resp hsz).1 hs) hk hf (by simp [callAnswers_append, callAnswers, hl]; rfl)
        exact ih
      · have hok : (toTAns resp).ok = false := by show resp.success = false; simpa using hs
        simp only [hok, Bool.false_eq_true, ↓reduceIte, rollback_bubble]
        obtain ⟨rt', hkont⟩ := (hans resp hsz).2 (by simpa using hs)
        rw [hkont] at hf
        simp only [Trace.foldAnsT, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, -⟩ := hf
        exact finish_bubble c.core fn hρ0 st0 rt' resp call hcs

/-- info: 'SolidCore.Refinement.Generic.fold_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fold_finish

/-! ## Step 4d: the argument checks -/

/-- **The argument checks of a trace tree**, as `CallStage.paramGuardsC_eval`: on clean argument
words the tree inside them, otherwise a revert that changes nothing. -/
theorem paramGuardsT_eval (ρ : Val) (A : TCallee) (th : List (CReqV × TAns)) (T : TTree)
    (hρ : ∀ a ∈ ρ.args, a < wordSize) : ∀ (ws : List Nat) (i : Nat),
      (paramGuardsT ws i T).eval A th ρ =
        if argsClean ws (ρ.args.drop i) then T.eval A th ρ
        else { success := false, output := [], logs := [], store := ρ.store }
  | [], i => by simp [paramGuardsT, argsClean]
  | w :: ws, i => by
    rw [argsClean_drop ρ hρ, paramGuardsT]
    have ih := paramGuardsT_eval ρ A th T hρ ws (i + 1)
    split
    · rename_i hw
      simp only [TTree.eval, eval_gt_bound ρ _ (show w < wordSize by omega), ih,
        argOk_lt _ (show w < wordSize by omega)]
      by_cases h : (WExpr.arg i).eval ρ ≤ w <;> simp [h, Tree.eval]
    · rename_i hw
      split
      · rename_i hb
        simp only [TTree.eval, ih, argOk_eq, show ¬ w < wordSize by omega, ↓reduceIte, hb, and_self]
        by_cases h : sextNat (w - wordSize) ((WExpr.arg i).eval ρ) = (WExpr.arg i).eval ρ
        · simp [h, (eval_sextGuard ρ hb (.arg i)).mpr h]
        · have h0 : ¬ (sextGuard (w - wordSize) (.arg i)).eval ρ = 0 :=
            fun h' => h ((eval_sextGuard ρ hb _).mp h')
          simp [h, h0, Tree.eval]
      · rename_i hb
        split
        · rename_i hn
          simp only [TTree.eval, ih, argOk_eq, show ¬ w < wordSize by omega, ↓reduceIte, hb, hn, and_self]
          by_cases h : (WExpr.arg i).eval ρ % 2 ^ (8 * (32 - (w - 2 * wordSize))) = 0
          · simp [h, (eval_bnGuard ρ hn (.arg i)).mpr h]
          · have h0 : ¬ (bnGuard (w - 2 * wordSize) (.arg i)).eval ρ = 0 :=
              fun h' => h ((eval_bnGuard ρ hn _).mp h')
            simp [h, h0, Tree.eval]
        · rename_i hn
          have hok : argOk w ((WExpr.arg i).eval ρ) = true := by
            have := WExpr.eval_lt ρ (.arg i)
            rw [argOk_eq]
            split
            · simp; omega
            · simp [hb, hn]
          simp [ih, hok]

/-! ## Step 4e: the source side of a call -/

theorem foldAns_map {α β : Type} (ans : Ans) (f : α → β) : ∀ (t : SolI α) (h : List Interaction.Exchange),
    foldAns ans h (f <$> t) = (foldAns ans h t).map f := by
  intro t
  induction t with
  | done r => intro h; cases r <;> rfl
  | request q k ih =>
    intro h
    rw [CallNode.map_request]
    simp only [foldAns]
    cases ans h q with
    | none => rfl
    | some a => exact ih a _

/-- **A run with calls folds to an end** when the answerer answers every call with data that fits. -/
theorem fold_some {E : EraseEnv} {ctx : Context} {Q : Val → Runtime → SymState → Prop} {ans : Ans}
    (hall : ∀ h w q, (ans h (.external w (.call q))).isSome)
    (hfit : ∀ h w q (resp : EvmCompiler.Simulation.CallResponse),
      ans h (.external w (.call q)) = some resp → resp.returnData.size < 2 ^ 256) :
    ∀ (T : TBr) (ρ : Val) (h : List Interaction.Exchange) {t : SolI Result}, TCallRun E ctx Q ρ T t →
      ∃ res h', Trace.foldAnsT ans h t = some (res, h')
  | .br b, ρ, h, t, ht => by
    obtain ⟨r0, rfl, -, -⟩ := ht
    exact ⟨r0, h, rfl⟩
  | .ite c a b, ρ, h, t, ht => by
    simp only [TCallRun] at ht
    split at ht
    · exact fold_some hall hfit b ρ h ht
    · exact fold_some hall hfit a ρ h ht
  | .call r ws m k, ρ, h, t, ht => by
    obtain ⟨world, request, kont, rfl, -, -, hans⟩ := ht
    obtain ⟨resp, hq⟩ := Option.isSome_iff_exists.mp (hall h world request)
    have hsz := hfit h world request resp hq
    simp only [Trace.foldAnsT, hq]
    by_cases hs : resp.success = true
    · exact fold_some hall hfit k _ _ ((hans resp hsz).1 hs)
    · obtain ⟨rt', hk⟩ := (hans resp hsz).2 (by simpa using hs)
      rw [hk]
      exact ⟨_, _, rfl⟩

/-- **SolidCore's dispatcher runs a call of a function of slice 1 as its trace tree.** A call on clean
argument words of a function whose body erases to the trace branch `b` (from a fresh entry) with
trace tree `T'`, answered by an answerer that answers every call with data that fits, in a base
context with no self-dispatch hook, from a state whose storage is `σ`'s, finishes with the trace
tree's result under the run's own answers, rolled back to `σ` on failure. -/
theorem source_callT (ans : Ans) (hall : ∀ h w q, (ans h (.external w (.call q))).isSome)
    (hfit : ∀ h w q (resp : EvmCompiler.Simulation.CallResponse),
      ans h (.external w (.call q)) = some resp → resp.returnData.size < 2 ^ 256)
    {fuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract} {base : SolidCore.Solidity.Source.Context}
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
        (Source.ABI.Oracle.callCalldata ans fuel c.core base st0 selfAddress callerAddress 0
          ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args)) =
      some (rollback ⟨args, slotValue σ, solHash, callerWord⟩
        (TTree.eval (calleeOf rs) [] ⟨args, slotValue σ, solHash, callerWord⟩ T')).obs := by
  have hdec : ABI.decodeFunctionArgs? fn (Dirty.argBytes args) = .ok (args.map .word) := by
    have := decode_args hw args hlen hargs
    rw [if_pos hclean] at this
    exact this
  rw [callCalldata_finish ans hsel hfind hdec]
  set ctx := ABI.Contract.callContextAtWithBase c.core base selfAddress callerAddress 0
    ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args) with hctx
  set ρ : Val := ⟨args, slotValue σ, solHash, callerWord⟩ with hρ
  have hK0 : (argFacts ws 0).Hold ρ :=
    argFacts_hold ρ hargs ws 0 (by simpa using hclean)
  obtain ⟨rt, hrel0, hcall, hsto, -, -, hmut⟩ := call_entry_state (c := c) hw hret fuel base
    callerAddress ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args) (st0 := st0)
    hstore hev (.lit callerWord) hlen hargs hclean hK0 rfl
  rw [← hctx] at hcall hrel0
  have hctxs : ctx.self = selfAddress := rfl
  have hnd' : ctx.selfDispatch? = none := hnd
  have hsent : Fresh ctx ρ rt (initState fn) := by
    have hwf' : StorageMap.WF rt.state.storage := by rw [hsto]; exact hwf
    exact ⟨sent_entry (S := { initState fn with caller := .lit callerWord }) hrel0 hctxs hwf' (Or.inr hmut),
      hwf'⟩
  have hrun := eval_stmtT (E := { envOf c.core with facts := argFacts ws 0 }) hctxs hnd'
    fuel ⟨true, fn.params.length⟩ fn.body _ b rt ρ hb hrel0 (fun _ => hsent)
  have hrun' : TCallRun { envOf c.core with facts := argFacts ws 0 } ctx _ ρ b
      (Stmt.eval fuel c.core.table ctx rt fn.body) := hrun
  have hcallAns : Source.callAns ans fuel c.core.table ctx fn st0 (args.map .word) =
      foldAns ans [] (fn.callBodyResult st0 <$> Stmt.eval fuel c.core.table ctx rt fn.body) := by
    simp only [Source.callAns, hcall, Option.bind_some]
  rw [hcallAns, foldAns_map, ← Trace.foldAnsT_fst]
  obtain ⟨res, h', hf⟩ := fold_some hall hfit b ρ [] hrun'
  rw [hf]
  exact ⟨callAnswers h', fold_finish (st0 := st0) (show ρ.store = slotValue σ from rfl) call hcs hfit b ρ []
    [] hrun' hT hf rfl⟩

/-- info: 'SolidCore.Refinement.Generic.source_callT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_callT

/-- info: 'SolidCore.Refinement.Generic.TCallRun.mapS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TCallRun.mapS

/-- info: 'SolidCore.Refinement.Generic.storageIn_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms storageIn_lt

/-- info: 'SolidCore.Refinement.Generic.scopes_resumed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scopes_resumed

/-! ## Step 4f: the trace tree under a positional callee -/

/-- Two answers agree as a trace tree reads them: the flag, the data, and on success the storage
after the call. -/
def tAgree (a b : TAns) : Prop := a.ok = b.ok ∧ a.data = b.data ∧ (a.ok = true → a.store = b.store)

theorem c_agree {a b : TAns} (h : tAgree a b) : a.c = b.c := by
  simp only [TAns.c, h.1, h.2.1]

theorem resumed_agree {a b : TAns} (h : tAgree a b) (hok : a.ok = true) {ρ : Val} {n : Nat} :
    ρ.resumed n a = ρ.resumed n b := by
  simp only [Val.resumed, c_agree h, h.2.2 hok]

/-- **A run with calls finishes as its trace tree under a positional callee** `b` whenever the
answerer's call answers agree with `b` at their positions (as `fold_finish`, which reads the run's own
answers). -/
theorem fold_finish_pos {c : SolidCore.Solidity.TypeCheck.CheckedContract} {fn : FunctionDef} {K : Facts}
    {ctx : Context} {Q : Val → Runtime → SymState → Prop} {ans : Ans} {ρ0 : Val} {σ : List (Nat × Nat)}
    (hρ0 : ρ0.store = slotValue σ) {st0 : SolidCore.Solidity.Source.State} (call : Call)
    (hcs : call.storage = σ)
    (hfit : ∀ h w q (resp : EvmCompiler.Simulation.CallResponse),
      ans h (.external w (.call q)) = some resp → resp.returnData.size < 2 ^ 256)
    (bA : Nat → TAns)
    (hbA : ∀ h w q (resp : EvmCompiler.Simulation.CallResponse), q.kind = .call →
      ans h (.external w (.call q)) = some resp → tAgree (toTAns resp) (bA (callAnswers h).length)) :
    ∀ (T : TBr) {T' : TTree} (ρ : Val) (th : List (CReqV × TAns)) (h : List Interaction.Exchange)
      {t : SolI Result} {res : Result} {h' : List Interaction.Exchange},
      TCallRun { envOf c.core with facts := K } ctx Q ρ T t → T.toTree fn K = some T' →
      Trace.foldAnsT ans h t = some (res, h') → th.length = (callAnswers h).length →
      Option.map (Source.observe call) (finishCall c.core fn (some (fn.callBodyResult st0 res))) =
        some (rollback ρ0 (TTree.eval (fun th _ _ => bA th.length) th ρ T')).obs
  | .br b, T', ρ, th, h, t, res, h', ht, hT, hf, _ => by
    obtain ⟨r0, rfl, hleaf, -⟩ := ht
    simp only [Trace.foldAnsT, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp only [TBr.toTree, Option.map_eq_some_iff] at hT
    obtain ⟨tr, htr, rfl⟩ := hT
    obtain ⟨T2, hT2, he⟩ := brTree_eval fn K ρ b tr htr
    rw [finish_leafT hρ0 hleaf hT2 call hcs]
    simp only [TTree.eval, he]
  | .ite c' a b, T', ρ, th, h, t, res, h', ht, hT, hf, hl => by
    simp only [TCallRun] at ht
    simp only [TBr.toTree, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨a', ha, b', hb, rfl⟩ := hT
    by_cases h0 : c'.eval ρ = 0
    · simp only [h0, ↓reduceIte] at ht
      simp only [TTree.eval, h0, ↓reduceIte]
      exact fold_finish_pos (st0 := st0) hρ0 call hcs hfit bA hbA b ρ th h ht hb hf hl
    · simp only [h0, ↓reduceIte] at ht
      simp only [TTree.eval, h0, ↓reduceIte]
      exact fold_finish_pos (st0 := st0) hρ0 call hcs hfit bA hbA a ρ th h ht ha hf hl
  | .call r ws m k, T', ρ, th, h, t, res, h', ht, hT, hf, hl => by
    obtain ⟨world, request, kont, rfl, hreq, -, hans⟩ := ht
    simp only [TBr.toTree, Option.map_eq_some_iff] at hT
    obtain ⟨k', hk, rfl⟩ := hT
    simp only [Trace.foldAnsT] at hf
    cases hq : ans h (.external world (.call request)) with
    | none => rw [hq] at hf; cases hf
    | some resp =>
      rw [hq] at hf
      simp only at hf
      have hsz := hfit h world request resp hq
      obtain ⟨rest, hrest⟩ := Trace.foldAnsT_prefix ans _ _ _ _ hf
      have hag := hbA h world request resp hreq.kind hq
      simp only [TTree.eval]
      rw [hl]
      by_cases hs : resp.success = true
      · have hok : (toTAns resp).ok = true := hs
        have hokb : (bA (callAnswers h).length).ok = true := hag.1 ▸ hok
        have hres : ρ.resumed m (bA (callAnswers h).length) = ρ.resumed m (toTAns resp) :=
          (resumed_agree hag hok).symm
        simp only [hokb, ↓reduceIte, rollback_rollback, hres]
        exact fold_finish_pos (st0 := st0) hρ0 call hcs hfit bA hbA k (ρ.resumed m (toTAns resp))
          (th ++ [(r.eval ρ, bA (callAnswers h).length)]) (h ++ [⟨.external world (.call request), resp⟩])
          ((hans resp hsz).1 hs) hk hf (by simp [callAnswers_append, callAnswers, hl]; rfl)
      · have hok : (toTAns resp).ok = false := by show resp.success = false; simpa using hs
        have hokb : (bA (callAnswers h).length).ok = false := hag.1 ▸ hok
        simp only [hokb, Bool.false_eq_true, ↓reduceIte, rollback_bubble, ← c_agree hag]
        obtain ⟨rt', hkont⟩ := (hans resp hsz).2 (by simpa using hs)
        rw [hkont] at hf
        simp only [Trace.foldAnsT, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, -⟩ := hf
        exact finish_bubble c.core fn hρ0 st0 rt' resp call hcs

theorem source_callT_pos (ans : Ans) (hall : ∀ h w q, (ans h (.external w (.call q))).isSome)
    (hfit : ∀ h w q (resp : EvmCompiler.Simulation.CallResponse),
      ans h (.external w (.call q)) = some resp → resp.returnData.size < 2 ^ 256)
    (bA : Nat → TAns)
    (hbA : ∀ h w q (resp : EvmCompiler.Simulation.CallResponse), q.kind = .call →
      ans h (.external w (.call q)) = some resp → tAgree (toTAns resp) (bA (callAnswers h).length))
    {fuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract} {base : SolidCore.Solidity.Source.Context}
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
    Option.map (Source.observe call)
        (Source.ABI.Oracle.callCalldata ans fuel c.core base st0 selfAddress callerAddress 0
          ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args)) =
      some (rollback ⟨args, slotValue σ, solHash, callerWord⟩
        (TTree.eval (fun th _ _ => bA th.length) [] ⟨args, slotValue σ, solHash, callerWord⟩ T')).obs := by
  have hdec : ABI.decodeFunctionArgs? fn (Dirty.argBytes args) = .ok (args.map .word) := by
    have := decode_args hw args hlen hargs
    rw [if_pos hclean] at this
    exact this
  rw [callCalldata_finish ans hsel hfind hdec]
  set ctx := ABI.Contract.callContextAtWithBase c.core base selfAddress callerAddress 0
    ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args) with hctx
  set ρ : Val := ⟨args, slotValue σ, solHash, callerWord⟩ with hρ
  have hK0 : (argFacts ws 0).Hold ρ :=
    argFacts_hold ρ hargs ws 0 (by simpa using hclean)
  obtain ⟨rt, hrel0, hcall, hsto, -, -, hmut⟩ := call_entry_state (c := c) hw hret fuel base
    callerAddress ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args) (st0 := st0)
    hstore hev (.lit callerWord) hlen hargs hclean hK0 rfl
  rw [← hctx] at hcall hrel0
  have hctxs : ctx.self = selfAddress := rfl
  have hnd' : ctx.selfDispatch? = none := hnd
  have hsent : Fresh ctx ρ rt (initState fn) := by
    have hwf' : StorageMap.WF rt.state.storage := by rw [hsto]; exact hwf
    exact ⟨sent_entry (S := { initState fn with caller := .lit callerWord }) hrel0 hctxs hwf' (Or.inr hmut),
      hwf'⟩
  have hrun := eval_stmtT (E := { envOf c.core with facts := argFacts ws 0 }) hctxs hnd'
    fuel ⟨true, fn.params.length⟩ fn.body _ b rt ρ hb hrel0 (fun _ => hsent)
  have hrun' : TCallRun { envOf c.core with facts := argFacts ws 0 } ctx _ ρ b
      (Stmt.eval fuel c.core.table ctx rt fn.body) := hrun
  have hcallAns : Source.callAns ans fuel c.core.table ctx fn st0 (args.map .word) =
      foldAns ans [] (fn.callBodyResult st0 <$> Stmt.eval fuel c.core.table ctx rt fn.body) := by
    simp only [Source.callAns, hcall, Option.bind_some]
  rw [hcallAns, foldAns_map, ← Trace.foldAnsT_fst]
  obtain ⟨res, h', hf⟩ := fold_some hall hfit b ρ [] hrun'
  rw [hf]
  exact fold_finish_pos (st0 := st0) (show ρ.store = slotValue σ from rfl) call hcs hfit bA hbA b ρ []
    [] hrun' hT hf rfl


/-- info: 'SolidCore.Refinement.Generic.source_callT_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_callT_pos

end SolidCore.Refinement.Generic
