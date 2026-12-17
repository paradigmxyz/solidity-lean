import SolidCore.Refinement.Solar.RunOracle
import SolidCore.Refinement.Generic.TraceReplay

/-!
# The oracle of a run's table, by call

The trace stage (Generic/TraceStage.lean) asks of the MIR oracle that it answers the CALL after
`k` calls as `ans k` (`TraceAgree`): its flag, the size and bytes of its return data in every world
after it with no further call, and on success the storage after it. A run's `tableOracle` answers by
`sent` (calls and creations alike), so after a CALL a world that only adds a creation would read
another answer. `callOracle` is the same oracle indexed by calls (`machineCalls`), as
`AssembleCallWorld.tabOracle` is for STATICCALL:

* `traceAgree_callOracle`: `callOracle base T` meets `TraceAgree` with the table's answers
  (`tabAns`), when the table's stores are as many as its flags and its outputs fit in a word;
* `callOracle_agree`: on a world with no creation it reads as `tableOracle base T`, so a cut of the
  bytes against `tableOracle` (`AssembleTraceCallR.call0_cutR`) transfers to it.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceTable

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Solar.RunOracle SolidCore.Refinement.Solar.Assemble
open EthLib.Base (byteAt)

/-- The calls of a world. -/
def calls (w : List Event) : Nat := (machineCalls w).length

/-- The return data a world leaves under the table, by call: the last call's, empty before any. -/
def outC (T : RunTable) (w : List Event) : ByteArray :=
  if calls w = 0 then .empty else T.outs.getD (calls w - 1) .empty

/-- **The oracle of a run's table, by call**: `tableOracle` with `sent` replaced by the number of calls. -/
def callOracle (base : Oracle) (T : RunTable) : Oracle :=
  { base with
    env := fun name w args =>
      if name = "returndatasize" ∧ args = [] then BitVec.ofNat 256 (outC T w).size
      else if name = "returndata" then
        match args with
        | [i] => BitVec.ofNat 256 (byteAt (outC T w) i.toNat).toNat
        | _ => base.env name w args
      else if name = "gas" ∧ args = [] ∧ gasReads w ≠ 0 then
        BitVec.ofNat 256 (T.gases.getD (gasReads w - 1) 0)
      else base.env name w args
    result := fun w => if calls w ≠ 0 ∧ T.oks.getD (calls w - 1) false = true then 1 else 0
    storageAfter := fun w =>
      if calls w = 0 then base.storageAfter w else T.stores.getD (calls w - 1) (base.storageAfter w)
    transientAfter := fun w =>
      if calls w = 0 then base.transientAfter w
      else T.transients.getD (calls w - 1) (base.transientAfter w) }

/-! ## By call and by message agree without creation -/

/-- **Without creation, a world sends one message per call.** -/
theorem sent_eq_calls : ∀ {w : List Event}, NoCreate w → sent w = calls w
  | [], _ => rfl
  | e :: w, h => by
    have ih := sent_eq_calls (w := w) (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have he : evCreates e = false := h e List.mem_cons_self
    have hs : sent (e :: w) = sent [e] + sent w := sent_append [e] w
    have hc : calls (e :: w) = (machineCalls [e]).length + calls w := by
      unfold calls; rw [show e :: w = [e] ++ w from rfl, machineCalls_append, List.length_append]
    rw [hs, hc, ih]
    cases e <;> simp_all [evCreates, sent, Event.sends, machineCalls, List.filter]

theorem outC_eq {T : RunTable} {w : List Event} (h : NoCreate w) : outC T w = T.out w := by
  unfold outC RunTable.out; rw [sent_eq_calls h]

/-- **On a world with no creation the two oracles read alike.** -/
theorem callOracle_agree (base : Oracle) (T : RunTable) {w : List Event} (h : NoCreate w) :
    (∀ name args, (callOracle base T).env name w args = (tableOracle base T).env name w args) ∧
    (callOracle base T).result w = (tableOracle base T).result w ∧
    (callOracle base T).storageAfter w = (tableOracle base T).storageAfter w ∧
    (callOracle base T).transientAfter w = (tableOracle base T).transientAfter w := by
  refine ⟨fun name args => ?_, ?_, ?_, ?_⟩ <;>
    simp only [callOracle, tableOracle, outC_eq h, sent_eq_calls h] <;> rfl

/-! ## The table's answers -/

/-- The table's `k`-th answer: its flag, its output's bytes and the storage after it. -/
def tabAns (T : RunTable) (k : Nat) : TAns :=
  ⟨T.oks.getD k false, bytesOf (T.outs.getD k .empty),
    fun j => (T.stores.getD k (fun _ => 0) (BitVec.ofNat 256 j)).toNat⟩

theorem calls_call (pre rest : List Event) (seen : List Word) (input : List Memory.Byte) (sto tr : Word → Word)
    (hr : machineCalls rest = []) : calls (pre ++ [.call .call seen input sto tr] ++ rest) = calls pre + 1 := by
  unfold calls
  rw [machineCalls_append, machineCalls_append, hr]
  simp [machineCalls]

/-- **The oracle of a run's table, by call, answers each CALL by its position as the table.** -/
theorem traceAgree_callOracle (base : Oracle) (T : RunTable) (hst : T.stores.length = T.oks.length)
    (hfit : ∀ k, (T.outs.getD k .empty).size < 2 ^ 256) : TraceAgree (callOracle base T) (tabAns T) := by
  intro pre seen input sto tr _
  have hc : ∀ rest, machineCalls rest = [] →
      calls (pre ++ [.call .call seen input sto tr] ++ rest) = (machineCalls pre).length + 1 :=
    fun rest hr => calls_call pre rest seen input sto tr hr
  have hc0 : calls (pre ++ [.call .call seen input sto tr]) = (machineCalls pre).length + 1 := by
    have := hc [] rfl; simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the flag
    show (callFlag (callOracle base T) _).toNat = _
    simp only [callFlag, callOracle, hc0, tabAns, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
    by_cases hb : T.oks[(machineCalls pre).length]?.getD false = true <;> simp [hb]
  · -- the size of the return data
    intro rest hr
    show ((callOracle base T).env "returndatasize" _ []).toNat = _
    simp only [callOracle, and_self, ↓reduceIte, outC, hc rest hr, Nat.add_sub_cancel,
      Nat.add_one_ne_zero, tabAns, length_bytesOf, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (hfit _)
  · -- its bytes
    intro rest hr j hj
    simp only [tabAns, length_bytesOf] at hj
    show (BitVec.setWidth 8 ((callOracle base T).env "returndata" _ [BitVec.ofNat 256 j])).toNat = _
    have hj' : j < 2 ^ 256 := lt_trans hj (hfit _)
    simp only [callOracle, outC, hc rest hr, Nat.add_sub_cancel, tabAns]
    simp only [callOracle, show ¬ ("returndata" = "returndatasize" ∧ [BitVec.ofNat 256 j] = []) by simp,
      ↓reduceIte, outC, hc rest hr, Nat.add_one_ne_zero, Nat.add_sub_cancel, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj']
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)), Nat.mod_eq_of_lt (UInt8.toNat_lt _),
      byteAt_toNat]
  · -- the storage after it, on success
    intro hok k
    simp only [tabAns, List.getD_eq_getElem?_getD] at hok ⊢
    have hlt : (machineCalls pre).length < T.oks.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hok
      cases hok
    show ((callOracle base T).storageAfter _ k).toNat = _
    simp only [callOracle, hc0, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show (machineCalls pre).length < T.stores.length by omega), Option.getD_some,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceTable.sent_eq_calls' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms sent_eq_calls
/-- info: 'SolidCore.Refinement.Solar.AssembleTraceTable.callOracle_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms callOracle_agree
/-- info: 'SolidCore.Refinement.Solar.AssembleTraceTable.traceAgree_callOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms traceAgree_callOracle


/-! ## Answers that agree -/

/-- **The oracle hypothesis moves to agreeing answers.** -/
theorem traceAgree_congr {o : Oracle} {ans ans' : Nat → TAns} (h : TraceAgree o ans)
    (hag : ∀ k, ansAgreeT (ans k) (ans' k)) : TraceAgree o ans' := by
  intro pre seen input sto tr hnc
  have hA := h pre seen input sto tr hnc
  obtain ⟨hok, hdata, hst⟩ := hag (machineCalls pre).length
  exact ⟨by rw [← hok]; exact hA.flag, by rw [← hdata]; exact hA.size, by rw [← hdata]; exact hA.byte,
    fun hk k => by rw [← hst (hok ▸ hk)]; exact hA.store (hok ▸ hk) k⟩

/-- **The trace stage under a run's table**: when SolidCore's answers `rs` agree with the table's, the
lowered MIR shows SolidCore's observable under the oracle of the run's table, by call. -/
theorem stageT_table {code : List SolidCore.Solidity.Byte} {σS : Trace.Strategy} (hL : Trace.Lawful code σS)
    {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {env : EnvFlags} (hchk : checkT fuel mirFuel c.core m abi fns env = true)
    (w : Trace.W0) (call : Call) (hv : TValid fns s call) :
    ∃ (rs : List EvmCompiler.Simulation.CallResponse) (obs : Observable),
      Trace.Source.runS w σS fuel c call = some obs ∧
      ∀ (base : Oracle) (T : RunTable), SourceAsk env (callOracle base T) →
        T.stores.length = T.oks.length → (∀ k, (T.outs.getD k .empty).size < 2 ^ 256) →
        (∀ k, ansAgreeT (tabAns T k) (ansAt rs k)) →
        (SolarTV.MIR.Lowered.moduleSem (callOracle base T)).run m call = some obs := by
  obtain ⟨rs, obs, hrun, hmir⟩ := stageT hL hd hsw hchk w call hv
  exact ⟨rs, obs, hrun, fun base T henv hst hfit hag =>
    hmir _ henv (traceAgree_congr (traceAgree_callOracle base T hst hfit) hag)⟩

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceTable.stageT_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageT_table

/-- The table's answers read lawful valuations. -/
theorem tabAns_ok (T : RunTable) (k : Nat) (ρ : Val) (n : Nat) : (ρ.resumed n (tabAns T k)).Ok := by
  intro j
  show (T.stores.getD k (fun _ => 0) (BitVec.ofNat 256 (j % wordSize))).toNat % wordSize =
    (T.stores.getD k (fun _ => 0) (BitVec.ofNat 256 j)).toNat
  have e : BitVec.ofNat 256 (j % wordSize) = BitVec.ofNat 256 j := by
    apply BitVec.eq_of_toNat_eq; simp [wordSize]
  rw [e, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- **The trace stage under a run's table**: a strategy whose call answers agree, at their positions,
with the table's gives SolidCore an observable that the lowered MIR shows under the oracle of the
table, by call. -/
theorem stageT_tab {code : List SolidCore.Solidity.Byte} {σS : Trace.Strategy} (hL : Trace.Lawful code σS)
    {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {env : EnvFlags} (hchk : checkT fuel mirFuel c.core m abi fns env = true)
    (w : Trace.W0) (call : Call) (hv : TValid fns s call) (base : Oracle) (T : RunTable)
    (hst : T.stores.length = T.oks.length) (hfit : ∀ k, (T.outs.getD k .empty).size < 2 ^ 256)
    (hσ : ∀ h wo q (resp : EvmCompiler.Simulation.CallResponse), q.kind = .call →
      Trace.ansOf σS h (.external wo (.call q)) = some resp →
      tAgree (toTAns resp) (tabAns T (callAnswers h).length))
    (henv : SourceAsk env (callOracle base T)) :
    ∃ obs : Observable, Trace.Source.runS w σS fuel c call = some obs ∧
      (SolarTV.MIR.Lowered.moduleSem (callOracle base T)).run m call = some obs := by
  obtain ⟨obs, hrun, hmir⟩ := stageT_pos hL hd hsw hchk w call hv (tabAns T) hσ (tabAns_ok T)
  exact ⟨obs, hrun, hmir _ henv (traceAgree_callOracle base T hst hfit)⟩

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceTable.stageT_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageT_tab

/-! ## The strategy of a run's table -/

open SolidCore.Refinement.Trace in
/-- **The strategy of a run's table**, with the world `post k sent` its `k`-th successful call leaves from the
world `sent`: the `k`-th CALL (`k` counting the history's calls) gets the table's `k`-th flag and output, and on
success that world; a failure leaves the world it was sent from; every other request fails, changing
nothing. -/
def tableStrategy (T : RunTable) (post : Nat → World' → World') : Strategy := fun H r sent =>
  if r.kind = .call then
    if T.oks.getD (callOuts H).length false = true then
      .child true (bytesOf (T.outs.getD (callOuts H).length .empty)) (post (callOuts H).length sent) none
    else .child false (bytesOf (T.outs.getD (callOuts H).length .empty)) sent none
  else TOut.fail sent

theorem bytesOf_lt (b : ByteArray) : ∀ x ∈ bytesOf b, x < 256 := by
  intro x hx
  simp only [bytesOf, List.mem_map] at hx
  obtain ⟨u, -, rfl⟩ := hx
  exact UInt8.toNat_lt u

open SolidCore.Refinement.Trace in
/-- **The table's strategy is lawful** when the table's outputs fit and every world it leaves keeps
the contract's code. -/
theorem tableStrategy_lawful (code : List SolidCore.Solidity.Byte) (T : RunTable) (post : Nat → World' → World')
    (hfit : ∀ k, (T.outs.getD k .empty).size < 2 ^ 256)
    (hcode : ∀ k sent, CodeView.of (post k sent) selfAddress = CodeView.of sent selfAddress) :
    Lawful code (tableStrategy T post) := by
  intro H r sent
  unfold tableStrategy
  split
  · split
    · rename_i hc _
      intro _
      refine ⟨by rw [length_bytesOf]; exact hfit _, rfl, (fun h => by cases h), (fun h => ?_), (fun h => ?_)⟩
      · rw [hc] at h; cases h
      · rw [hcode]; exact h
    · intro _
      exact ⟨by rw [length_bytesOf]; exact hfit _, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, id⟩
  · exact default_ok code r sent

open SolidCore.Refinement.Trace in
/-- **The table's strategy answers each CALL as the table does**, at its position: the flag, the data,
and on success the storage the world it leaves holds, when that is the table's. -/
theorem tableStrategy_agree (T : RunTable) (post : Nat → World' → World')
    (hsto : ∀ k sent, T.oks.getD k false = true → ∀ j,
      storageIn (post k sent) (j % wordSize) % wordSize = (T.stores.getD k (fun _ => 0) (BitVec.ofNat 256 j)).toNat) :
    ∀ h wo q (resp : EvmCompiler.Simulation.CallResponse), q.kind = .call →
      ansOf (tableStrategy T post) h (.external wo (.call q)) = some resp →
      tAgree (toTAns resp) (tabAns T (callAnswers h).length) := by
  intro h wo q resp hq he
  have he' : TOut.toResponse wo (tableStrategy T post (histOf h) (TReq.ofCall q) wo) = resp := Option.some.inj he
  subst he'
  have hkind : (TReq.ofCall q).kind = .call := by simp [TReq.ofCall, TKind.ofCall, hq]
  have hlen : (callOuts (histOf h)).length = (callAnswers h).length := by
    rw [callOuts_histOf, List.length_map]
  unfold tableStrategy
  simp only [hkind, ↓reduceIte, hlen]
  split
  · rename_i hok
    simp only [toTAns, TOut.toResponse, tabAns]
    refine ⟨hok.symm, bytes_roundtrip (bytesOf_lt _), fun _ => ?_⟩
    funext j
    exact hsto _ wo hok j
  · rename_i hok
    simp only [toTAns, TOut.toResponse, tabAns]
    refine ⟨by simpa using hok, bytes_roundtrip (bytesOf_lt _), fun h0 => by cases h0⟩

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceTable.tableStrategy_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tableStrategy_lawful

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceTable.tableStrategy_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tableStrategy_agree

/-- **SolidCore under a run's table strategy is the lowered MIR under the run's table oracle**: for a
table whose stores are as many as its flags and whose outputs fit, and worlds `post` that keep the
contract's code and hold the table's storage after each successful call. -/
theorem stageT_run {code : List SolidCore.Solidity.Byte} {fuel mirFuel : Nat}
    {c : SolidCore.Solidity.TypeCheck.CheckedContract} {d : SolidCore.Solidity.Source.State}
    {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256)
    {m : SolarTV.MIR.Lowered.Module} {abi : List Nat} {fns : List TFn} {env : EnvFlags}
    (hchk : checkT fuel mirFuel c.core m abi fns env = true) (w : Trace.W0) (call : Call)
    (hv : TValid fns s call) (base : Oracle) (T : RunTable) (post : Nat → Trace.World' → Trace.World')
    (hst : T.stores.length = T.oks.length) (hfit : ∀ k, (T.outs.getD k .empty).size < 2 ^ 256)
    (hcode : ∀ k sent, Trace.CodeView.of (post k sent) selfAddress = Trace.CodeView.of sent selfAddress)
    (hsto : ∀ k sent, T.oks.getD k false = true → ∀ j,
      storageIn (post k sent) (j % wordSize) % wordSize = (T.stores.getD k (fun _ => 0) (BitVec.ofNat 256 j)).toNat)
    (henv : SourceAsk env (callOracle base T)) :
    ∃ obs : Observable, Trace.Source.runS w (tableStrategy T post) fuel c call = some obs ∧
      (SolarTV.MIR.Lowered.moduleSem (callOracle base T)).run m call = some obs :=
  stageT_tab (tableStrategy_lawful code T post hfit hcode) hd hsw hchk w call hv base T hst hfit
    (tableStrategy_agree T post hsto) henv

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceTable.stageT_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageT_run

end SolidCore.Refinement.Solar.AssembleTraceTable
