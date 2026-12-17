import SolidCore.Refinement.SourceOracle

/-!
# Call traces: the source under a strategy (slice 1)

The source side of the call-trace model (docs/CALL_TRACE_DESIGN.md §3.2). SolidCore already asks
every external call as a query (`Query.external sent (.call request)`) and adopts the world its
answer carries (`adoptWorld`). Here a **strategy** answers those queries:

* `TReq`: what the frame sends, as the source sees it (kind, target, value, input; slice 1 has no
  gas option, so `gas = none`);
* `TOut`: what an attempt comes to: a child run (`child ok data post created`: its success, return
  data and the whole answered world, whose projections are the resumed account state, code view
  and log series), or a failure with no child (`noChild`: insufficient balance or depth), which
  SolidCore cannot tell from a failed child that changed nothing;
* `Strategy`: a total function from the history, the request and the sent world to an outcome;
* `W0`: the initial world, one index shared by replay, termination and spec: the contract's
  opening balance and nonce and the code view (the opening storage is the call's, as in
  `Source.runIn`);
* `Source.runS w σ`: `Source.runIn` with the opening balance and nonce of `w` and every external
  query answered by `σ`; `Source.attemptsS w σ`: the history it builds;
* `ReplyOk` and `Lawful`: the reply laws (R1 failed child rolls back, R3 static, R4 sizes, R5 own
  code preserved, R7 for call kinds); `default_ok`: the failed-child default meets them;
* `runStrategy P`: the run's strategy `σ_r` of a projected run `P`, which answers `P`'s own outcome
  on `P`'s prefix and the failed-child default elsewhere.

Precompile calls are answered by the strategy like any other call (opaque), and so are creations
(`TReq.ofCreate`, `TOut.toCreateResponse`), which the history records too; slice 1's erasure refuses
creation, and the reply laws constrain only call kinds (the creation laws are the creation work's). Self-calls
are attempts: the runtime context of `Source.runIn` installs no self-dispatch hook
(`NoSelfDispatch` checks it per contract).
-/

namespace SolidCore.Refinement.Trace

open SolidCore.Solidity SolidCore.Solidity.Source EvmCompiler.Simulation SolidCore.Refinement

abbrev World' := SolidCore.Solidity.Shared.OpenWorld

/-! ## Projections of a world -/

/-- The contract's account state in a world, as SolidCore adopts it. -/
structure AccountState where
  storage : Nat → Nat
  transient : Nat → Nat
  balance : Nat
  nonce : Nat

def AccountState.of (w : World') : AccountState :=
  ⟨storageIn w, transientIn w, u256ToWord (accountIn w selfAddress).balance,
    u256ToWord (accountIn w selfAddress).nonce⟩

/-- The code of every account in a world, as SolidCore reads it after adopting the world. -/
abbrev CodeView := Nat → List SolidCore.Solidity.Byte

def CodeView.of (w : World') : CodeView := codeIn w

/-- The log series of a world. -/
def logsOf (w : World') := w.substate.logSeries

/-! ## Requests and outcomes -/

inductive TKind where
  | call | callcode | delegatecall | staticcall | create | create2
  deriving DecidableEq, Repr

def TKind.isCreate : TKind → Bool
  | .create | .create2 => true
  | _ => false

def TKind.ofCall : CallKind → TKind
  | .call => .call
  | .callcode => .callcode
  | .delegatecall => .delegatecall
  | .staticcall => .staticcall

/-- What the frame sends, as the source sees it. -/
structure TReq where
  kind : TKind
  target : Nat
  value : Nat
  input : List Nat
  salt : Option Nat := none
  gas : Option Nat := none
  deriving DecidableEq, Repr

/-- A source call request as a trace request (slice 1: no gas option). -/
def TReq.ofCall (r : CallRequest) : TReq :=
  { kind := TKind.ofCall r.kind, target := addressToWord r.codeAddress,
    value := u256ToWord r.transferValue, input := byteArrayToBytes r.calldata }

/-- A source creation request as a trace request: no target (the address is the answer). -/
def TReq.ofCreate (r : CreateRequest) : TReq :=
  { kind := match r.kind with | .create => .create | .create2 => .create2, target := 0,
    value := u256ToWord r.value, input := byteArrayToBytes r.initCode, salt := r.salt.map u256ToWord }

theorem TReq.ofCall_not_create (r : CallRequest) : (TReq.ofCall r).kind.isCreate = false := by
  cases hk : r.kind <;> simp [TReq.ofCall, TKind.ofCall, TKind.isCreate, hk]

theorem TReq.ofCreate_create (r : CreateRequest) : (TReq.ofCreate r).kind.isCreate = true := by
  cases hk : r.kind <;> simp [TReq.ofCreate, TKind.isCreate, hk]

inductive NoChild where
  | balance | depth
  deriving DecidableEq, Repr

/-- What an attempt comes to. -/
inductive TOut where
  /-- A child frame ran: its success, return data, the answered world and (creation) the new
  address. -/
  | child (ok : Bool) (data : List Nat) (post : World') (created : Option Nat)
  /-- No child ran: 0 is pushed and the frame resumes with nothing changed. -/
  | noChild (why : NoChild)

/-- The failed child that changes nothing: the default reply off a run's prefix. -/
def TOut.fail (sent : World') : TOut := .child false [] sent none

/-- The answer SolidCore adopts for an outcome, from the sent world. -/
def TOut.toResponse (sent : World') : TOut → CallResponse
  | .child ok data post _ =>
    { success := ok, returnData := bytesToByteArray data, postWorld := post,
      returnedGas := EvmYul.UInt256.ofNat 0 }
  | .noChild _ =>
    { success := false, returnData := ByteArray.empty, postWorld := sent,
      returnedGas := EvmYul.UInt256.ofNat 0 }

/-- What the source sees of an answer: a child run (a no-child failure shows as a failed child
that changed nothing). -/
def TOut.ofResponse (a : CallResponse) : TOut :=
  .child a.success (byteArrayToBytes a.returnData) a.postWorld none

/-- The answer SolidCore adopts for a creation's outcome, from the sent world: the new address on
success (0 otherwise), the revert data of a failed child. -/
def TOut.toCreateResponse (sent : World') : TOut → CreateResponse
  | .child ok data post created =>
    { address := wordToU256 (created.getD 0), returnData := if ok then ByteArray.empty else bytesToByteArray data,
      postWorld := post, returnedGas := EvmYul.UInt256.ofNat 0 }
  | .noChild _ =>
    { address := EvmYul.UInt256.ofNat 0, returnData := ByteArray.empty, postWorld := sent,
      returnedGas := EvmYul.UInt256.ofNat 0 }

/-- What the source sees of a creation's answer: a child run, successful exactly when it gives an
address. -/
def TOut.ofCreateResponse (a : CreateResponse) : TOut :=
  .child (u256ToWord a.address ≠ 0) (byteArrayToBytes a.returnData) a.postWorld
    (if u256ToWord a.address = 0 then none else some (u256ToWord a.address))

/-- What the source sees of an outcome of the request `r`, sent from `src`: the answer it adopts,
read back (calls and creations by their own answers). -/
def TOut.seen (r : TReq) (src : World') (o : TOut) : TOut :=
  if r.kind.isCreate then TOut.ofCreateResponse (o.toCreateResponse src)
  else TOut.ofResponse (o.toResponse src)

/-- A history: each attempt's request, sent world and outcome. -/
abbrev Hist := List (TReq × World' × TOut)

/-- The history of a source transcript: its external calls, in order. -/
def histOf : List Interaction.Exchange → Hist
  | [] => []
  | ⟨.external world (.call r), a⟩ :: rest =>
    (TReq.ofCall r, world, TOut.ofResponse a) :: histOf rest
  | ⟨.external world (.create r), a⟩ :: rest =>
    (TReq.ofCreate r, world, TOut.ofCreateResponse a) :: histOf rest
  | _ :: rest => histOf rest

/-- A strategy answers every request, given the history and the sent world. -/
abbrev Strategy := Hist → TReq → World' → TOut

/-- The source answerer of a strategy: every external call and creation by the strategy
(precompiles included), resources by SolidCore's default. -/
def ansOf (σ : Strategy) : Ans := fun h q =>
  match q with
  | .resource r => some (Query.defaultAnswer (.resource r))
  | .external world (.call request) =>
    some ((σ (histOf h) (TReq.ofCall request) world).toResponse world)
  | .external world (.create request) =>
    some ((σ (histOf h) (TReq.ofCreate request) world).toCreateResponse world)

/-! ## The initial world and the source under a strategy -/

/-- The initial world: the contract's opening balance (before the call's value is credited) and
nonce, and the accounts' code (the contract's own included). -/
structure W0 where
  balance : Nat
  nonce : Nat
  codes : ByteMap

/-- Whether the contract's runtime context installs no self-dispatch hook, so a call to the
contract itself is an attempt. -/
def NoSelfDispatch (c : TypeCheck.CheckedContract) : Bool := c.core.context.selfDispatch?.isNone

namespace Source

/-- `Source.resultIn?` from the initial world `w`, every external query answered by `σ`. -/
def resultS? (w : W0) (σ : Strategy) (fuel : Nat) (contract : TypeCheck.CheckedContract)
    (call : Call) : Option TypeCheck.CoreAbiCallResult :=
  let base := contract.core.context
  let deploy := { base with sender := callerAddress, self := selfAddress, value := call.callvalue }
  let context := { deploy with accountCodes := w.codes, accountBalances := [(selfAddress, w.balance)] }
  match TypeCheck.CheckedContract.constructWithContext? fuel contract deploy
      State.empty selfAddress 0 [] with
  | some (CallResult.returned deployed _) =>
    let storage := call.storage.foldl
      (fun acc kv => StorageMap.insertLoop acc kv.1 kv.2) deployed.storage
    SolidCore.Refinement.Source.ABI.Oracle.callCalldata (ansOf σ) fuel contract.core context
      { deployed with storage := storage, selfNonce := w.nonce } selfAddress callerAddress call.callvalue
      (call.calldata.data.toList.map (·.toNat))
  | _ => none

/-- The source's observable from `w` under `σ`. -/
def runS (w : W0) (σ : Strategy) (fuel : Nat) (contract : TypeCheck.CheckedContract) (call : Call) :
    Option Observable :=
  (resultS? w σ fuel contract call).map (SolidCore.Refinement.Source.observe call)

end Source

/-! ## Folding with a transcript -/

/-- `foldAns`, also returning the exchanges it made. -/
def foldAnsT {α : Type} (ans : Ans) : List Interaction.Exchange → SolI α →
    Option (α × List Interaction.Exchange)
  | h, .done (.ok a) => some (a, h)
  | _, .done (.error _) => none
  | h, .request q k =>
    match ans h q with
    | some a => foldAnsT ans (h ++ [⟨q, a⟩]) (k a)
    | none => none

/-- Folding with a transcript gives `foldAns`'s result. -/
theorem foldAnsT_fst {α : Type} (ans : Ans) : ∀ (t : SolI α) (h : List Interaction.Exchange),
    (foldAnsT ans h t).map Prod.fst = foldAns ans h t := by
  intro t
  induction t with
  | done r => intro h; cases r <;> rfl
  | request q k ih =>
    intro h
    simp only [foldAnsT, foldAns]
    cases ans h q with
    | none => rfl
    | some a => exact ih a _

/-- Folding with a transcript extends the history it starts from. -/
theorem foldAnsT_prefix {α : Type} (ans : Ans) : ∀ (t : SolI α) (h : List Interaction.Exchange)
    (a : α) (h' : List Interaction.Exchange), foldAnsT ans h t = some (a, h') → ∃ rest, h' = h ++ rest := by
  intro t
  induction t with
  | done r =>
    intro h a h' e
    cases r with
    | ok v => simp only [foldAnsT, Option.some.injEq, Prod.mk.injEq] at e; exact ⟨[], by simp [e.2]⟩
    | error _ => simp [foldAnsT] at e
  | request q k ih =>
    intro h a h' e
    simp only [foldAnsT] at e
    cases hq : ans h q with
    | none => simp [hq] at e
    | some b =>
      rw [hq] at e
      obtain ⟨rest, hr⟩ := ih b _ a h' e
      exact ⟨⟨q, b⟩ :: rest, by simp [hr]⟩

/-! ## Reply laws -/

/-- **The reply laws** for a request sent from `sent`, given the contract's certified code
`code`: what every reply of a lawful strategy obeys. A no-child reply is admissible anywhere (it
changes nothing by construction); when one is mandatory is a law of the run, not of replies. -/
def ReplyOk (code : List SolidCore.Solidity.Byte) (r : TReq) (sent : World') (o : TOut) : Prop :=
  r.kind.isCreate = false →
  match o with
  | .noChild _ => True
  | .child ok data post created =>
    -- R4: the return data fits a word's size
    data.length < 2 ^ 256 ∧
    -- calls create nothing
    created = none ∧
    -- R1 (and R7 for calls): a failed child changes nothing
    (ok = false → AccountState.of post = AccountState.of sent ∧ CodeView.of post = CodeView.of sent ∧
      logsOf post = logsOf sent) ∧
    -- R3: a static call changes nothing
    (r.kind = .staticcall → AccountState.of post = AccountState.of sent ∧
      CodeView.of post = CodeView.of sent ∧ logsOf post = logsOf sent) ∧
    -- R5: the contract's own code is preserved
    (CodeView.of sent selfAddress = code → CodeView.of post selfAddress = code)

/-- A lawful strategy: every reply, at every history, request and sent world, meets the reply laws. -/
def Lawful (code : List SolidCore.Solidity.Byte) (σ : Strategy) : Prop :=
  ∀ h r sent, ReplyOk code r sent (σ h r sent)

/-- **The failed-child default meets every reply law.** -/
theorem default_ok (code : List SolidCore.Solidity.Byte) (r : TReq) (sent : World') :
    ReplyOk code r sent (TOut.fail sent) := by
  intro _
  refine ⟨by simp, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, id⟩

/-- The all-failing strategy, the witness's counterfactual. -/
def σFail : Strategy := fun _ _ sent => TOut.fail sent

theorem σFail_lawful (code : List SolidCore.Solidity.Byte) : Lawful code σFail :=
  fun _ r sent => default_ok code r sent

/-! ## The run's strategy -/

/-- Two sent worlds the frame cannot tell apart: the same account state and code view. -/
def SentAgree (s s' : World') : Prop :=
  AccountState.of s = AccountState.of s' ∧ CodeView.of s = CodeView.of s'

/-- What the source's history shows of a run's outcome, sent from `src`: exactly what the source
sees of the answer it adopts (`TOut.ofResponse` of `TOut.toResponse`), so a no-child failure shows
as a failed child that changed nothing. -/
def OutAgree (r : TReq) (src : World') (o run : TOut) : Prop := o = TOut.seen r src run

/-- A source history follows a run's history: the same requests, sent worlds the frame cannot
tell apart, and the outcomes the source sees of the run's. -/
def Follows : Hist → Hist → Prop
  | [], [] => True
  | (r, s, o) :: h, (r', s', o') :: P => r = r' ∧ SentAgree s s' ∧ OutAgree r s o o' ∧ Follows h P
  | _, _ => False

open Classical in
/-- **The run's strategy** `σ_r` of a run's history `P`: on a history that follows `P`'s prefix of
its length, for the next attempt's request from a sent world that agrees with it, the next
attempt's outcome (a no-child failure is answered as such); anywhere else, the failed-child
default. It depends on `P` alone. -/
noncomputable def runStrategy (P : Hist) : Strategy := fun h r sent =>
  match P.drop h.length with
  | (r', s', o') :: _ =>
    if Follows h (P.take h.length) ∧ r = r' ∧ SentAgree sent s' then o' else TOut.fail sent
  | [] => TOut.fail sent

/-- The run's strategy is lawful when every outcome of the run meets the reply laws from its own
sent world, and the laws only read the sent world's account state and code view. -/
theorem runStrategy_lawful (code : List SolidCore.Solidity.Byte) (P : Hist)
    (hP : ∀ e ∈ P, ∀ sent, SentAgree sent e.2.1 → ReplyOk code e.1 sent e.2.2) :
    Lawful code (runStrategy P) := by
  intro h r sent
  unfold runStrategy
  split
  · rename_i r' s' o' rest hd
    split
    · rename_i hc
      obtain ⟨-, rfl, hs⟩ := hc
      have hmem : (r, s', o') ∈ P := by
        have : (r, s', o') ∈ P.drop h.length := by rw [hd]; exact List.mem_cons_self
        exact List.mem_of_mem_drop this
      exact hP _ hmem sent hs
    · exact default_ok code r sent
  · exact default_ok code r sent

/-- info: 'SolidCore.Refinement.Trace.runStrategy_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runStrategy_lawful

end SolidCore.Refinement.Trace
