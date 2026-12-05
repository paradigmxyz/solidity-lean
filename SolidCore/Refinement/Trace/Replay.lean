import SolidCore.Refinement.Trace.World

/-!
# Call traces: the source's attempts and the run's replies (slice 1)

* `Source.callAnsT`: `callAns` that also returns the transcript (`callAnsT_fst`: the same result);
* `Source.callHist`, `Source.attemptsS`: the attempts the source makes under an answerer, as a
  history (`histOf` of the selected function's transcript). Dispatch paths that run no function
  body (no selector, no function, a decoding or value rejection, fallback and receive) make no
  attempt through the answerer: fallback and receive run under `Source.run`'s closed semantics,
  and slice 1 refuses contracts with either;
* `Follows.length_eq`, `Follows.snoc`: a source history that follows a run's prefix has its
  length and extends by one agreeing step;
* `runStrategy_prefix`: **on the run's prefix the run's strategy answers the run's own outcome**:
  for a history that follows the run's first `n` attempts, the run's `n`-th request from a sent
  world that agrees with the run's gets the run's `n`-th outcome, never the default.
-/

namespace SolidCore.Refinement.Trace

open SolidCore.Solidity SolidCore.Solidity.Source EvmCompiler.Simulation SolidCore.Refinement

namespace Source

/-- `callAns`, also returning the exchanges the body made. -/
def callAnsT (ans : Ans) (fuel : Nat) (table : FunctionTable) (context : Context)
    (function : FunctionDef) (state : State) (args : List Value) :
    Option (CallResult × List Interaction.Exchange) :=
  (function.call fuel table context state args).bind fun tree => foldAnsT ans [] tree

theorem callAnsT_fst (ans : Ans) (fuel : Nat) (table : FunctionTable) (context : Context)
    (function : FunctionDef) (state : State) (args : List Value) :
    (callAnsT ans fuel table context function state args).map Prod.fst =
      SolidCore.Refinement.Source.callAns ans fuel table context function state args := by
  unfold callAnsT SolidCore.Refinement.Source.callAns
  cases function.call fuel table context state args with
  | none => rfl
  | some t => simpa only [Option.bind_some] using foldAnsT_fst ans t []

open SolidCore.Solidity.Source.ABI in
/-- The attempts of a call through the dispatcher, as `callCalldata` dispatches it: the history of
the selected function body's transcript; no attempt on the paths that run no body. -/
def callHist (ans : Ans) (fuel : Nat) (contract : Contract) (base : Context) (state : State)
    (self sender value : SolidCore.Solidity.Source.Word) (calldata : Bytes) : Option Hist :=
  match readSelector? calldata with
  | some selector =>
    match contract.findFunctionBySelector? selector with
    | some function =>
      match decodeFunctionArgs? function (calldata.drop ABI.selectorBytes) with
      | Except.ok args =>
        let context := Contract.callContextAtWithBase contract base self sender value calldata
        if function.acceptsValue value then
          (callAnsT ans fuel contract.table context function state args).map fun p => histOf p.2
        else some []
      | Except.error _ => some []
    | none => some []
  | none => some []

/-- The attempts the source makes from `w` under `σ`, as `resultS?` runs it. -/
def attemptsS (w : W0) (σ : Strategy) (fuel : Nat) (contract : TypeCheck.CheckedContract)
    (call : Call) : Option Hist :=
  let base := contract.core.context
  let deploy := { base with sender := callerAddress, self := selfAddress, value := call.callvalue }
  let context := { deploy with accountCodes := w.codes, accountBalances := [(selfAddress, w.balance)] }
  match TypeCheck.CheckedContract.constructWithContext? fuel contract deploy
      State.empty selfAddress 0 [] with
  | some (CallResult.returned deployed _) =>
    let storage := call.storage.foldl
      (fun acc kv => StorageMap.insertLoop acc kv.1 kv.2) deployed.storage
    callHist (ansOf σ) fuel contract.core context
      { deployed with storage := storage, selfNonce := w.nonce } selfAddress callerAddress call.callvalue
      (call.calldata.data.toList.map (·.toNat))
  | _ => none

end Source

/-! ## Following a run's prefix -/

theorem Follows.length_eq : ∀ {a b : Hist}, Follows a b → a.length = b.length
  | [], [], _ => rfl
  | (_, _, _) :: _, (_, _, _) :: _, h => by
    simp only [List.length_cons]
    exact congrArg (· + 1) (Follows.length_eq h.2.2.2)
  | [], (_, _, _) :: _, h => h.elim
  | (_, _, _) :: _, [], h => h.elim

theorem Follows.snoc : ∀ {a b : Hist}, Follows a b → ∀ {r r' : TReq} {s s' : World'} {o o' : TOut},
    r = r' → SentAgree s s' → OutAgree r s o o' → Follows (a ++ [(r, s, o)]) (b ++ [(r', s', o')])
  | [], [], _, _, _, _, _, _, _, hr, hs, ho => ⟨hr, hs, ho, trivial⟩
  | (_, _, _) :: _, (_, _, _) :: _, h, _, _, _, _, _, _, hr, hs, ho =>
    ⟨h.1, h.2.1, h.2.2.1, Follows.snoc h.2.2.2 hr hs ho⟩
  | [], (_, _, _) :: _, h, _, _, _, _, _, _, _, _, _ => h.elim
  | (_, _, _) :: _, [], h, _, _, _, _, _, _, _, _, _ => h.elim

/-- **On the run's prefix, the run's strategy answers the run's own outcome.** -/
theorem runStrategy_prefix {P h rest : Hist} {r : TReq} {sent s' : World'} {o' : TOut}
    (hf : Follows h (P.take h.length)) (hd : P.drop h.length = (r, s', o') :: rest)
    (hs : SentAgree sent s') : runStrategy P h r sent = o' := by
  unfold runStrategy
  simp only [hd]
  split
  · rfl
  · rename_i hc
    exact absurd ⟨hf, rfl, hs⟩ hc

/-- The run's prefix grows by its next attempt. -/
theorem take_succ_of_drop {P rest : Hist} {n : Nat} {e : TReq × World' × TOut}
    (hd : P.drop n = e :: rest) : P.take (n + 1) = P.take n ++ [e] := by
  rw [List.take_add, hd]
  rfl

/-- **A step of the replay stays on the run's prefix**: if the source's history follows the run's
first `n` attempts and its next request and sent world agree with the run's `n`-th, the run's
strategy replies the run's outcome, and the history grows to follow the first `n + 1`. -/
theorem replay_step {P h rest : Hist} {r : TReq} {sent s' : World'} {o' : TOut}
    (hf : Follows h (P.take h.length)) (hd : P.drop h.length = (r, s', o') :: rest)
    (hs : SentAgree sent s') :
    runStrategy P h r sent = o' ∧
      Follows (h ++ [(r, sent, TOut.seen r sent o')]) (P.take (h.length + 1)) := by
  refine ⟨runStrategy_prefix hf hd hs, ?_⟩
  rw [take_succ_of_drop hd]
  exact Follows.snoc hf rfl hs rfl

/-- info: 'SolidCore.Refinement.Trace.runStrategy_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runStrategy_prefix

end SolidCore.Refinement.Trace
