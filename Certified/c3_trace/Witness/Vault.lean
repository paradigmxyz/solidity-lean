import Certified.c3_trace.Witness.Env

/-!
# The witness on StrategyVault's exact bytecode (CALL_TRACE_DESIGN.md §4.4)

All runs are EthLib's (`processMessage`, `Shapes.Target.runWithIn`), evaluated by the kernel through
the fuel mirror `pmF` (`Runner.lean`, `pmF_sound`) from the environments of `Env.lean`.

* `callback` (the reentrant callback, in `env`): the vault's frame for `harvestAndWithdraw()` runs 43
  plain steps and then CALLs `B` (`harvest()`); EthLib's run of that message from the frame's state
  succeeds, logs nothing, and contains a nested frame of the vault's own code entered by `B` with
  `setStrategy(0x4000)`'s calldata, which succeeds and writes slot 0 from `0x3000` to `0x4000`; the
  vault's slot 0 reads `0x3000` when the CALL is sent and `0x4000` when it returns.
* `run_env0`: in `env0` (`B` makes no callback) the whole call succeeds, returns 7, logs nothing and
  ends with `strategy = 0x3000`, `totalLoss = 5`, `lastProfit = 7`.
* `run_envR`: with a strategy that reverts, the call fails and changes nothing (the bytes-level
  counterfactual: a failing callee does not give a successful observation).
* `nonce_self`: the vault's account has nonce 1 in `env`'s state.

Not proved here: `Shapes.Target.runWithIn env gas code call = some obs` with `obs.success` for the
reentrant `env` as one kernel evaluation (the kernel's evaluation of the whole run grows past 16 GB
at the vault's SLOAD after the second CALL returns, top-frame steps 80 to 86, while each part above fits
in about 5 GB), `SitesRunRIn`, and the source-level counterfactual `Trace.Source.runS w σFail fuel c call`
(it needs SolidCore's checked contract evaluated by the kernel).
-/

namespace C3Witness

open SolarTV SolidCore.Refinement SolidCore.Refinement.Shapes
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State

/-- An address as EthLib's. -/
abbrev addrA (n : Nat) : Address := SolidCore.Refinement.Target.address n

/-- The vault's address. -/
abbrev selfA : Address := addrA selfAddress

/-- The vault's storage slot `n` in a state. -/
def slotOf (st : TransactionState) (n : Nat) : Nat :=
  (st.getStorage selfA (SolidCore.Refinement.Target.storageKey n)).toNat

/-- The ABI word `n < 256` as 32 bytes. -/
def word (n : Nat) : List Nat := List.replicate 31 0 ++ [n]

/-- `harvest()`'s calldata. -/
def harvestCD : List UInt8 := [0x46, 0x41, 0x25, 0x7d]

/-- `setStrategy(0x4000)`'s calldata. -/
def setCD : List UInt8 := [0x33, 0xa1, 0x00, 0xca] ++ List.replicate 30 0 ++ [0x40, 0x00]

/-- A check on what `pmF` returns. -/
def runCheck (x : Option (Except EvmError E × Frame)) (P : E → Bool) : Bool :=
  match x with
  | some (.ok e, _) => P e
  | _ => false

theorem of_runCheck {x : Option (Except EvmError E × Frame)} {P : E → Bool}
    (h : runCheck x P = true) : ∃ e f, x = some (.ok e, f) ∧ P e = true := by
  unfold runCheck at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · cases h

/-- The observation's fields the witness reads. -/
def obsCheck (o : Observable) (out s0 s1 s2 : Nat) : Bool :=
  o.success && o.output == word out && o.logs == [] && o.storage 0 == s0 && o.storage 1 == s1 &&
    o.storage 2 == s2

/-! ## The call in `env0`: no callback -/

set_option maxRecDepth 100000 in
theorem run0_check : runCheck (pmF 4 400 (Final.Target.messageWith gas code call)
    (preStateInH Hl env0 code call) Substate.empty) (fun e => obsCheck (obsOf call e) 7 addrB 5 7) = true := by
  decide +kernel

/-- **The call succeeds in `env0`** (`B` makes no callback): `harvestAndWithdraw()` returns the profit 7,
logs nothing, and leaves `strategy = B`, `totalLoss = 5`, `lastProfit = 7`. -/
theorem run_env0 : ∃ obs, Target.runWithIn env0 gas code call = some obs ∧ obs.success = true ∧
    obs.output = word 7 ∧ obs.logs = [] ∧ obs.storage 0 = addrB ∧ obs.storage 1 = 5 ∧
    obs.storage 2 = 7 := by
  obtain ⟨e, f, hx, hp⟩ := of_runCheck run0_check
  rw [← preStateIn_env0] at hx
  refine ⟨_, runWithIn_of_pmF hx, ?_⟩
  simp only [obsCheck, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hp
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## The call with a reverting strategy -/

set_option maxRecDepth 100000 in
theorem runR_check : runCheck (pmF 4 400 (Final.Target.messageWith gas code call)
    (preStateInH Hl envR code call) Substate.empty) (fun e => !(obsOf call e).success) = true := by
  decide +kernel

/-- **A failing strategy makes the call fail**: with a strategy that reverts, `harvestAndWithdraw()`
fails, logs nothing and leaves the storage as it was. -/
theorem run_envR : ∃ obs, Target.runWithIn envR gas code call = some obs ∧ obs.success = false ∧
    obs.logs = [] ∧ obs.storage = slotValue call.storage := by
  obtain ⟨e, f, hx, hp⟩ := of_runCheck runR_check
  rw [← preStateIn_envR] at hx
  refine ⟨_, runWithIn_of_pmF hx, ?_⟩
  have hs : (obsOf call e).success = false := by simpa using hp
  refine ⟨hs, ?_, ?_⟩
  · simp only [obsOf] at hs ⊢; simp [hs]
  · funext slot; simp only [obsOf] at hs ⊢; simp [hs]

/-! ## The reentrant callback, in `env` -/

/-- The message of the call. -/
def msg0 : Message .fusaka := Final.Target.messageWith gas code call

/-- The frame `processMessage` runs for the call from the state `st` (`processMessage_frame`). -/
def frame0 (st : TransactionState) : E :=
  startFrame msg0 (startState .fusaka msg0 st) Substate.empty (GasMeter.start msg0.gas msg0.reservoir)

/-- The frame a run of `pmF` recorded with exactly one nested frame: the frame's result and the
nested frame's message, state, substate and result. -/
def nestedOf : Option (Except EvmError E × Frame) →
    Option (E × Message .fusaka × TransactionState × Substate × E)
  | some (.ok evB, .mk _ _ _ _ [.mk mN stN ssN (.ok evN) _]) => some (evB, mN, stN, ssN, evN)
  | _ => none

theorem nestedOf_spec {x : Option (Except EvmError E × Frame)} {evB evN : E} {mN : Message .fusaka}
    {stN : TransactionState} {ssN : Substate} (h : nestedOf x = some (evB, mN, stN, ssN, evN)) :
    ∃ m st ss r kN, x = some (.ok evB, .mk m st ss r [.mk mN stN ssN (.ok evN) kN]) := by
  unfold nestedOf at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, _, _, rfl⟩
  · cases h

/-- The checks of the callback on the run's frame after `n` steps. -/
def chkB (x : Option E) : Bool :=
  match x with
  | some e =>
    match step .fusaka e with
    | .ok (.child caller m _) =>
      m.caller == selfA && m.currentTarget == addrA addrB && m.data.data.toList == harvestCD &&
        slotOf caller.state 0 == addrB &&
        match nestedOf (pmF 3 400 m caller.state caller.substate.child) with
        | some (evB, mN, stN, _, evN) =>
          evB.error.isNone && evB.substate.logs.size == 0 && slotOf evB.state 0 == addrC &&
            mN.caller == addrA addrB && mN.currentTarget == selfA && mN.codeAddress == some selfA &&
            mN.code.data.toList == code.data.toList && mN.data.data.toList == setCD &&
            evN.error.isNone && slotOf stN 0 == addrB && slotOf evN.state 0 == addrC
        | none => false
    | _ => false
  | none => false

set_option maxRecDepth 100000 in
theorem chkB_ok : chkB (stepsN 43 (frame0 (preStateInH Hl env code call))) = true := by
  decide +kernel

theorem msg0_noTransfer : ¬(msg0.shouldTransferValue = true ∧ msg0.value ≠ 0) := by decide

theorem msg0_noPrecompile : precompileAddress .fusaka msg0 = none := by decide

/-- **The reentrant callback, on EthLib's run of the exact bytecode in `env`**: `processMessage` runs the
vault's frame `frame0` (`processMessage_frame`); after 43 plain steps the frame's run is the run from
`e43`, whose next step is a CALL of `harvest()` from the vault to `B`, sent when the vault's slot 0
holds `B` (`0x3000`). EthLib's run of that message from the frame's state succeeds, logs nothing, and
returns with the vault's slot 0 holding `0x4000`; it ran exactly one message, a frame of the vault's
own code (`codeAddress` the vault, the same bytes) entered by `B` with `setStrategy(0x4000)`'s
calldata, which `processMessage` runs to success, its slot 0 going from `0x3000` to `0x4000`. -/
theorem callback :
    (processMessage (Meter := Nat) .fusaka msg0 (Target.preStateIn env code call) Substate.empty).map
        Subtype.val =
      (runFrame (step .fusaka) (step_decreases .fusaka) msg0.gas (runner msg0.gas)
        (frame0 (Target.preStateIn env code call))
        (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))).map
        (rollbackOnError (Target.preStateIn env code call)) ∧
    ∃ (e43 caller : E) (m : Message .fusaka) (resume : E → Except EvmError E),
      stepsN 43 (frame0 (Target.preStateIn env code call)) = some e43 ∧
      (∃ w, runFrame (step .fusaka) (step_decreases .fusaka) msg0.gas (runner msg0.gas)
          (frame0 (Target.preStateIn env code call)) (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) =
        runFrame (step .fusaka) (step_decreases .fusaka) msg0.gas (runner msg0.gas) e43 w) ∧
      step .fusaka e43 = .ok (.child caller m resume) ∧
      m.caller = selfA ∧ m.currentTarget = addrA addrB ∧ m.data.data.toList = harvestCD ∧
      slotOf caller.state 0 = addrB ∧
      ∃ (evB : E) (mN : Message .fusaka) (stN : TransactionState) (ssN : Substate) (evN : E)
        (kN : List Frame),
        (processMessage (Meter := Nat) .fusaka m caller.state caller.substate.child).map Subtype.val =
          .ok evB ∧
        Sound (.mk m caller.state caller.substate.child (.ok evB) [.mk mN stN ssN (.ok evN) kN]) ∧
        evB.error = none ∧ evB.substate.logs.size = 0 ∧ slotOf evB.state 0 = addrC ∧
        (processMessage (Meter := Nat) .fusaka mN stN ssN).map Subtype.val = .ok evN ∧
        mN.caller = addrA addrB ∧ mN.currentTarget = selfA ∧ mN.codeAddress = some selfA ∧
        mN.code.data.toList = code.data.toList ∧ mN.data.data.toList = setCD ∧
        evN.error = none ∧ slotOf stN 0 = addrB ∧ slotOf evN.state 0 = addrC := by
  refine ⟨processMessage_frame msg0_noTransfer msg0_noPrecompile, ?_⟩
  have h := chkB_ok
  rw [← preStateIn_env] at h
  unfold chkB at h
  split at h
  · rename_i e43 h43
    split at h
    · rename_i caller m resume hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hc, ht⟩, hd⟩, hsl⟩, h⟩ := h
      split at h
      · rename_i evB mN stN ssN evN hn
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hN1⟩, hN2⟩, hN3⟩, hN4⟩, hN5⟩, hN6⟩, hN7⟩, hN8⟩ := h
        obtain ⟨m', st', ss', r', kN, hx⟩ := nestedOf_spec hn
        obtain ⟨hq, hsound⟩ := pmF_sound _ _ _ _ _ _ _ hx
        obtain ⟨kids, hf⟩ := pmF_frame hx
        cases hf
        have hs2 := hsound
        cases hs2 with
        | mk _ hkids =>
          have hkid := hkids _ (List.mem_singleton_self _)
          cases hkid with
          | mk hqN _ =>
            obtain ⟨w, hw⟩ := runFrame_stepsN (runner msg0.gas) 43 _ _ h43
              (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
            exact ⟨e43, caller, m, resume, h43, ⟨w, hw⟩, hs, hc, ht, hd, hsl, evB, mN, stN, ssN, evN, kN,
              hq, hsound, hB1, hB2, hB3, hqN, hN1, hN2, hN3, hN4, hN5, hN6, hN7, hN8⟩
      · cases h
    · cases h
  · cases h

/-- The vault's account has nonce 1 in `env`'s state (the callee premises ask nonce ≥ 1). -/
theorem nonce_self : ((Target.preStateIn env code call).getAccount selfA).nonce = 1 := by
  rw [preStateIn_env]; decide +kernel

/-- info: 'C3Witness.run_env0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_env0

/-- info: 'C3Witness.run_envR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_envR

/-- info: 'C3Witness.callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms callback

/-- info: 'C3Witness.nonce_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonce_self

end C3Witness
