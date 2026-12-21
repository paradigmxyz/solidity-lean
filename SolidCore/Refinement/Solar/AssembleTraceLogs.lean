import EthLib.Execution.Proofs.Evm.Call.StepRules

/-!
# A successful run of a frame never drops a log

The logs of a frame at its start are a prefix of its logs at the end of a successful run.

That holds for every runner of messages, at every fork and for every lawful gas meter.

EthLib's `StepRules` cannot give this, since its `static` rule only gives `StaticStep`, which
says nothing of the logs. So this file mirrors the structure of `StepRules`:

* `LogsKept a b`: `b` has the logs of `a`. Every step that only reads keeps it.
* `LogsLe a b`: the logs of `a` are a prefix of those of `b`. LOG pushes one log, SELFDESTRUCT
  pushes at most one transfer log (EIP-7708, from Glamsterdam) and a caller appends the logs of a
  child that succeeds.
* `LogsResult evm result`: a step that gives the next frame is `LogsLe`. A step that sends a
  message keeps the logs in the caller frame, and the frame that resumes has the logs of
  `incorporateChild` of the caller and the child, whatever the child.

`logs_step` proves `LogsResult` of every successful step, and `rel_runFrame` (with the trivial
invariant and the trivial fact about messages) lifts it to `logsLe_runFrame`.

* `logs_prefix_runFrame`: the statement at Fusaka with the `Nat` meter.
* `logs_resume`, `logs_prefix_resume`: what the frame that resumes after a call or a creation
  holds, for use at the sites of calls.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceLogs

open EthLib EthLib.Execution EthLib.Execution.Evm
open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The relations -/

/-- The second frame has the logs of the first. -/
def LogsKept (a b : Evm fork Meter) : Prop := b.substate.logs = a.substate.logs

/-- The logs of the first frame are a prefix of the logs of the second. -/
def LogsLe (a b : Evm fork Meter) : Prop := a.substate.logs.toList <+: b.substate.logs.toList

omit [GasMeter Meter] in
/-- Every frame keeps its logs. -/
theorem LogsKept.refl (evm : Evm fork Meter) : LogsKept evm evm := rfl

omit [GasMeter Meter] in
/-- Two steps that keep the logs keep them together. -/
theorem LogsKept.trans {a b c : Evm fork Meter} (hab : LogsKept a b) (hbc : LogsKept b c) :
    LogsKept a c :=
  Eq.trans hbc hab

omit [GasMeter Meter] in
/-- A step that keeps the substate keeps the logs. -/
theorem LogsKept.of_sameContext {a b : Evm fork Meter} (h : SameContext a b) : LogsKept a b := by
  unfold LogsKept
  rw [h.substate]

omit [GasMeter Meter] in
/-- A move of the program counter keeps the logs. -/
theorem LogsKept.advance {a b : Evm fork Meter} (h : LogsKept a b) (n : Nat := 1) :
    LogsKept a (Evm.advance b n) := h

omit [GasMeter Meter] in
/-- A change of the memory keeps the logs. -/
theorem LogsKept.withMemory (evm : Evm fork Meter) (memory : ByteArray) :
    LogsKept evm { evm with memory } := rfl

omit [GasMeter Meter] in
/-- Every frame is related to itself. -/
theorem LogsLe.refl (evm : Evm fork Meter) : LogsLe evm evm := List.prefix_refl _

omit [GasMeter Meter] in
/-- Two related steps make one. -/
theorem LogsLe.trans {a b c : Evm fork Meter} (hab : LogsLe a b) (hbc : LogsLe b c) :
    LogsLe a c :=
  List.IsPrefix.trans hab hbc

omit [GasMeter Meter] in
/-- A step that keeps the logs is related. -/
theorem LogsLe.of_kept {a b : Evm fork Meter} (h : LogsKept a b) : LogsLe a b := by
  unfold LogsLe
  rw [h]
  exact List.prefix_refl _

/-! ## The steps that only read -/

omit [GasMeter Meter] in
/-- A record of the read of an account keeps the logs. -/
theorem logsKept_recordAccountRead (evm : Evm fork Meter) (address : Address) :
    LogsKept evm (recordAccountRead evm address) := rfl

omit [GasMeter Meter] in
/-- A record of the read of a storage key keeps the logs. -/
theorem logsKept_recordStorageRead (evm : Evm fork Meter) (address : Address) (key : Bytes32) :
    LogsKept evm (recordStorageRead evm address key) := rfl

omit [GasMeter Meter] in
/-- An access to an address keeps the logs. -/
theorem logsKept_accessAddress (evm : Evm fork Meter) (address : Address) :
    LogsKept evm (accessAddress evm address).2 := by
  obtain ⟨_, h⟩ := accessAddress_snd evm address
  unfold LogsKept
  rw [h]

omit [GasMeter Meter] in
/-- An access to a storage key keeps the logs. -/
theorem logsKept_accessStorageKey (evm : Evm fork Meter) (address : Address) (key : Bytes32) :
    LogsKept evm (accessStorageKey evm address key).2 := by
  obtain ⟨_, h⟩ := accessStorageKey_snd evm address key
  unfold LogsKept
  rw [h]

/-- An exceptional halt keeps the logs. -/
theorem logsKept_exceptionalHalt (evm : Evm fork Meter) (e : EvmError) :
    LogsKept evm (exceptionalHalt evm e) := rfl

/-- BALANCE keeps the logs. -/
theorem logsKept_balanceStep {evm after : Evm fork Meter} (h : balanceStep evm = .ok after) :
    LogsKept evm after := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  rcases hacc : accessAddress e1 (toAddressMasked w) with ⟨cold, e2⟩
  simp only [hacc] at h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have ha : LogsKept e1 e2 := by
    have := logsKept_accessAddress e1 (toAddressMasked w)
    rwa [hacc] at this
  exact ((((LogsKept.of_sameContext (popWord_sameContext h1)).trans ha).trans
    (LogsKept.of_sameContext (chargeGas_sameContext h3))).trans
    (logsKept_recordAccountRead _ _)).trans
    (LogsKept.of_sameContext (pushWord_sameContext h4)) |>.advance

/-- EXTCODESIZE keeps the logs. -/
theorem logsKept_extcodesizeStep {evm after : Evm fork Meter}
    (h : extcodesizeStep evm = .ok after) : LogsKept evm after := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  rcases hacc : accessAddress e1 (toAddressMasked w) with ⟨cold, e2⟩
  simp only [hacc] at h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨code, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have ha : LogsKept e1 e2 := by
    have := logsKept_accessAddress e1 (toAddressMasked w)
    rwa [hacc] at this
  exact ((((LogsKept.of_sameContext (popWord_sameContext h1)).trans ha).trans
    (LogsKept.of_sameContext (chargeGas_sameContext h3))).trans
    (logsKept_recordAccountRead _ _)).trans
    (LogsKept.of_sameContext (pushWord_sameContext h5)) |>.advance

/-- EXTCODEHASH keeps the logs. -/
theorem logsKept_extcodehashStep {evm after : Evm fork Meter}
    (h : extcodehashStep evm = .ok after) : LogsKept evm after := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  rcases hacc : accessAddress e1 (toAddressMasked w) with ⟨cold, e2⟩
  simp only [hacc] at h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have ha : LogsKept e1 e2 := by
    have := logsKept_accessAddress e1 (toAddressMasked w)
    rwa [hacc] at this
  exact ((((LogsKept.of_sameContext (popWord_sameContext h1)).trans ha).trans
    (LogsKept.of_sameContext (chargeGas_sameContext h3))).trans
    (logsKept_recordAccountRead _ _)).trans
    (LogsKept.of_sameContext (pushWord_sameContext h4)) |>.advance

/-- EXTCODECOPY keeps the logs. -/
theorem logsKept_extcodecopyStep {evm after : Evm fork Meter}
    (h : extcodecopyStep evm = .ok after) : LogsKept evm after := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨st, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨off, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨sz, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  rcases hacc : accessAddress e4 (toAddressMasked w) with ⟨cold, e5⟩
  simp only [hacc] at h
  obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨code, h7, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have ha : LogsKept e4 e5 := by
    have := logsKept_accessAddress e4 (toAddressMasked w)
    rwa [hacc] at this
  exact (((((((LogsKept.of_sameContext (popWord_sameContext h1)).trans
    (LogsKept.of_sameContext (popWord_sameContext h2))).trans
    (LogsKept.of_sameContext (popWord_sameContext h3))).trans
    (LogsKept.of_sameContext (popWord_sameContext h4))).trans ha).trans
    (LogsKept.of_sameContext (chargeGasAndMemory_sameContext h6))).trans
    (logsKept_recordAccountRead _ _)).trans (LogsKept.withMemory _ _) |>.advance

/-- Each instruction that reads another account keeps the logs. -/
theorem logsKept_accountStep {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : accountStep fork op = some run) {evm after : Evm fork Meter}
    (h : run evm = .ok after) : LogsKept evm after := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hstep
  case balance => subst hstep; exact logsKept_balanceStep h
  case extcodesize => subst hstep; exact logsKept_extcodesizeStep h
  case extcodecopy => subst hstep; exact logsKept_extcodecopyStep h
  case selfbalance =>
    split at hstep
    · cases hstep
      exact (logsKept_recordAccountRead _ _).trans
        (LogsKept.of_sameContext (readFrame_sameContext h))
    · cases hstep
  case extcodehash =>
    split at hstep
    · cases hstep; exact logsKept_extcodehashStep h
    · cases hstep

/-- SLOAD keeps the logs. -/
theorem logsKept_sloadStep {evm after : Evm fork Meter} (h : sloadStep evm = .ok after) :
    LogsKept evm after := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  rcases hacc : accessStorageKey e1 e1.message.currentTarget (U256.toBeBytes w) with ⟨cold, e2⟩
  simp only [hacc] at h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have ha : LogsKept e1 e2 := by
    have := logsKept_accessStorageKey e1 e1.message.currentTarget (U256.toBeBytes w)
    rwa [hacc] at this
  exact ((((LogsKept.of_sameContext (popWord_sameContext h1)).trans ha).trans
    (LogsKept.of_sameContext (chargeGas_sameContext h3))).trans
    (logsKept_recordStorageRead _ _ _)).trans
    (LogsKept.of_sameContext (pushWord_sameContext h4)) |>.advance

/-- RETURN and REVERT keep the logs. -/
theorem logsKept_returnOpStep {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : returnOpStep fork op = some run) {evm after : Evm fork Meter}
    (h : run evm = .ok after) : LogsKept evm after := by
  cases op <;> simp only [returnOpStep, Option.some.injEq, reduceCtorEq] at hstep
  case «return» => subst hstep; exact LogsKept.of_sameContext (returnStep_sameContext h)
  case revert =>
    split at hstep
    · cases hstep; exact LogsKept.of_sameContext (revertStep_sameContext h)
    · cases hstep

/-! ## The writes -/

/-- A successful SSTORE keeps the logs: it writes the state and the refund counter. -/
theorem logsKept_sstoreStep {evm after : Evm fork Meter} (h : sstoreStep evm = .ok after) :
    LogsKept evm after := by
  unfold Evm.sstoreStep at h
  split at h
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨⟨k, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨n, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  have c2 : LogsKept evm e2 :=
    LogsKept.of_sameContext ((popWord_sameContext h1).trans (popWord_sameContext h2))
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rcases hpair : accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes k) with
      ⟨cold, e3⟩
    have ha :
        LogsKept evm (recordStorageRead e3 e2.message.currentTarget (U256.toBeBytes k)) := by
      have := logsKept_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes k)
      rw [hpair] at this
      exact (c2.trans this).trans (logsKept_recordStorageRead _ _ _)
    simp only [hpair] at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
      have m5 : LogsKept evm e5 :=
        ha.trans (LogsKept.of_sameContext ((sameContext_refillStateGas _ _).trans
          ((chargeGas_sameContext h4).trans (chargeStateGas_sameContext h5))))
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · obtain ⟨st, -, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact m5
    · exact ha.trans (logsKept_exceptionalHalt _ _)

/-- A successful TSTORE keeps the logs. -/
theorem logsKept_tstoreStep {evm after : Evm fork Meter} (h : tstoreStep evm = .ok after) :
    LogsKept evm after := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · cases h
    exact (show LogsKept evm e3 from LogsKept.of_sameContext ((popWord_sameContext h1).trans
      ((popWord_sameContext h2).trans (chargeGas_sameContext h3))))

/-- A transfer log pushes at most one log after the others. -/
theorem prefix_pushTransferLog (logs : Array Blocks.Log) (sender recipient : Address)
    (amount : U256) :
    logs.toList <+: (pushTransferLog fork logs sender recipient amount).toList := by
  unfold pushTransferLog
  split
  · simp
  · exact List.prefix_refl _

omit [GasMeter Meter] in
/-- The end of a successful SELFDESTRUCT keeps the earlier logs.

From Glamsterdam it may push the transfer log of EIP-7708. -/
theorem logsLe_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    LogsLe evm after := by
  unfold finishSelfdestruct at h
  split at h
  · cases h
  · obtain ⟨st, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact prefix_pushTransferLog _ _ _ _

/-- A successful SELFDESTRUCT keeps the earlier logs. -/
theorem logsLe_selfdestructStep {evm after : Evm fork Meter}
    (h : selfdestructStep fork evm = .ok after) : LogsLe evm after := by
  unfold Evm.selfdestructStep at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  rcases hacc : accessAddress e1 (toAddressMasked w) with ⟨cold, e2⟩
  simp only [hacc] at h
  have ha := logsKept_accessAddress e1 (toAddressMasked w)
  rw [hacc] at ha
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  have c : LogsKept evm (recordAccountRead e2 (toAddressMasked w)) :=
    ((LogsKept.of_sameContext (popWord_sameContext h1)).trans ha).trans
      (logsKept_recordAccountRead _ _)
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    exact (LogsLe.of_kept (c.trans (LogsKept.of_sameContext
      ((chargeGas_sameContext h3).trans (chargeStateGas_sameContext h4))))).trans
      (logsLe_finishSelfdestruct h)
  · exact LogsLe.of_kept (c.trans (logsKept_exceptionalHalt _ _))

/-- A successful LOG pushes one log after the earlier ones. -/
theorem logsLe_logStep {n : Nat} {evm after : Evm fork Meter} (h : logStep n evm = .ok after) :
    LogsLe evm after := by
  obtain ⟨log, -, -, -, -, hsub⟩ := logStep_eq_ok h
  unfold LogsLe
  rw [hsub]
  simp

/-- Each successful instruction that gives the next frame keeps the earlier logs. -/
theorem logsLe_instruction {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hrun : instruction fork op = some run) (h : run evm = .ok after) : LogsLe evm after := by
  unfold Evm.instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · exact .of_kept (.of_sameContext (stackOnlyStep_sameContext hf h))
  rcases orElse_eq_some hrun with hf | hrun
  · exact .of_kept (.of_sameContext (controlFlowStep_sameContext hf h))
  rcases orElse_eq_some hrun with hf | hrun
  · exact .of_kept (.of_sameContext (memoryDataStep_sameContext hf h))
  rcases orElse_eq_some hrun with hf | hrun
  · exact .of_kept (logsKept_returnOpStep hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact .of_kept (.of_sameContext (environmentStep_sameContext hf h))
  rcases orElse_eq_some hrun with hf | hrun
  · exact .of_kept (logsKept_accountStep hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
    case sload => subst hf; exact .of_kept (logsKept_sloadStep h)
    case sstore => subst hf; exact .of_kept (logsKept_sstoreStep h)
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    · exact .of_kept (.of_sameContext (tloadStep_sameContext h))
    · exact .of_kept (logsKept_tstoreStep h)
  rcases orElse_eq_some hrun with hf | hf
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact logsLe_logStep h
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact logsLe_selfdestructStep h

/-! ## The calls and the creations -/

/-- What a step from `evm` gives, for the logs.

The next frame keeps the earlier logs.

A message is sent from a frame with the logs of `evm`.

The frame that resumes has the logs of the caller after it takes in the child, whatever the
child: the caller's logs then the child's when the child succeeds, else the caller's. -/
def LogsResult (evm : Evm fork Meter) : StepResult fork Meter → Prop
  | .next after => LogsLe evm after
  | .child caller _ resume => LogsKept evm caller ∧
      ∀ child after, resume child = .ok after →
        after.substate.logs = (incorporateChild fork caller child).substate.logs

/-- A result for a frame with the logs of `evm` is a result for `evm`. -/
theorem LogsResult.lift {evm evm' : Evm fork Meter} {result : StepResult fork Meter}
    (h : LogsKept evm evm') (r : LogsResult evm' result) : LogsResult evm result := by
  cases result with
  | next after => exact (LogsLe.of_kept h).trans r
  | child caller message resume => exact ⟨h.trans r.1, r.2⟩

/-- The logs of a caller after it takes in a child. -/
theorem logs_incorporateChild (caller child : Evm fork Meter) :
    (incorporateChild fork caller child).substate.logs =
      if child.error.isNone then caller.substate.logs ++ child.substate.logs
      else caller.substate.logs := by
  unfold incorporateChild
  split <;> simp_all

/-- A caller that takes in a child keeps its own logs first. -/
theorem logsLe_incorporateChild (caller child : Evm fork Meter) :
    LogsLe caller (incorporateChild fork caller child) := by
  unfold LogsLe
  rw [logs_incorporateChild]
  split
  · simp
  · exact List.prefix_refl _

/-- A caller that resumes after a call has the logs of the caller that takes in the child. -/
theorem logs_resumeCall {caller child after : Evm fork Meter} {newAccount : Nat}
    {outputStart outputSize : U256}
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    after.substate.logs = (incorporateChild fork caller child).substate.logs := by
  obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have : LogsKept (incorporateChild fork caller child)
      { (if child.error.isNone then incorporateChild fork caller child
          else refillStateGas (incorporateChild fork caller child) newAccount) with
        returnData := child.output } := by
    split <;> rfl
  exact (this.trans (LogsKept.of_sameContext (pushWord_sameContext h1)) :)

/-- A creator that resumes after a creation has the logs of the creator that takes in the child.
-/
theorem logs_resumeCreate {caller child after : Evm fork Meter} {newAccount : Nat}
    {address : Address} (h : resumeCreate fork caller newAccount address child = .ok after) :
    after.substate.logs = (incorporateChild fork caller child).substate.logs := by
  obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine ((?_ : LogsKept (incorporateChild fork caller child) _).trans
    (LogsKept.of_sameContext (pushWord_sameContext h1)) :)
  split <;> rfl

/-- A call that runs no message keeps the logs. -/
theorem logsKept_skipCall {evm after : Evm fork Meter} {gas reservoir : Nat}
    (h : skipCall evm gas reservoir = .ok after) : LogsKept evm after := by
  obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok h
  rfl

omit [GasMeter Meter] in
/-- The pops of the operands of a call keep the logs. -/
theorem logsKept_popCallOperands {kind : CallKind} {evm after : Evm fork Meter}
    {call : CallOperands} (h : popCallOperands kind evm = .ok (call, after)) :
    LogsKept evm after := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨v, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e6⟩, h6, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e7⟩, h7, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have p3 : LogsKept e2 e3 := by
    unfold popCallValue at h3
    split at h3
    · exact LogsKept.of_sameContext (popWord_sameContext h3)
    · cases h3
      exact LogsKept.refl _
  exact ((((((LogsKept.of_sameContext (popWord_sameContext h1)).trans
    (LogsKept.of_sameContext (popWord_sameContext h2))).trans p3).trans
    (LogsKept.of_sameContext (popWord_sameContext h4))).trans
    (LogsKept.of_sameContext (popWord_sameContext h5))).trans
    (LogsKept.of_sameContext (popWord_sameContext h6))).trans
    (LogsKept.of_sameContext (popWord_sameContext h7))

/-- The access to a delegate keeps the logs. -/
theorem logsKept_accessDelegation {evm after : Evm fork Meter} {address : Address}
    {known : Nat} {callee : Callee} (h : accessDelegation evm address known = .ok (callee, after)) :
    LogsKept evm after := by
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact (logsKept_accessAddress _ _).trans (logsKept_recordAccountRead _ _)
  · cases h
    exact LogsKept.refl _

/-- The payment of a call keeps the logs. -/
theorem logsKept_payCall {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    LogsKept evm after := by
  unfold payCall at h
  split at h
  · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact ((LogsKept.of_sameContext (chargeGas_sameContext h1)).trans
      (LogsKept.of_sameContext (chargeStateGas_sameContext h2))).trans
      (LogsKept.of_sameContext (chargeGas_sameContext h3))
  · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact LogsKept.of_sameContext (chargeGas_sameContext h1)

/-- A successful send of a message keeps the logs in the caller and in the frame that resumes. -/
theorem logsResult_genericCall {evm : Evm fork Meter} {message : Message fork}
    {newAccount : Nat} {outputStart outputSize : U256} {result : StepResult fork Meter}
    (h : genericCall evm message newAccount outputStart outputSize = .ok result) :
    LogsResult evm result := by
  unfold Evm.genericCall at h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact (LogsLe.of_kept ((LogsKept.of_sameContext (sameContext_returnData evm .empty)).trans
      ((LogsKept.of_sameContext (sameContext_refillStateGas _ newAccount)).trans
      (logsKept_skipCall hs))) :)
  · cases h
    exact ⟨rfl, fun _ _ hres => logs_resumeCall hres⟩

/-- The successful end of a call instruction keeps the logs. -/
theorem logsResult_finishCall {kind : CallKind} {call : CallOperands}
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    LogsResult evm result := by
  unfold Evm.finishCall at h
  split at h
  · cases h
  dsimp only at h
  have pre : LogsKept evm (recordAccountRead { evm with
      memory := memoryExtend evm.memory expandBy, gas := GasMeter.drain evm.gas }
      evm.message.currentTarget) := rfl
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact (LogsLe.of_kept ((pre.trans
      (LogsKept.of_sameContext (sameContext_refillStateGas _ _))).trans
      (logsKept_skipCall hs)) :)
  · exact LogsResult.lift pre (logsResult_genericCall h)

/-- A successful step of a call instruction keeps the logs. -/
theorem logsResult_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    LogsResult evm result := by
  unfold Evm.callStep at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have c1 := logsKept_popCallOperands h1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  rcases hacc : accessAddress e1 call.address with ⟨cold, e2⟩
  simp only [hacc] at h
  have ha := logsKept_accessAddress e1 call.address
  rw [hacc] at ha
  have s3 : LogsKept evm (recordAccountRead e2 call.address) :=
    (c1.trans ha).trans (logsKept_recordAccountRead e2 call.address)
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have s4 : LogsKept evm e4 := s3.trans (logsKept_accessDelegation h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      exact LogsResult.lift (s4.trans (logsKept_payCall h5)) (logsResult_finishCall h)
    · exact LogsLe.of_kept (s4.trans (logsKept_exceptionalHalt _ _))
  · exact LogsLe.of_kept (s3.trans (logsKept_exceptionalHalt _ _))

/-- A successful launch of a creation keeps the logs. -/
theorem logsResult_launchCreate {evm : Evm fork Meter} {value : U256}
    {initCode : ByteArray} {salt : Option U256} {result : StepResult fork Meter}
    (h : launchCreate evm value initCode salt = .ok result) :
    LogsResult evm result := by
  unfold Evm.launchCreate at h
  dsimp only at h
  have pre : LogsKept evm
      (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) := rfl
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact (LogsLe.of_kept (pre.trans (logsKept_skipCall hs)) :)
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  have c0 : LogsKept evm (recordAccountRead (accessAddress (recordAccountRead
      { evm with returnData := .empty } evm.message.currentTarget) address).2 address) :=
    (pre.trans (logsKept_accessAddress _ address)).trans (logsKept_recordAccountRead _ address)
  rcases keepReads_eq_ok h with hr | ⟨e, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := Base.bind_ok_iff.mp hr
    have ms : LogsKept evm { e2 with state } := show LogsKept evm e2 from c0.trans
      (LogsKept.of_sameContext ((chargeStateGas_sameContext h1).trans (chargeGas_sameContext h2)))
    split at hr
    · cases hr
      exact ⟨ms, fun _ _ hres => logs_resumeCreate hres⟩
    · obtain ⟨e3, h3, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
      exact LogsLe.of_kept (LogsKept.advance (ms.trans
        (LogsKept.of_sameContext (pushWord_sameContext h3))))
  · exact LogsLe.of_kept (c0.trans (logsKept_exceptionalHalt _ _))

/-- A successful step of CREATE or CREATE2 keeps the logs. -/
theorem logsResult_createStep {create2 : Bool} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep create2 evm = .ok result) :
    LogsResult evm result := by
  unfold Evm.createStep at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨salt, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
  have m4 : SameContext e3 e4 := by
    unfold popSalt at h4
    split at h4
    · obtain ⟨⟨_, e⟩, he, h4⟩ := Base.bind_ok_iff.mp h4
      cases h4
      exact popWord_sameContext he
    · cases h4
      exact SameContext.refl _
  have m5 : LogsKept evm e5 := LogsKept.of_sameContext (((((popWord_sameContext h1).trans
    (popWord_sameContext h2)).trans (popWord_sameContext h3)).trans m4).trans
    (chargeGasAndMemory_sameContext h5))
  unfold genericCreate at h
  split at h
  · cases h
  split at h
  · cases h
  exact LogsResult.lift m5 (logsResult_launchCreate h)

/-- A successful instruction that may send a message keeps the logs. -/
theorem logsResult_messageInstruction {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hrun : messageInstruction fork op = some run)
    (h : run evm = .ok result) : LogsResult evm result := by
  unfold Evm.messageInstruction at hrun
  cases hc : callInstruction (Meter := Meter) fork op with
  | some call =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at hrun
    subst hrun
    cases op <;> simp only [callInstruction, Option.some.injEq, reduceCtorEq] at hc
    all_goals first
      | (subst hc; exact logsResult_callStep h)
      | (split at hc
         · simp only [Option.some.injEq] at hc
           subst hc
           exact logsResult_callStep h
         · cases hc)
  | none =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hrun
    cases op <;> simp only [createInstruction, Option.some.injEq, reduceCtorEq] at hrun
    all_goals first
      | (subst hrun; exact logsResult_createStep h)
      | (split at hrun
         · simp only [Option.some.injEq] at hrun
           subst hrun
           exact logsResult_createStep h
         · cases hrun)

/-! ## A step and a run of a frame -/

/-- Every successful step of every frame keeps the logs.

A step that gives the next frame keeps the earlier logs. A step that sends a message keeps the
logs in the caller, and the frame that resumes has the logs of the caller that takes in the child.
-/
theorem logs_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) : LogsResult evm result := by
  unfold Evm.step at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i hop
        cases hr : ‹Evm fork Meter → Except EvmError (Evm fork Meter)› evm with
        | error => simp [hr, Functor.map, Except.map] at h
        | ok after =>
          simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
          subst h
          exact logsLe_instruction hop hr
      · split at h
        · rename_i hcall
          exact logsResult_messageInstruction hcall h
        · cases h
  · simp only [stopStep, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact LogsLe.of_kept (.of_sameContext (controlFlowStep_sameContext (op := .stop) rfl rfl))

/-- A step result for the logs keeps `LogsLe`, whatever the runner gives for the message. -/
theorem LogsResult.keeps {evm : Evm fork Meter} {result : StepResult fork Meter}
    (r : LogsResult evm result) :
    result.Keeps LogsLe (fun _ _ _ => True) evm := by
  cases result with
  | next after => exact r
  | child caller message resume =>
    refine ⟨LogsLe.of_kept r.1, fun child after hres _ => ?_⟩
    have h := r.2 child after hres
    refine (LogsLe.of_kept r.1).trans ((logsLe_incorporateChild caller child).trans ?_)
    unfold LogsLe
    rw [h]
    exact List.prefix_refl _

/-- A successful run of a frame keeps the logs it starts with as a prefix, for every runner of
messages, at every fork and for every lawful gas meter. -/
theorem logsLe_runFrame [LawfulGasMeter Meter] {bound : Nat}
    {runChild : MessageRunner fork Meter bound} {evm after : Evm fork Meter}
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    LogsLe evm after :=
  rel_runFrame (Inv := fun _ => True) (C := fun _ _ _ => True) LogsLe.refl LogsLe.trans
    (fun _ _ => trivial) (fun _ _ _ => LogsLe.of_kept (logsKept_exceptionalHalt _ _))
    (fun _ h => (logs_step h).keeps) (fun _ _ _ _ _ _ => trivial) trivial h

/-- **A successful run of a frame never drops a log**, at Fusaka with the `Nat` meter: the logs
of the frame at its start are a prefix of its logs at the end, for every runner of messages. -/
theorem logs_prefix_runFrame {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {evm after : Evm .fusaka Nat} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok after) :
    evm.substate.logs.toList <+: after.substate.logs.toList :=
  logsLe_runFrame h

/-! ## The sites of calls -/

/-- A step that sends a message, at every fork.

The caller frame has the logs of `evm`. The frame that resumes after the child has the caller's
logs then the child's when the child succeeds, and the caller's alone when it fails. -/
theorem logs_resume {evm caller child after : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (hres : resume child = .ok after) :
    caller.substate.logs = evm.substate.logs ∧
      after.substate.logs =
        if child.error.isNone then caller.substate.logs ++ child.substate.logs
        else caller.substate.logs := by
  have r := logs_step h
  exact ⟨r.1, (r.2 child after hres).trans (logs_incorporateChild caller child)⟩

/-- A step that sends a message, at Fusaka with the `Nat` meter, as prefixes of lists.

The caller frame has the logs of `evm`. When the child succeeds, the caller's logs then the
child's are a prefix of the logs of the frame that resumes (`logs_resume`: they are equal). When
the child fails, the caller's logs are a prefix of them (equal too). -/
theorem logs_prefix_resume {evm caller child after : Evm .fusaka Nat} {message : Message .fusaka}
    {resume : Evm .fusaka Nat → Except EvmError (Evm .fusaka Nat)}
    (h : step .fusaka evm = .ok (.child caller message resume)) (hres : resume child = .ok after) :
    caller.substate.logs = evm.substate.logs ∧
      (child.error = none →
        caller.substate.logs.toList ++ child.substate.logs.toList <+:
          after.substate.logs.toList) ∧
      (child.error ≠ none → caller.substate.logs.toList <+: after.substate.logs.toList) := by
  obtain ⟨hc, ha⟩ := logs_resume h hres
  refine ⟨hc, fun he => ?_, fun he => ?_⟩
  · rw [ha, he]
    simp
  · rw [ha]
    cases hce : child.error with
    | none => exact absurd hce he
    | some _ => simp

end SolidCore.Refinement.Solar.AssembleTraceLogs

/--
info: 'SolidCore.Refinement.Solar.AssembleTraceLogs.logs_prefix_runFrame' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SolidCore.Refinement.Solar.AssembleTraceLogs.logs_prefix_runFrame
