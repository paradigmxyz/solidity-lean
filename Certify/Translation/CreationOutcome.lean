import Certify.Translation.ProofOrNone

/-!
A separate, data-only diagnostic. A Solidity constructor can deliberately
revert. That is not an installed product and a blocked proof is not evidence
of a revert. Check both exact executions, including the ABI revert data
and the actual REVERT error, not just success = false.

This uses the same creation frame as CreationInput.installed; it does not
claim transaction validity, or certify a runtime on an uninstalled path.
-/

namespace Certify.Translation.Images.Rollback

open SolidCore.Solidity SolidCore.Refinement SolarTV
open EthLib.Base EthLib.Execution EthLib.Execution.State EthLib.Execution.Evm

private abbrev Finished :=
  { evm : Evm .fusaka Nat // GasMeter.gasHeld evm.gas ≤ SolidCore.Refinement.gasLimit }

private def actual (code : ByteArray) : Except EvmError Finished :=
  processMessage (Meter := Nat) .fusaka (Target.message code deployCall)
    (Target.preState code deployCall) Substate.empty

/-- Factor Target.run's observation at the fixed deployment input. -/
private def project (e : Evm .fusaka Nat) (success : Bool) : Observable :=
  { success
    output := e.output.toList.map (·.toNat)
    logs :=
      if success then
        e.substate.logs.toList.map fun log =>
          (log.topics.map fun topic => bytesToNat topic.toList,
            log.data.toList.map (·.toNat))
      else []
    storage := fun slot =>
      if success then (e.state.getStorage (Target.address selfAddress) (Target.storageKey slot)).toNat
      else slotValue deployCall.storage slot }

private def observe : Except EvmError Finished → Option Observable
  | .error _ => none
  | .ok ⟨evm, _⟩ => some (project evm evm.error.isNone)

private theorem sameRun (code : ByteArray) :
    ethLib.run code deployCall = observe (actual code) := by
  dsimp only [ethLib, Target.run, observe, actual, project]
  cases processMessage (Meter := Nat) .fusaka (Target.message code deployCall)
      (Target.preState code deployCall) Substate.empty <;> rfl

def refusal (data : List Nat) : Observable :=
  { success := false, output := data, logs := [], storage := slotValue deployCall.storage }

private theorem reflected {code : ByteArray} {e : Finished} {data : List Nat}
    (raw : actual code = .ok e) (reason : e.val.error = some .revert)
    (bytes : e.val.output.toList.map UInt8.toNat = data) :
    ethLib.run code deployCall = some (refusal data) :=
  let fail : e.val.error.isNone = false := congrArg Option.isNone reason
  let pre : ethLib.run code deployCall = some (project e.val e.val.error.isNone) :=
    (sameRun code).trans (congrArg observe raw)
  let post : ethLib.run code deployCall = some (refusal (e.val.output.toList.map UInt8.toNat)) :=
    pre.trans (congrArg (fun b => some (project e.val b)) fail)
  post.trans (congrArg (fun out => some (refusal out)) bytes)

def frame (q : Job) (init : ByteArray) : CreationInput := ⟨init, q.args⟩

def Matched (q : Job) (init : ByteArray) (data : List Nat) : Prop :=
  let x := frame q init
  (∃ c state why, Reads q c ∧ x.canonical c = true ∧
    x.source c = some (.reverted state why) ∧
    Source.ABI.Contract.encodeRevertData? c.core why = some data ∧
    SolidCore.Refinement.Source.observe deployCall
      { success := false, output := data, state := state } = refusal data) ∧
  (∃ e, actual x.bytes = .ok e ∧ e.val.error = some .revert) ∧
  ethLib.run x.bytes deployCall = some (refusal data)

def inspect (q : Job) (init : ByteArray) : Option { data : List Nat // Matched q init data } :=
  let x := frame q init
  match src : SourceFile.resolve q.file with
  | none => none
  | some r =>
    if name : r.contract = q.name then
      match checked : TypeCheck.CheckedInput.contract r.unit q.name with
      | .error _ => none
      | .ok c =>
        if canonical : x.canonical c = true then
          match hs : x.source c with
          | some (.reverted st why) =>
            match revertData : Source.ABI.Contract.encodeRevertData? c.core why with
            | none => none
            | some data =>
              match raw : actual x.bytes with
              | .error _ => none
              | .ok e =>
                if reason : e.val.error = some .revert then
                  if out : e.val.output.toList.map UInt8.toNat = data then
                    some ⟨data, ⟨c, st, why, ⟨r, src, name, checked⟩, canonical, hs,
                      revertData, rfl⟩, ⟨e, raw, reason⟩, reflected raw reason out⟩
                  else none
                else none
          | _ => none
        else none
    else none

variable {q : Job} {init : ByteArray} {data : List Nat}

theorem Matched.not_ready (h : Matched q init data) : ¬Ready q :=
  fun ready =>
    let ⟨c, _, _, read, _, hs, _⟩ := h.1
    let ⟨e, _, read', ok, _⟩ := ready
    let stopped : start q c = none := congrArg resultState hs
    let conflict := stopped.symm.trans ((congrArg (start q) (read.unique read')).trans ok)
    nomatch conflict

theorem Matched.no_deployment (h : Matched q init data)
    (code : ByteArray) (slots : List (Nat × Nat)) :
    ¬Deploys (frame q init).bytes code slots :=
  fun dep =>
    let ⟨_, hit, succeeded, _⟩ := dep
    Bool.false_ne_true ((congrArg Observable.success (Option.some.inj (h.2.2.symm.trans hit))).trans succeeded)

theorem Matched.unique {other : List Nat} (h : Matched q init data) (k : Matched q init other) :
    data = other :=
  congrArg Observable.output (Option.some.inj (h.2.2.symm.trans k.2.2))

end Certify.Translation.Images.Rollback
