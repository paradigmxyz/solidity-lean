import Certified.c3_trace.Witness.Vault

/-!
# The reentrant run in `env`, evaluated by checkpoints (CALL_TRACE_DESIGN.md §4.4)

`Vault.lean` proves the callback and the runs in `env0` and `envR`; evaluating the whole run in `env`
as one kernel term grows past 16 GB after the nested frame (the vault's state and substate are then
lazy terms the later steps force again and again). Here the vault's top frame (101 steps) runs in three
stages, and at each checkpoint the frame is replaced by a literal `E` (its stack, memory, gas and return
data as values, its state and substate as small `ExtTreeMap.ofList` maps in the order the run inserts
their keys, its message, code and jump table as `msg0`'s):

* `L0_eq`: 43 plain steps from the frame `processMessage` starts reach `L0`, the frame at the CALL of
  `harvest()` on `B` (pc 253);
* `L1_eq`: that CALL, run by `childF` (B's frame and, inside it, the vault's own frame for
  `setStrategy(0x4000)`), and the step's resume reach `L1` (pc 254), whose state has slot 0 = 0x4000;
* `rest_check`: from `L1`, `rfF` runs the remaining 57 steps (with the CALL of `withdraw(5)`) to
  RETURN, and the observation is checked.

`L0_eq` and `L1_eq` are equations between the computed frame and the literal, proved by `Eq.refl`
and checked by the kernel alone (`kernel_rfl`: the elaborator's defeq check is not used); `rest_check`
is `decide +kernel`. `stepsN`/`runFrame_stepsN`, `stepChild_runFrame` and `rfF_sound` carry
`runFrame` through the three stages, and `processMessage_frame` gives `processMessage`'s result.

Peak memory of one `lean` process: the imports alone 2.06 GB; with `L0_eq` 3.05 GB; with
`L1_eq` 3.58 GB; with `rest_check` 3.57 GB; the whole file 3.59 GB, about 30 s.
-/

namespace C3Witness

open SolarTV SolidCore.Refinement SolidCore.Refinement.Shapes
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State

open Lean Elab Command Term Meta in
/-- kernel_rfl n : lhs = rhs adds the theorem n proved by Eq.refl lhs, checked by the kernel only. -/
elab "kernel_rfl " n:ident " : " t:term : command => do
  let declName := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let ty ← elabType t
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let some (_, lhs, _) := ty.eq? | throwError "kernel_rfl: not an equation"
    let prf ← mkEqRefl lhs
    addDecl (.thmDecl { name := declName, levelParams := [], type := ty, value := prf })

def st0H : TransactionState := preStateInH Hl env code call

def stepChild (e : E) : Option E :=
  if e.running then
    match step .fusaka e with
    | .ok (.child caller m resume) =>
      match childF 3 400 caller m with
      | some (.ok c, _) => match resume c with | .ok a => some a | .error _ => none
      | _ => none
    | _ => none
  else none

abbrev key0 : Bytes32 := SolidCore.Refinement.Target.storageKey 0

def L0 : E :=
  { pc := 253
    stack := ⟨[197739, 12288, 0, 28, 4, 0, 32, 12288, 2724287519], by decide⟩
    memory := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      70, 65, 37, 125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 128]⟩
    code := msg0.code
    validJumpDestinations := validJumpDestinations msg0.code
    gas := 197739
    running := true
    message := msg0
    output := .empty
    returnData := .empty
    state :=
      { parent := st0H.parent, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        createdAccounts := ∅, storageClears := ∅, transientStorage := ∅, accountReads := ∅,
        storageReads := Std.ExtTreeMap.ofList [(selfA, Std.ExtTreeSet.ofList [key0])] }
    substate :=
      { accountsToDelete := ∅, logs := #[], touchedAccounts := ∅, refundCounter := 0,
        accessedAddresses := ∅,
        accessedStorageKeys := Std.ExtTreeMap.ofList [(selfA, Std.ExtTreeSet.ofList [key0])] }
    error := none }

set_option maxRecDepth 100000 in
kernel_rfl L0_eq : stepsN 43 (frame0 st0H) = some L0


def L1 : E :=
  { pc := 254
    stack := ⟨[1, 12288, 2724287519], by decide⟩
    memory := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 128]⟩
    code := msg0.code
    validJumpDestinations := validJumpDestinations msg0.code
    gas := 189419
    running := true
    message := msg0
    output := .empty
    returnData := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 7]⟩
    state :=
      { parent := st0H.parent, accountWrites := ∅,
        storageWrites := Std.ExtTreeMap.ofList [(selfA, Std.ExtTreeMap.ofList [(key0, (0x4000 : U256))])],
        codeWrites := ∅, createdAccounts := ∅, storageClears := ∅, transientStorage := ∅,
        accountReads := Std.ExtTreeSet.ofList [addrA addrB, selfA],
        storageReads := Std.ExtTreeMap.ofList [(selfA, Std.ExtTreeSet.ofList [key0])] }
    substate :=
      { accountsToDelete := ∅, logs := #[], touchedAccounts := ∅, refundCounter := 0,
        accessedAddresses := Std.ExtTreeSet.ofList [addrA addrB, selfA],
        accessedStorageKeys := Std.ExtTreeMap.ofList [(selfA, Std.ExtTreeSet.ofList [key0])] }
    error := none }

set_option maxRecDepth 100000 in
kernel_rfl L1_eq : stepChild L0 = some L1

/-- A check on what rfF returns. -/
def rfCheck (x : Option (Except EvmError E × List Frame)) (P : E → Bool) : Bool :=
  match x with
  | some (.ok e, _) => P e
  | _ => false

set_option maxRecDepth 100000 in
theorem rest_check : rfCheck (rfF (childF 3 400) 100 L1 [])
    (fun F => obsCheck (obsOf call (rollbackOnError st0H F)) 7 addrC 5 7) = true := by
  decide +kernel



theorem of_rfCheck {x : Option (Except EvmError E × List Frame)} {P : E → Bool}
    (h : rfCheck x P = true) : ∃ e ks, x = some (.ok e, ks) ∧ P e = true := by
  unfold rfCheck at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · cases h

/-- The nested messages childF runs are EthLib's (pmF_sound). -/
theorem childF_sound {bound : Nat} (d k : Nat) :
    ∀ caller msg (hlt : msg.gas < bound) r f, childF d k caller msg = some (r, f) →
      (runner bound caller msg hlt).map Subtype.val = r ∧ Sound f := by
  intro caller msg _ r f hc
  simp only [childF] at hc
  split at hc
  · rename_i a hsome
    simp only [runner, hsome]
    exact pmF_sound _ _ _ _ _ _ _ hc
  · cases hc

/-- **runFrame through a CALL**: when stepChild runs the frame's next step (a message, which childF
runs, and the step's resume), the frame's run is the run from the frame it reaches. -/
theorem stepChild_runFrame {bound : Nat} {e a : E} (h : stepChild e = some a)
    (within : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ w', runFrame (step .fusaka) (step_decreases .fusaka) bound (runner bound) e within =
      runFrame (step .fusaka) (step_decreases .fusaka) bound (runner bound) a w' := by
  unfold stepChild at h
  by_cases hr : e.running = true
  · simp only [hr, ite_true] at h
    split at h
    · rename_i caller m resume hs
      split at h
      · rename_i c kf hc
        split at h
        · rename_i a' hres
          simp only [Option.some.injEq] at h
          subst h
          have hlt : m.gas < bound := Nat.lt_of_lt_of_le (step_decreases .fusaka hr hs).1 within
          have hq := (childF_sound (bound := bound) 3 400 caller m hlt _ _ hc).1
          rw [runFrame, dite_eq_left_of_eq_true (eq_true hr)]
          split
          · rename_i _ hs2; rw [hs] at hs2; cases hs2
          · rename_i _ hs2; rw [hs] at hs2; cases hs2
          · rename_i caller' m' resume' hs2
            rw [hs] at hs2
            cases hs2
            cases hrun : runner bound caller m hlt with
            | error e' => rw [hrun] at hq; cases hq
            | ok p =>
              obtain ⟨pc, pu⟩ := p
              rw [hrun] at hq
              simp only [Except.map, Except.ok.injEq] at hq
              subst hq
              simp only [hrun]
              split
              · rename_i e2 hres2; rw [hres] at hres2; cases hres2
              · rename_i a2 hres2
                rw [hres] at hres2
                cases hres2
                exact ⟨Nat.le_trans (gasHeld_le_of_measure_lt
                  ((step_decreases .fusaka hr hs).2 _ _ pu hres)) within, rfl⟩
        · cases h
      · cases h
    · cases h
  · simp only [hr, Bool.false_eq_true, ite_false] at h; cases h

/-- runWithIn observes the frame that processMessage returns. -/
theorem runWithIn_of_pm {env : Shapes.TargetEnv} {gas : Nat} {code : ByteArray} {call : Call}
    {evm : E}
    (hq : (processMessage (Meter := Nat) .fusaka (Final.Target.messageWith gas code call)
      (Shapes.Target.preStateIn env code call) Substate.empty).map Subtype.val = .ok evm) :
    Shapes.Target.runWithIn env gas code call = some (obsOf call evm) := by
  unfold Shapes.Target.runWithIn
  cases hp : processMessage (Meter := Nat) .fusaka (Final.Target.messageWith gas code call)
      (Shapes.Target.preStateIn env code call) Substate.empty with
  | error e => rw [hp] at hq; cases hq
  | ok p =>
    rw [hp] at hq
    simp only [Except.map, Except.ok.injEq] at hq
    subst hq
    obtain ⟨pv, pp⟩ := p
    rfl

/-- processMessage's result for the call in env: the vault's frame after the remainder from L1. -/
theorem pm_env : ∃ F : E, (processMessage (Meter := Nat) .fusaka msg0 (Target.preStateIn env code call)
      Substate.empty).map Subtype.val = .ok (rollbackOnError st0H F) ∧
    obsCheck (obsOf call (rollbackOnError st0H F)) 7 addrC 5 7 = true := by
  obtain ⟨F, ks, hx, hp⟩ := of_rfCheck rest_check
  refine ⟨F, ?_, hp⟩
  have hst : Target.preStateIn env code call = st0H := preStateIn_env
  rw [hst, processMessage_frame msg0_noTransfer msg0_noPrecompile]
  obtain ⟨w1, hw1⟩ := runFrame_stepsN (runner msg0.gas) 43 _ _ L0_eq
    (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
  obtain ⟨w2, hw2⟩ := stepChild_runFrame L1_eq w1
  have hrf := rfF_sound (runner msg0.gas) (childF 3 400) (childF_sound 3 400) 100 L1 [] _ _ hx
    (fun _ hf => absurd hf List.not_mem_nil) w2
  exact congrArg (Except.map (rollbackOnError st0H)) (hw1.trans (hw2.trans hrf.1))

/-- **The call succeeds in env** (the reentrant callback): harvestAndWithdraw() returns the profit 7,
logs nothing, and leaves strategy = C (0x4000, the strategy B's nested call to setStrategy installed),
totalLoss = 5, lastProfit = 7. -/
theorem run_env : ∃ obs, Target.runWithIn env gas code call = some obs ∧ obs.success = true ∧
    obs.output = word 7 ∧ obs.logs = [] ∧ obs.storage 0 = addrC ∧ obs.storage 1 = 5 ∧
    obs.storage 2 = 7 := by
  obtain ⟨F, hq, hp⟩ := pm_env
  refine ⟨_, runWithIn_of_pm hq, ?_⟩
  simp only [obsCheck, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hp
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The storage delta of the callee's nested frame**: the same call, with the same vault code and
storage, succeeds in env (B calls back into the vault's setStrategy(0x4000)) and in env0 (B does
not); the two observations agree on the output, the logs, totalLoss and lastProfit, and differ exactly in
slot 0, 0x4000 against 0x3000. -/
theorem delta_env_env0 : ∃ obs obs0, Target.runWithIn env gas code call = some obs ∧
    Target.runWithIn env0 gas code call = some obs0 ∧ obs.success = true ∧ obs0.success = true ∧
    obs.output = obs0.output ∧ obs.logs = obs0.logs ∧ obs.storage 1 = obs0.storage 1 ∧
    obs.storage 2 = obs0.storage 2 ∧ obs.storage 0 = addrC ∧ obs0.storage 0 = addrB ∧
    obs.storage 0 ≠ obs0.storage 0 := by
  obtain ⟨obs, h, s, o, l, s0, s1, s2⟩ := run_env
  obtain ⟨obs0, h', s', o', l', s0', s1', s2'⟩ := run_env0
  refine ⟨obs, obs0, h, h', s, s', o.trans o'.symm, l.trans l'.symm, s1.trans s1'.symm,
    s2.trans s2'.symm, s0, s0', ?_⟩
  rw [s0, s0']; decide

/-- info: 'C3Witness.run_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_env

/-- info: 'C3Witness.delta_env_env0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms delta_env_env0

end C3Witness
