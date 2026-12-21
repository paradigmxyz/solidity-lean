import Verify.ShapeOpen

/-!
# A fuel-indexed mirror of EthLib's message runner, proved to agree with it

EthLib's `processMessage` and `runFrame` recurse by well-founded recursion; their termination
proofs are wrapped in `Lean.opaqueId`, so the kernel does not reduce them (`decide +kernel` on a
`Shapes.Target.runWithIn` gets stuck at `WellFounded.rec`). `pmF` and `rfF` run the same frames by
structural recursion on fuel, calling EthLib's own `step`, `startFrame`, `rollbackOnError` and the
resume closures the steps return, and record each frame they run (`Frame`: its message, start state
and substate, result, and the frames it ran in order). The kernel evaluates them.

`pmF_sound`: whenever `pmF` returns, its result is `processMessage`'s, and every frame it recorded is
`processMessage`'s result on that frame's message, state and substate (`Sound`). A message to a
precompile or a creation makes `pmF` return `none` (not mirrored).
-/

namespace C3Witness

open SolarTV SolidCore.Refinement
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State

/-- A frame of the fusaka EVM with the `Nat` gas meter. -/
abbrev E := Evm .fusaka Nat

/-- One frame a run ran: its message, the state and substate it started from, its result, and the
frames it ran, in order. -/
inductive Frame where
  | mk (msg : Message .fusaka) (st : TransactionState) (ss : Substate) (res : Except EvmError E)
      (kids : List Frame)

/-- `runFrame` by fuel: steps the frame with EthLib's `step`, runs each message a step asks for with
`C`, and resumes with the step's own closure. `ks` collects the frames `C` ran. -/
def rfF (C : E → Message .fusaka → Option (Except EvmError E × Frame)) :
    Nat → E → List Frame → Option (Except EvmError E × List Frame)
  | 0, _, _ => none
  | fuel + 1, evm, ks =>
    if evm.running then
      match step .fusaka evm with
      | .error e => some (if e.aborts then .error e else .ok (exceptionalHalt evm e), ks)
      | .ok (.next after) => rfF C fuel after ks
      | .ok (.child caller message resume) =>
        match C caller message with
        | none => none
        | some (.error e, k) => some (.error e, ks ++ [k])
        | some (.ok child, k) =>
          match resume child with
          | .error e => some (if e.aborts then .error e else .ok (exceptionalHalt evm e), ks ++ [k])
          | .ok after => rfF C fuel after (ks ++ [k])
    else some (.ok evm, ks)

/-- `processMessage` by fuel: `d` bounds the depth of nested messages, `k` the steps of each frame. -/
def pmF : Nat → Nat → Message .fusaka → TransactionState → Substate → Option (Except EvmError E × Frame)
  | 0, _, _, _, _ => none
  | d + 1, k, message, state0, substate0 =>
    let state := startState .fusaka message state0
    let transfers := message.shouldTransferValue = true ∧ message.value ≠ 0
    let moved : Except EvmError TransactionState :=
      if transfers then
        (state.moveEther .fusaka message.caller message.currentTarget message.value).mapError .state
      else pure state
    match moved with
    | .error e => some (.error e, .mk message state0 substate0 (.error e) [])
    | .ok state =>
      let substate :=
        if transfers then
          { substate0 with
            logs := pushTransferLog .fusaka substate0.logs message.caller message.currentTarget
              message.value }
        else substate0
      let evm : E := startFrame message state substate (GasMeter.start message.gas message.reservoir)
      match precompileAddress .fusaka message with
      | some _ => none
      | none =>
        match rfF (fun caller child =>
            match child.target with
            | some _ => pmF d k child caller.state caller.substate.child
            | none => none) k evm [] with
        | none => none
        | some (.error e, ks) => some (.error e, .mk message state0 substate0 (.error e) ks)
        | some (.ok after, ks) =>
          some (.ok (rollbackOnError state0 after),
            .mk message state0 substate0 (.ok (rollbackOnError state0 after)) ks)

/-- The runner of nested messages `pmF` uses: calls only (creations are not mirrored). -/
def childF (d k : Nat) (caller : E) (child : Message .fusaka) : Option (Except EvmError E × Frame) :=
  match child.target with
  | some _ => pmF d k child caller.state caller.substate.child
  | none => none

/-- Every frame in the tree is EthLib's: `processMessage` on its message, state and substate gives its
result, and so for the frames it ran. -/
inductive Sound : Frame → Prop
  | mk {msg : Message .fusaka} {st : TransactionState} {ss : Substate} {res : Except EvmError E}
      {kids : List Frame} :
      (processMessage (Meter := Nat) .fusaka msg st ss).map Subtype.val = res →
      (∀ f ∈ kids, Sound f) → Sound (.mk msg st ss res kids)

/-- **`rfF` agrees with `runFrame`**: when every message `C` runs agrees with the runner `runChild`
and records sound frames, `rfF` returning gives `runFrame`'s result, with sound frames. -/
theorem rfF_sound {bound : Nat} (runChild : MessageRunner .fusaka Nat bound)
    (C : E → Message .fusaka → Option (Except EvmError E × Frame))
    (hC : ∀ caller msg (h : msg.gas < bound) r f, C caller msg = some (r, f) →
      (runChild caller msg h).map Subtype.val = r ∧ Sound f) :
    ∀ (k : Nat) (evm : E) (ks : List Frame) (r : Except EvmError E) (ks' : List Frame),
      rfF C k evm ks = some (r, ks') → (∀ f ∈ ks, Sound f) →
      ∀ (within : GasMeter.gasHeld evm.gas ≤ bound),
        runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = r ∧
          ∀ f ∈ ks', Sound f := by
  intro k
  induction k with
  | zero => intro evm ks r ks' h; simp [rfF] at h
  | succ k ih =>
    intro evm ks r ks' h hks within
    rw [runFrame]
    by_cases hr : evm.running = true
    · simp only [rfF, hr, ite_true] at h
      rw [dite_eq_left_of_eq_true (eq_true hr)]
      split
      · rename_i e hs
        rw [hs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, hks⟩
      · rename_i after hs
        rw [hs] at h
        exact ih after ks r ks' h hks _
      · rename_i caller message resume hs
        have hlt : message.gas < bound := Nat.lt_of_lt_of_le (step_decreases .fusaka hr hs).1 within
        rw [hs] at h
        simp only at h
        split at h
        · cases h
        · rename_i e kf hCe
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hrc, hkf⟩ := hC caller message hlt _ _ hCe
          cases hrun : runChild caller message hlt with
          | error e' =>
            rw [hrun] at hrc; cases hrc
            refine ⟨by simp only [hrun], fun f hf => ?_⟩
            rcases List.mem_append.mp hf with hf | hf
            · exact hks f hf
            · simp at hf; subst hf; exact hkf
          | ok p =>
            rw [hrun] at hrc; cases hrc
        · rename_i child kf hCe
          obtain ⟨hrc, hkf⟩ := hC caller message hlt _ _ hCe
          have hks2 : ∀ f ∈ ks ++ [kf], Sound f := fun f hf => by
            rcases List.mem_append.mp hf with hf | hf
            · exact hks f hf
            · simp at hf; subst hf; exact hkf
          cases hrun : runChild caller message hlt with
          | error e' => rw [hrun] at hrc; cases hrc
          | ok p =>
            obtain ⟨pc, pu⟩ := p
            rw [hrun] at hrc
            simp only [Except.map, Except.ok.injEq] at hrc
            subst hrc
            simp only [hrun]
            split at h
            · rename_i e hres
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              split
              · rename_i e2 hres2
                rw [hres] at hres2; cases hres2
                exact ⟨rfl, hks2⟩
              · rename_i a2 hres2
                rw [hres] at hres2; cases hres2
            · rename_i after hres
              split
              · rename_i e2 hres2
                rw [hres] at hres2; cases hres2
              · rename_i a2 hres2
                rw [hres] at hres2; cases hres2
                exact ih after (ks ++ [kf]) r ks' h hks2 _
    · simp only [rfF, hr, Bool.false_eq_true, ite_false] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [dite_eq_right_of_eq_false (eq_false hr)]
      exact ⟨rfl, hks⟩

/-- The runner of nested messages `processMessage` passes to `runFrame`. -/
def runner (bound : Nat) : MessageRunner .fusaka Nat bound := fun caller child _ =>
  match child.target with
  | some _ => processMessage .fusaka child caller.state caller.substate.child
  | none => processCreateMessage .fusaka child caller.state caller.substate.child

/-- **`pmF` agrees with EthLib's `processMessage`**: whenever it returns, its result is
`processMessage`'s, and every frame it recorded is `processMessage`'s on that frame's inputs. -/
theorem pmF_sound : ∀ (d k : Nat) (m : Message .fusaka) (st : TransactionState) (ss : Substate)
    (r : Except EvmError E) (f : Frame), pmF d k m st ss = some (r, f) →
    (processMessage (Meter := Nat) .fusaka m st ss).map Subtype.val = r ∧ Sound f := by
  intro d
  induction d with
  | zero => intro k m st ss r f h; simp [pmF] at h
  | succ d ih =>
    intro k m st ss r f h
    have hC : ∀ caller msg (hlt : msg.gas < m.gas) r f, childF d k caller msg = some (r, f) →
        (runner m.gas caller msg hlt).map Subtype.val = r ∧ Sound f := by
      intro caller msg _ r f hc
      simp only [childF] at hc
      split at hc
      · rename_i a hsome
        simp only [runner, hsome]
        exact ih k msg _ _ r f hc
      · cases hc
    have held : GasMeter.gasHeld (GasMeter.start (Meter := Nat) m.gas m.reservoir) ≤ m.gas :=
      Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)
    simp only [pmF] at h
    by_cases ht : (m.shouldTransferValue = true ∧ m.value ≠ 0)
    · split at h
      · rename_i e hmv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [if_pos ht] at hmv
        have hq : (processMessage (Meter := Nat) .fusaka m st ss).map Subtype.val = .error e := by
          rw [processMessage]; simp only [if_pos ht, hmv]; rfl
        exact ⟨hq, .mk hq (fun _ hf => absurd hf (List.not_mem_nil))⟩
      · rename_i state hmv
        rw [if_pos ht] at hmv
        split at h
        · cases h
        · rename_i hpre
          split at h
          · cases h
          · rename_i e ks hrfeq
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hrf := rfF_sound (runner m.gas) (childF d k) hC k _ [] _ _ hrfeq
              (fun _ hf => absurd hf (List.not_mem_nil)) held
            have hq : (processMessage (Meter := Nat) .fusaka m st ss).map Subtype.val = .error e := by
              rw [processMessage]
              simp only [if_pos ht, hmv, hpre, bind, Except.bind, pure, Except.pure]
              split
              · rename_i e' hh; have := hh.symm.trans hrf.1; cases this; rfl
              · rename_i a hh; have := hh.symm.trans hrf.1; cases this
            exact ⟨hq, .mk hq hrf.2⟩
          · rename_i after ks hrfeq
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hrf := rfF_sound (runner m.gas) (childF d k) hC k _ [] _ _ hrfeq
              (fun _ hf => absurd hf (List.not_mem_nil)) held
            have hq : (processMessage (Meter := Nat) .fusaka m st ss).map Subtype.val =
                .ok (rollbackOnError st after) := by
              rw [processMessage]
              simp only [if_pos ht, hmv, hpre, bind, Except.bind, pure, Except.pure]
              split
              · rename_i e' hh; have := hh.symm.trans hrf.1; cases this
              · rename_i a hh; have := hh.symm.trans hrf.1; cases this; rfl
            exact ⟨hq, .mk hq hrf.2⟩
    · split at h
      · rename_i e hmv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [if_neg ht] at hmv
        simp [pure, Except.pure] at hmv
      · rename_i state hmv
        rw [if_neg ht] at hmv
        simp only [pure, Except.pure, Except.ok.injEq] at hmv
        subst hmv
        split at h
        · cases h
        · rename_i hpre
          split at h
          · cases h
          · rename_i e ks hrfeq
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hrf := rfF_sound (runner m.gas) (childF d k) hC k _ [] _ _ hrfeq
              (fun _ hf => absurd hf (List.not_mem_nil)) held
            have hq : (processMessage (Meter := Nat) .fusaka m st ss).map Subtype.val = .error e := by
              rw [processMessage]
              simp only [if_neg ht, hpre, bind, Except.bind, pure, Except.pure]
              split
              · rename_i e' hh; have := hh.symm.trans hrf.1; cases this; rfl
              · rename_i a hh; have := hh.symm.trans hrf.1; cases this
            exact ⟨hq, .mk hq hrf.2⟩
          · rename_i after ks hrfeq
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hrf := rfF_sound (runner m.gas) (childF d k) hC k _ [] _ _ hrfeq
              (fun _ hf => absurd hf (List.not_mem_nil)) held
            have hq : (processMessage (Meter := Nat) .fusaka m st ss).map Subtype.val =
                .ok (rollbackOnError st after) := by
              rw [processMessage]
              simp only [if_neg ht, hpre, bind, Except.bind, pure, Except.pure]
              split
              · rename_i e' hh; have := hh.symm.trans hrf.1; cases this
              · rename_i a hh; have := hh.symm.trans hrf.1; cases this; rfl
            exact ⟨hq, .mk hq hrf.2⟩

/-- `Shapes.Target.runWithIn`'s observable of the frame `evm` that ends the message. -/
def obsOf (call : Call) (evm : E) : Observable :=
  let success := evm.error.isNone
  { success
    output := evm.output.toList.map (·.toNat)
    logs :=
      if success then
        (evm.substate.logs.toList.filter fun log =>
            log.address == SolidCore.Refinement.Target.address selfAddress).map fun log =>
          (log.topics.map fun topic => bytesToNat topic.toList,
            log.data.toList.map (·.toNat))
      else []
    storage := fun slot =>
      if success then
        (evm.state.getStorage (SolidCore.Refinement.Target.address selfAddress)
          (SolidCore.Refinement.Target.storageKey slot)).toNat
      else slotValue call.storage slot }

/-- **A run of `pmF` is a run of `Shapes.Target.runWithIn`**: when `pmF` returns a frame for the message
from the environment's state, `runWithIn` observes that frame. -/
theorem runWithIn_of_pmF {env : Shapes.TargetEnv} {gas : Nat} {code : ByteArray} {call : Call}
    {d k : Nat} {evm : E} {f : Frame}
    (h : pmF d k (Final.Target.messageWith gas code call) (Shapes.Target.preStateIn env code call)
      Substate.empty = some (.ok evm, f)) :
    Shapes.Target.runWithIn env gas code call = some (obsOf call evm) := by
  obtain ⟨hq, -⟩ := pmF_sound d k _ _ _ _ _ h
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

/-- `runFrame` by `n` plain steps: the frame after `n` steps of EthLib's `step` that each go on
(no message, no halt), or none. -/
def stepsN : Nat → E → Option E
  | 0, e => some e
  | n + 1, e =>
    if e.running then
      match step .fusaka e with
      | .ok (.next a) => stepsN n a
      | _ => none
    else none

/-- **`runFrame` runs through plain steps**: after `n` steps that go on, the frame's run is the run
from the frame they reach. -/
theorem runFrame_stepsN {bound : Nat} (runChild : MessageRunner .fusaka Nat bound) :
    ∀ (n : Nat) (e e' : E), stepsN n e = some e' → ∀ (within : GasMeter.gasHeld e.gas ≤ bound),
      ∃ within' : GasMeter.gasHeld e'.gas ≤ bound,
        runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e within =
          runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e' within' := by
  intro n
  induction n with
  | zero => intro e e' h within; simp only [stepsN, Option.some.injEq] at h; subst h; exact ⟨within, rfl⟩
  | succ n ih =>
    intro e e' h within
    simp only [stepsN] at h
    by_cases hr : e.running = true
    · simp only [hr, ite_true] at h
      split at h
      · rename_i a hs
        have lower : measure a < measure e := step_decreases .fusaka hr hs
        have wa : GasMeter.gasHeld a.gas ≤ bound :=
          Nat.le_trans (gasHeld_le_of_measure_lt lower) within
        obtain ⟨w', hw'⟩ := ih a e' h wa
        refine ⟨w', ?_⟩
        rw [runFrame, dite_eq_left_of_eq_true (eq_true hr)]
        split
        · rename_i _ hs2; rw [hs] at hs2; cases hs2
        · rename_i a2 hs2; rw [hs] at hs2; cases hs2; exact hw'
        · rename_i _ _ _ hs2; rw [hs] at hs2; cases hs2
      · cases h
    · simp only [hr, Bool.false_eq_true, ite_false] at h; cases h

theorem runFrame_irrel {bound : Nat} (runChild : MessageRunner .fusaka Nat bound) {e e' : E}
    (h : e = e') (w : GasMeter.gasHeld e.gas ≤ bound) (w' : GasMeter.gasHeld e'.gas ≤ bound) :
    runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e w =
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e' w' := by
  subst h; rfl

/-- **The frame `processMessage` runs**: for a message that moves no value and calls no precompile,
`processMessage` runs the frame `startFrame m (startState m st) ss` with `runFrame` and the runner
`runner`, and rolls the state back on an error. -/
theorem processMessage_frame {m : Message .fusaka} {st : TransactionState} {ss : Substate}
    (ht : ¬(m.shouldTransferValue = true ∧ m.value ≠ 0)) (hpre : precompileAddress .fusaka m = none) :
    (processMessage (Meter := Nat) .fusaka m st ss).map Subtype.val =
      (runFrame (step .fusaka) (step_decreases .fusaka) m.gas (runner m.gas)
        (startFrame m (startState .fusaka m st) ss (GasMeter.start m.gas m.reservoir))
        (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))).map (rollbackOnError st) := by
  have hsub : startFrame m (startState .fusaka m st)
      (if m.shouldTransferValue = true ∧ m.value ≠ 0 then
        { ss with logs := pushTransferLog .fusaka ss.logs m.caller m.currentTarget m.value } else ss)
      (GasMeter.start (Meter := Nat) m.gas m.reservoir) =
      startFrame m (startState .fusaka m st) ss (GasMeter.start m.gas m.reservoir) := by
    rw [if_neg ht]
  rw [processMessage]
  simp only [if_neg ht, hpre, bind, Except.bind, pure, Except.pure]
  split
  · rename_i e hh
    rw [((runFrame_irrel (runner m.gas) hsub _ _).symm.trans hh)]
    rfl
  · rename_i a hh
    rw [((runFrame_irrel (runner m.gas) hsub _ _).symm.trans hh)]
    rfl

/-- The frame `pmF` records for a message is that message's, with its start state, substate and the
result `pmF` returns. -/
theorem pmF_frame {d k : Nat} {m : Message .fusaka} {st : TransactionState} {ss : Substate}
    {r : Except EvmError E} {f : Frame} (h : pmF d k m st ss = some (r, f)) :
    ∃ kids, f = .mk m st ss r kids := by
  cases d with
  | zero => simp [pmF] at h
  | succ d =>
    simp only [pmF] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl⟩
    · split at h
      · cases h
      · split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl⟩

end C3Witness
