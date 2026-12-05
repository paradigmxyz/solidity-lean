import EthLib.Execution.Evm.Interpreter
import EthLib.Execution.Evm.Call.MessageCall

/-! # Budgeted paths over EthLib frames

Paths of native EthLib frame steps whose admission (the gas a step needs to proceed) and debit
(the gas it charges) are separate numbers, and whose steps may change the state and the
substate. SSTORE is the step that needs more than it charges: from Istanbul it fails out of gas
with 2300 gas (CALL_STIPEND) or less left, whatever its price.

A BudgetStep proceeds from d.minimum on and debits d.cost; below d.minimum it ends the frame out
of gas (ShortExit): the step fails with .outOfGas and the frame halts as it was, or the step
returns a frame it halted out of gas itself. BudgetPath.run: below required ds the exit is the
ShortExit of the first step that lacks gas (Halts), so it is out of gas; at or above required ds
the exit is exactly the final frame with charged ds deducted, which may itself be out of gas when
the path ends in a frame that halted that way, so "out of gas iff below required" is false
(not_outOfGas_iff_below_required). -/

namespace Verify.Gas.Path
open EthLib.Base EthLib.Execution.State EthLib.Execution.Evm
set_option autoImplicit false

/-- A step's admission (minimum: the gas it needs to proceed) and debit (cost). -/
structure Debit where
  minimum : Nat
  cost : Nat
  deriving DecidableEq, Repr

/-- The gas a path needs from its start: each step its own minimum, and its cost plus what the
rest needs. -/
def required : List Debit → Nat
  | [] => 0
  | d :: rest => max d.minimum (d.cost + required rest)

/-- The gas a path charges: the sum of its costs. -/
def charged (ds : List Debit) : Nat := (ds.map Debit.cost).sum

theorem required_nil : required [] = 0 := rfl

theorem required_exact (c : Nat) (rest : List Debit) :
    required (⟨c, c⟩ :: rest) = c + required rest := by
  show max c (c + required rest) = _
  omega

/-- How a frame stopped. -/
inductive Stop where
  | success | reverted | outOfGas | exception
  deriving DecidableEq, Repr

/-- What a frame shows when it ends: how it stopped, its output and the gas left. -/
structure Observation where
  stop : Stop
  output : List UInt8
  gas : Nat
  deriving DecidableEq

abbrev EthFrame := EthLib.Execution.Evm.Evm .fusaka Nat

def stopOf : Option EvmError → Stop
  | none => .success
  | some .revert => .reverted
  | some .outOfGas => .outOfGas
  | _ => .exception

def observe (frame : EthFrame) : Observation :=
  ⟨stopOf frame.error, frame.output.data.toList, frame.gas⟩

/-- EthLib's interpreter loop on one frame. -/
def run (limit : Nat) (children : MessageRunner .fusaka Nat limit) (frame : EthFrame)
    (fits : frame.gas ≤ limit) :
    Except EvmError EthFrame :=
  runFrame (step .fusaka) (step_decreases .fusaka) limit children frame fits

theorem required_cons (d : Debit) (rest : List Debit) :
    required (d :: rest) = max d.minimum (d.cost + required rest) := rfl

theorem charged_nil : charged [] = 0 := rfl

theorem charged_cons (d : Debit) (rest : List Debit) :
    charged (d :: rest) = d.cost + charged rest := by
  simp only [charged, List.map_cons, List.sum_cons]

/-! ## Steps that may change the state, and the two ways they run out of gas -/

/-- A frame EthLib halted out of gas: exceptionalHalt's fields (Step.lean:87-92) for the Nat
meter, whose exhaust is 0 (Machine/Frame.lean:136). Its state and substate are unconstrained. -/
structure HaltedOutOfGas (frame : EthFrame) : Prop where
  stopped : frame.running = false
  error : frame.error = some .outOfGas
  output : frame.output = .empty
  gas : frame.gas = 0

theorem HaltedOutOfGas.exceptionalHalt (frame : EthFrame) :
    HaltedOutOfGas (exceptionalHalt frame .outOfGas) := ⟨rfl, rfl, rfl, rfl⟩

/-- How one step from before at gas ends the frame for lack of gas: either the step fails
with .outOfGas and runFrame halts the frame as it was before the step (so with before's state
and substate), or the step returns exit, a frame it halted out of gas itself, with whatever
state and substate the step left in it. -/
def ShortExit (before : EthFrame) (gas : Nat) (exit : EthFrame) : Prop :=
  (step .fusaka {before with gas} = .error .outOfGas ∧
      exit = exceptionalHalt {before with gas} .outOfGas) ∨
    (step .fusaka {before with gas} = .ok (.next exit) ∧ HaltedOutOfGas exit)

/-- One native EthLib step that proceeds from d.minimum gas on, debits d.cost and lands in
after, whose state and substate may differ from before's; below d.minimum it ends the frame
out of gas (ShortExit). -/
def BudgetStep (before after : EthFrame) (d : Debit) : Prop :=
  ∀ gas, (gas < d.minimum → ∃ exit, ShortExit before gas exit) ∧
    (d.minimum ≤ gas →
      step .fusaka {before with gas} = .ok (.next {after with gas := gas - d.cost}))

/-- A path of budgeted native steps ending in a stopped frame. The steps may change the
state and the substate. -/
inductive BudgetPath : EthFrame → List Debit → EthFrame → Prop where
  | done {frame : EthFrame} (stopped : frame.running = false) : BudgetPath frame [] frame
  | next {before after final : EthFrame} {d : Debit} {rest : List Debit}
      (running : before.running = true)
      (bounded : d.cost ≤ d.minimum)
      (check : BudgetStep before after d)
      (tail : BudgetPath after rest final) : BudgetPath before (d :: rest) final

/-- Halts before ds gas exit: run from before with gas along steps debiting ds, the first
step that lacks its minimum ends the frame as exit (its ShortExit), after the steps before it
ran and debited their cost. -/
inductive Halts : EthFrame → List Debit → Nat → EthFrame → Prop where
  | here {before exit : EthFrame} {d : Debit} {rest : List Debit} {gas : Nat}
      (short : gas < d.minimum) (halt : ShortExit before gas exit) :
      Halts before (d :: rest) gas exit
  | later {before after exit : EthFrame} {d : Debit} {rest : List Debit} {gas : Nat}
      (paid : d.minimum ≤ gas)
      (stepped : step .fusaka {before with gas} = .ok (.next {after with gas := gas - d.cost}))
      (tail : Halts after rest (gas - d.cost) exit) :
      Halts before (d :: rest) gas exit

theorem ShortExit.observe {before exit : EthFrame} {gas : Nat} (h : ShortExit before gas exit) :
    observe exit = ⟨.outOfGas, [], 0⟩ := by
  rcases h with ⟨_, rfl⟩ | ⟨_, halted⟩
  · rfl
  · show (⟨stopOf exit.error, exit.output.data.toList, exit.gas⟩ : Observation) = _
    rw [halted.error, halted.output, halted.gas]
    rfl

theorem Halts.observe {before exit : EthFrame} {ds : List Debit} {gas : Nat}
    (h : Halts before ds gas exit) : observe exit = ⟨.outOfGas, [], 0⟩ := by
  induction h with
  | here _ halt => exact halt.observe
  | later _ _ _ ih => exact ih

theorem ShortExit.run {before exit : EthFrame} {gas limit : Nat}
    {children : MessageRunner .fusaka Nat limit} {fits : gas ≤ limit}
    (running : before.running = true) (h : ShortExit before gas exit) :
    Verify.Gas.Path.run limit children {before with gas} fits = .ok exit := by
  rcases h with ⟨failed, rfl⟩ | ⟨stepped, halted⟩
  · unfold Verify.Gas.Path.run
    rw [runFrame.eq_def]
    rw [dite_eq_left running]
    split <;> rename_i matched <;> rw [failed] at matched <;> cases matched
    rfl
  · unfold Verify.Gas.Path.run
    rw [runFrame.eq_def]
    rw [dite_eq_left running]
    split <;> rename_i matched <;> rw [stepped] at matched <;> cases matched
    rw [runFrame.eq_def]
    simp [halted.stopped]

/-- **Budgeted path theorem, state-changing steps.** From before with any gas the frame runs
to an exit. Below required ds (the admission of the whole path, solar-tv's fold of the minima)
the exit is the ShortExit of the first step that lacks its minimum (Halts), so it is out of gas
(Halts.observe) and carries the state and substate that step's failure left. At or above
required ds the exit is the final frame with charged ds (the sum of the debits) deducted. -/
theorem BudgetPath.run {before final : EthFrame} {ds : List Debit}
    (path : BudgetPath before ds final) (limit : Nat)
    (children : MessageRunner .fusaka Nat limit) (gas : Nat) (fits : gas ≤ limit) :
    ∃ exit, Verify.Gas.Path.run limit children {before with gas} fits = .ok exit ∧
      (gas < required ds → Halts before ds gas exit) ∧
      (required ds ≤ gas → exit = {final with gas := gas - charged ds}) := by
  induction path generalizing gas with
  | @done frame stopped =>
    refine ⟨{frame with gas}, ?_, fun h => absurd h (by rw [required_nil]; omega), fun _ => ?_⟩
    · unfold Verify.Gas.Path.run
      rw [runFrame.eq_def]
      simp [stopped]
    · rw [charged_nil, Nat.sub_zero]
  | @next before after final d rest running bounded check tail ih =>
    by_cases paid : gas < d.minimum
    · obtain ⟨exit, halt⟩ := (check gas).1 paid
      refine ⟨exit, halt.run running, fun _ => .here paid halt, fun h => absurd h ?_⟩
      rw [required_cons]
      omega
    · have good := (check gas).2 (by omega)
      obtain ⟨exit, ran, short, long⟩ := ih (gas - d.cost) (Nat.le_trans (Nat.sub_le ..) fits)
      refine ⟨exit, ?_, fun h => .later (by omega) good (short ?_), fun h => ?_⟩
      · unfold Verify.Gas.Path.run at ran ⊢
        rw [runFrame.eq_def]
        rw [dite_eq_left running]
        split <;> rename_i matched <;> rw [good] at matched <;> cases matched
        exact ran
      · rw [required_cons] at h
        omega
      · rw [required_cons] at h
        rw [long (by omega), charged_cons, Nat.sub_sub]

/-- BudgetPath.run's observation: below required ds, out of gas; at or above it, exactly the
final frame's observation with charged ds deducted (itself out of gas when the final frame
halted that way). -/
theorem BudgetPath.observe_run {before final : EthFrame} {ds : List Debit}
    (path : BudgetPath before ds final) (limit : Nat)
    (children : MessageRunner .fusaka Nat limit) (gas : Nat) (fits : gas ≤ limit) :
    ∃ exit, Verify.Gas.Path.run limit children {before with gas} fits = .ok exit ∧
      observe exit =
        if gas < required ds then ⟨.outOfGas, [], 0⟩
        else observe {final with gas := gas - charged ds} := by
  obtain ⟨exit, ran, short, long⟩ := path.run limit children gas fits
  refine ⟨exit, ran, ?_⟩
  by_cases h : gas < required ds
  · rw [if_pos h]
    exact (short h).observe
  · rw [if_neg h, long (by omega)]

theorem Halts.head {before exit : EthFrame} {d : Debit} {rest : List Debit} {gas : Nat}
    (h : Halts before (d :: rest) gas exit) (short : gas < d.minimum) :
    ShortExit before gas exit := by
  cases h with
  | here _ halt => exact halt
  | later paid _ _ => exact absurd paid (by omega)

theorem ShortExit.eq_of_error {before exit : EthFrame} {gas : Nat}
    (h : ShortExit before gas exit)
    (failed : step .fusaka {before with gas} = .error .outOfGas) :
    exit = exceptionalHalt {before with gas} .outOfGas := by
  rcases h with ⟨_, e⟩ | ⟨stepped, _⟩
  · exact e
  · rw [failed] at stepped
    cases stepped

theorem ShortExit.eq_of_next {before exit halted : EthFrame} {gas : Nat}
    (h : ShortExit before gas exit)
    (stepped : step .fusaka {before with gas} = .ok (.next halted)) : exit = halted := by
  rcases h with ⟨failed, _⟩ | ⟨s, _⟩
  · rw [stepped] at failed
    cases failed
  · rw [stepped] at s
    injection s with s
    injection s with s
    exact s.symm

/-! ## The earlier "iff" is false -/

/-- The claim the earlier note made: on a budgeted path, the exit is out of gas if and only if
the gas is below required. -/
def OutOfGasIffBelowRequired : Prop :=
  ∀ (before final : EthFrame) (ds : List Debit), BudgetPath before ds final →
    ∀ (limit : Nat) (children : MessageRunner .fusaka Nat limit) (gas : Nat)
      (fits : gas ≤ limit) (exit : EthFrame),
      Verify.Gas.Path.run limit children {before with gas} fits = .ok exit →
      ((observe exit).stop = .outOfGas ↔ gas < required ds)

/-- A frame already halted out of gas is a budgeted path with no steps: required [] = 0, so
every gas is at or above required, yet runFrame returns it as it is, out of gas. -/
theorem halted_path_outOfGas (frame : EthFrame) (limit : Nat)
    (children : MessageRunner .fusaka Nat limit) (gas : Nat) (fits : gas ≤ limit) :
    let halted : EthFrame := {frame with running := false, error := some .outOfGas}
    BudgetPath halted [] halted ∧ required ([] : List Debit) ≤ gas ∧
      Verify.Gas.Path.run limit children {halted with gas} fits = .ok {halted with gas} ∧
      (observe {halted with gas}).stop = .outOfGas := by
  intro halted
  refine ⟨.done rfl, by rw [required_nil]; omega, ?_, rfl⟩
  unfold Verify.Gas.Path.run
  rw [runFrame.eq_def]
  simp [halted]

/-- **The iff is false**: from any frame, the frame halted out of gas, run with 0 gas and no
steps, is out of gas at 0 ≥ required [] = 0. -/
theorem not_outOfGas_iff_below_required (frame : EthFrame) : ¬ OutOfGasIffBelowRequired := by
  intro claim
  let children : MessageRunner .fusaka Nat 0 := fun _ _ below => absurd below (Nat.not_lt_zero _)
  obtain ⟨path, _, ran, stop⟩ := halted_path_outOfGas frame 0 children 0 (Nat.le_refl 0)
  have below := (claim _ _ [] path 0 children 0 (Nat.le_refl 0) _ ran).mp stop
  rw [required_nil] at below
  omega

/-! ## The earlier paths, which keep the state, are corollaries -/

/-- One native EthLib step that proceeds from d.minimum gas on and then debits d.cost, and
below d.minimum fails with .outOfGas (the earlier, exact form). -/
def BudgetTransition (before after : EthFrame) (d : Debit) : Prop :=
  ∀ gas, step .fusaka {before with gas} =
    if gas < d.minimum then .error .outOfGas
    else .ok (.next {after with gas := gas - d.cost})

theorem BudgetTransition.budgetStep {before after : EthFrame} {d : Debit}
    (check : BudgetTransition before after d) : BudgetStep before after d := by
  intro gas
  refine ⟨fun short => ⟨exceptionalHalt {before with gas} .outOfGas, .inl ⟨?_, rfl⟩⟩,
    fun paid => ?_⟩
  · rw [check gas, if_pos short]
  · rw [check gas, if_neg (by omega)]

/-- The earlier BudgetPath: exact out-of-gas errors, and steps that keep the state and
substate. -/
inductive KeptPath : EthFrame → List Debit → EthFrame → Prop where
  | done {frame : EthFrame} (stopped : frame.running = false) : KeptPath frame [] frame
  | next {before after final : EthFrame} {d : Debit} {rest : List Debit}
      (running : before.running = true)
      (bounded : d.cost ≤ d.minimum)
      (check : BudgetTransition before after d)
      (state : after.state = before.state) (substate : after.substate = before.substate)
      (tail : KeptPath after rest final) : KeptPath before (d :: rest) final

theorem KeptPath.budget {before final : EthFrame} {ds : List Debit}
    (path : KeptPath before ds final) : BudgetPath before ds final := by
  induction path with
  | done stopped => exact .done stopped
  | next running bounded check _ _ _ ih => exact .next running bounded check.budgetStep ih

theorem KeptPath.final_state {before final : EthFrame} {ds : List Debit}
    (path : KeptPath before ds final) :
    final.state = before.state ∧ final.substate = before.substate := by
  induction path with
  | done => exact ⟨rfl, rfl⟩
  | next _ _ _ state substate _ ih => exact ⟨ih.1.trans state, ih.2.trans substate⟩

theorem Halts.gas_congr {a b exit : EthFrame} {ds : List Debit} {gas : Nat}
    (same : ({a with gas} : EthFrame) = {b with gas}) (h : Halts a ds gas exit) :
    Halts b ds gas exit := by
  cases h with
  | here short halt =>
    refine .here short ?_
    unfold ShortExit at halt ⊢
    rw [← same]
    exact halt
  | later paid stepped tail =>
    refine .later paid ?_ tail
    rw [← same]
    exact stepped

/-- On a KeptPath every way of running out of gas keeps the state and substate. -/
theorem KeptPath.halts {before final : EthFrame} {ds : List Debit}
    (path : KeptPath before ds final) {gas : Nat} {exit : EthFrame}
    (h : Halts before ds gas exit) :
    exit.state = before.state ∧ exit.substate = before.substate := by
  induction path generalizing gas with
  | done => cases h
  | @next before after final d rest running bounded check state substate tail ih =>
    cases h with
    | here short halt =>
      rcases halt with ⟨_, rfl⟩ | ⟨stepped, _⟩
      · exact ⟨rfl, rfl⟩
      · rw [check gas, if_pos short] at stepped
        cases stepped
    | @later _ after' _ _ _ _ paid stepped tail' =>
      have e := check gas
      rw [if_neg (by omega), stepped] at e
      injection e with e
      injection e with e
      obtain ⟨s, u⟩ := ih (tail'.gas_congr e)
      exact ⟨s.trans state, u.trans substate⟩

/-- The earlier BudgetPath.run, now a corollary of BudgetPath.run: on a path that keeps the
state and substate, the exit keeps them too. -/
theorem KeptPath.run {before final : EthFrame} {ds : List Debit}
    (path : KeptPath before ds final) (limit : Nat)
    (children : MessageRunner .fusaka Nat limit) (gas : Nat) (fits : gas ≤ limit) :
    ∃ exit, Verify.Gas.Path.run limit children {before with gas} fits = .ok exit ∧
      exit.state = before.state ∧ exit.substate = before.substate ∧
      observe exit =
        if gas < required ds then ⟨.outOfGas, [], 0⟩
        else observe {final with gas := gas - charged ds} := by
  obtain ⟨exit, ran, short, long⟩ := path.budget.run limit children gas fits
  by_cases h : gas < required ds
  · obtain ⟨s, u⟩ := path.halts (short h)
    exact ⟨exit, ran, s, u, by rw [if_pos h]; exact (short h).observe⟩
  · obtain ⟨s, u⟩ := path.final_state
    have e := long (by omega)
    subst e
    exact ⟨_, ran, s, u, by rw [if_neg h]⟩

/-! ## Today's single-number paths are budgeted paths with exact debits -/

/-- The debit of a step that needs exactly what it charges. -/
def exactDebit (c : Nat) : Debit := ⟨c, c⟩


theorem required_exactDebit (charges : List Nat) :
    required (charges.map exactDebit) = charges.sum := by
  induction charges with
  | nil => rfl
  | cons c rest ih =>
    show required (⟨c, c⟩ :: rest.map exactDebit) = (c :: rest).sum
    rw [required_exact, ih, List.sum_cons]

theorem charged_exactDebit (charges : List Nat) :
    charged (charges.map exactDebit) = charges.sum := by
  induction charges with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, charged_cons, ih, List.sum_cons]
    rfl

#print axioms BudgetPath.run
#print axioms BudgetPath.observe_run
#print axioms Halts.observe
#print axioms halted_path_outOfGas
#print axioms not_outOfGas_iff_below_required
#print axioms KeptPath.budget
#print axioms KeptPath.run
#print axioms required_exactDebit
#print axioms charged_exactDebit

end Verify.Gas.Path
