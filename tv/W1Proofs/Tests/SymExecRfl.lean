import W1Proofs.Tactic

/-! Regression for `sym_exec`'s closing `rfl`: a STOP path where one program ends in
`State.initial call` and the other in the same state rebuilt field by field with
`memory := Mem.initial` (MyContract's `normalThing()` and `specialThing()` at the scheduling
stage). The two are equal only once `State.initial` unfolds, which `with_reducible rfl` does
not do, so the goal needs the default-transparency `rfl` alternative. -/

namespace SolarTV.Milestone.W1

open Machine

theorem sym_exec_stop_initial (_o : Oracle) (call : Call) :
    (some (Halt.stop, State.initial call) : Option (Halt × State)) =
      some (Halt.stop,
        { memory := Mem.initial, storage := (State.initial call).storage,
          transient := (State.initial call).transient, world := (State.initial call).world }) := by
  fail_if_success with_reducible rfl
  sym_exec

/-- info: 'SolarTV.Milestone.W1.sym_exec_stop_initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sym_exec_stop_initial

end SolarTV.Milestone.W1
