import SolidCore.Refinement.Generic.MirRun

/-! The constant path follows word semantics, including signed overflow and division
by zero. It must refuse an unknown operand and a partially overwritten word. -/

namespace SolidCore.Refinement.Generic

example : symPure 0 .sdiv [.w (.lit (2 ^ 256 - 7)), .w (.lit 2)] =
    some (.w (.lit (2 ^ 256 - 3))) := by decide +kernel
example : symPure 0 .smod [.w (.lit (2 ^ 256 - 7)), .w (.lit 2)] =
    some (.w (.lit (2 ^ 256 - 1))) := by decide +kernel
example : symPure 0 .sdiv [.w (.lit 24), .w (.lit 0)] =
    some (.w (.lit 0)) := by decide +kernel
example : symPure 0 .sdiv [.w (.lit (2 ^ 255)), .w (.lit (2 ^ 256 - 1))] =
    some (.w (.lit (2 ^ 255))) := by decide +kernel
example : symPure 0 .sdiv [.w (.arg 0), .w (.lit 2)] = none := by decide +kernel
example : memWord (fun _ => .lit 0) 4096 = some (.lit 0) := by decide +kernel
example : memWord (fun i => if i == 31 then .lit 1 else .lit 0) 0 = none := by decide +kernel

/-- info: 'SolidCore.Refinement.Generic.symPure_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symPure_at

end SolidCore.Refinement.Generic
