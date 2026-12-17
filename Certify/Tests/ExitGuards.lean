import Certify.Translation.ExitGuards

/-! Guards restrict the continuation, not the reason returned when a guard fires. -/
namespace Certify.Tests.ExitGuards
open SolidCore.Refinement.Generic Certify.Translation.Paired

private def h : SymState := { scopes := [], writes := [], logs := [] }
private def here := Br.leaf (.normal h)
private def panic := Br.leaf (.reverted (.panic 0x11))
private def check := Br.ite (.arg 0) panic (.ite (.arg 1) here (.leaf (.reverted (.error "bad"))))
private def call (a b : Nat) : Val := ⟨[a, b], fun _ => 0, fun _ _ => 0, 0⟩

example : splitStep check = some ([.arg 0, .un .iszero (.arg 1)], h) := by decide
example : check.eval (call 1 0) = .reverted (.panic 0x11) := by decide
example : check.eval (call 0 0) = .reverted (.error "bad") := by decide
example : check.eval (call 0 1) = .normal h := by decide
example : splitStep (.ite (.arg 0) here here) = none := by decide
example : splitStep (.ite (.arg 0) panic (.leaf (.raised []))) = none := by decide

end Certify.Tests.ExitGuards
