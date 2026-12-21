import Certify.Tests.Backend.Toy.Satisfiable

/-! # The toy run's published theorem and its companion. -/

namespace Certified.toy.Final

theorem final : Statement := fun n _ => Nat.add_zero n

theorem satisfiable : Satisfiable := by
  delta Satisfiable
  exact ⟨0, by decide⟩

end Certified.toy.Final
