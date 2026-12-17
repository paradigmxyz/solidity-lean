import Certify.Translation.SpecInput
import Certify.Translation.InitialFailureVC

/-! A constructor policy is neither a runtime precondition nor a hint.
The claimed guarantee must hold of the actual store, not of a convenient
example, and must distinguish it from another store at the same arguments. -/

namespace Certify.Tests.InitialPolicy
open SolidCore.Spec Certify.Translation Certify.Translation.Policy Certify.SpecConnect.SpecJson

private def balance : Term := .load (.slot 0) (.lit 0) 32 (.uint 256)

private def limit : Term := .bin .le balance (.lit 100)

private def opening : CtorSpec :=
  ⟨[.uint 256], [.bin .gt (.arg 0) (.lit 0)], [.bin .eq balance (.arg 0)]⟩

private def checked : Bundle :=
  ⟨⟨"Credit", [], [limit], [], [], some opening⟩, 0⟩

private def implicitCtor : Bundle :=
  { checked with spec := { checked.spec with ctor := none } }

private def starting (n : Nat) := [(0, n)]

local macro "initial_policy" : tactic =>
  `(tactic| set_option linter.unusedSimpArgs false in
      simp [InitialFailure.fails, startCheck, startingEnv, starting, opening, limit, balance, checked, implicitCtor,
        allTrue, decodeWords, Ty.ofWord, Ty.ofBits, SolidCore.Spec.slotOf, ctorEnv, ctorPost, mkEnv,
        Env.cur, SolidCore.Spec.eval, SolidCore.Spec.BinOp.apply, ofProp_ne_zero, ofProp_eq_zero,
        wordMod, SolarTV.slotValue, toWord] <;> decide +kernel)

example : startCheck checked [14] (starting 14) (starting 15) = true := by initial_policy

-- Wrong argument, wrong store, no contrast, violated precondition, violated invariant.
example : startCheck checked [16] (starting 14) (starting 15) = false := by initial_policy
example : startCheck checked [14] (starting 15) (starting 17) = false := by initial_policy
example : startCheck checked [14] (starting 14) (starting 14) = false := by initial_policy
example : startCheck checked [0] (starting 0) (starting 1) = false := by initial_policy
example : startCheck checked [101] (starting 101) (starting 1) = false := by initial_policy
example : startCheck checked [] (starting 14) (starting 15) = false := by initial_policy

-- The invariant matters even without an annotated constructor.
example : startCheck implicitCtor [] (starting 100) [] = true := by initial_policy
example : startCheck implicitCtor [] (starting 101) [] = false := by initial_policy

-- A real failure is not the negation of a successful witness check.
-- Contradictory requirements, absent arguments and an unannotated
-- constructor are not a postcondition counterexample.
example : InitialFailure.fails checked [14] ⟨.postcondition, starting 15⟩ = true := by
  initial_policy
example : InitialFailure.fails checked [14] ⟨.invariant, starting 15⟩ = false := by
  initial_policy
example : InitialFailure.fails checked [101] ⟨.invariant, starting 101⟩ = true := by
  initial_policy
example : InitialFailure.fails checked [101] ⟨.postcondition, starting 101⟩ = false := by
  initial_policy
example : InitialFailure.fails checked [0] ⟨.postcondition, starting 15⟩ = false := by
  initial_policy
example : InitialFailure.fails checked [0] ⟨.invariant, starting 101⟩ = false := by
  initial_policy
example : InitialFailure.fails checked [] ⟨.postcondition, starting 15⟩ = false := by
  initial_policy
example : InitialFailure.fails implicitCtor [] ⟨.invariant, starting 101⟩ = true := by
  initial_policy
example : InitialFailure.fails implicitCtor [] ⟨.postcondition, starting 0⟩ = false := by
  initial_policy

#guard stateOnly limit
#guard stateOnly (.all "i" (.uint 256) (.len (.entry (.slot 1) (.var "i"))))
#guard !stateOnly (.bin .eq balance (.arg 0))
#guard !stateOnly (.load (.slot 1) (.ret 0) 1 .bool)
#guard !stateOnly (.len (.entry (.slot 0) (.env .sender)))
#guard !stateOnly (.old (.env .value))
#guard !stateOnly (.ghost "g" [])
#guard !stateOnly (.call "helper" [])


private def runtime : FnSpec :=
  { name := "Credit.draw", selector := 1, payable := false, params := [], rets := []
    requires := [], succeedsIf := [], ensures := [limit] }

private def ctor : CtorExportJ :=
  ⟨[], 0, opening.params, opening.requires, opening.ensures, []⟩

private def wire : ContractExportJ :=
  { name := "Credit", facts := [], ctor_refused := none
    bundle := { implicitCtor with spec := { implicitCtor.spec with specs := [runtime] } }
    ghost_refused := [], ghost_sets := [], ctor_ghost_sets := [], ctor_ghost_sets_declared := false
    ctor_export := some ctor }

private def fromExport (w : ContractExportJ) : Option Bundle :=
  let sha := String.ofList (List.replicate 64 'e')
  let doc : SpecExportJ := ⟨⟨"Credit.sol", sha, "", [], ""⟩, [w], [], none⟩
  (select (Lean.toJson doc) "Credit" sha sha).toOption

#guard (fromExport wire).any fun b => b.spec.ctor.any fun k =>
  k.requires.length == 1 && k.ensures.length == 1
#guard (fromExport { wire with ctor_refused := some "refused" }).isNone
#guard (fromExport { wire with ctor_export := some { ctor with ensures := [] } }).isNone
#guard (fromExport { wire with ctor_export := some { ctor with succeeds_if := [limit] } }).isNone
#guard (fromExport { wire with ctor_ghost_sets_declared := true }).isNone
#guard (fromExport { wire with ctor_export := some { ctor with fuel := 3 } }).isNone
#guard (fromExport { wire with ctor_export := some { ctor with
  ensures := [.call "unknown" []] } }).isNone

end Certify.Tests.InitialPolicy
