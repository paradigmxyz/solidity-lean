# Loom, vendored

Loom's monad algebras and weakest preconditions, ported to Lean 4.35. The `Loom` library builds
every module under `Loom/`, and `Loom.lean` imports them all: MonadUtil, SpecMonad, Defs,
Instances/Basic (with DivM and its partial and total correctness algebras), Instances/StateT,
ExceptT, ExceptTErr, ReaderT, Gen, WP/Basic (with the loop, lifting, ExceptT, StateT and ReaderT
sections), WP/Liberal and WP/Variant. Upstream's VC tactic layer (DoNames', Options, Gen, Attr,
Matcher, Tactic), NonDetT, Meta, TacticAsync and the SMT layer are not vendored.

Statements changed by the Lean 4.35 API:

* `MAlgPartial.csup_lift` and `PartialCorrectness.wp_csup` take the chain proof
  (`Lean.Order.CCPO.csup` now takes a proof of `chain`, not the set).
* `triple_forIn_range` and `triple_forIn_range_step1` are on `Std.Legacy.Range` (Lean renamed
  `Std.Range`).
* The `ForIn m Lean.Loop Unit` instance's `forIn` no longer takes the loop value separately
  (`ForIn.forIn`'s signature changed).

Added (not upstream; candidates for an upstream PR):

* `DivM.csup_eq`, `StateT.csup_apply`, `StateT.bot_apply`, `ReaderT.csup_apply`,
  `ReaderT.bot_apply`: the supremum of a chain, now a choice, as the flat or pointwise one.
* `Instances/ExceptTErr.lean`: an error-aware algebra, `MAlgExceptErr` on `ExceptT ε m` with
  assertions `(ε → l) → l`, and `MAlgExceptErrProp` on `Except ε` with `(ε → Prop) → Prop`
  (and `MAlgDet`), whose weakest precondition takes the predicate an exception must meet.
* `WP/Variant.lean`: `Loop.bounded`, `Loop.whileBounded`, and the total-correctness rules
  `triple_bounded` and `triple_while` (invariant plus a natural-number variant) for monads
  that cannot diverge, with `bounded_eq_of_variant`.
