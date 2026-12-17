import Certify.Translation.ProofStore

/-! The early shape check and the post-replay check require the same
definitions. Use synthetic expressions here to test only this predicate,
not as evidence of any proof. The kernel checks proof bodies separately. -/

namespace Certify.Tests.ProofStore
open Lean Certify.Translation

private def leaf : Binding.Leaf :=
  ⟨`Translation.r0, mkConst `input, creationOptionExpr none, none, none, none, none⟩

private def definition (name : Name) (body : Expr) : ConstantInfo :=
  .defnInfo { name, type := mkSort .zero, levelParams := [], hints := .regular 1
              safety := .safe, value := body }

private def proof (name stmt : Name) : ConstantInfo :=
  .thmInfo { name, type := mkConst stmt, levelParams := [], value := mkConst `body }

private def claims : Binding.Lookup := fun n =>
  let root := `Translation.Batch
  ([
    definition (root ++ `Statement) (mkConst (leaf.root ++ `Statement)),
    definition (root ++ `Satisfiable) (mkConst (leaf.root ++ `Satisfiable)),
    definition (leaf.root ++ `Statement) leaf.statement,
    definition (leaf.root ++ `Satisfiable) leaf.companion,
    proof (root ++ `final) (root ++ `Statement),
    proof (root ++ `satisfiable) (root ++ `Satisfiable),
    proof (leaf.root ++ `final) (leaf.root ++ `Statement),
    proof (leaf.root ++ `satisfiable) (leaf.root ++ `Satisfiable)
  ] : List ConstantInfo).find? (·.name == n)

#guard (Binding.checkStatements [leaf] claims).isOk
#guard !(Binding.checkStatements [] claims).isOk
#guard !(Binding.checkStatements [leaf, leaf] claims).isOk
#guard !(Binding.checkStatements [{leaf with literal := mkConst `different}] claims).isOk
#guard !(Binding.checkStatements [{leaf with creation := mkConst `different}] claims).isOk

-- Neither the assertion nor its non-vacuity witness is interchangeable
-- with one from a proof that did not request the policy.
private def policy := { leaf with policy := some (mkConst `bundle) }
#guard !(Binding.checkStatements [policy] claims).isOk
#guard !leaf.companion.equal policy.companion
#guard !policy.statement.equal {policy with policy := some (mkConst `other)}.statement

-- Even whitespace and comments must be part of a text claim. Neither an
-- ordinary policy nor its scope witness can stand in for the file.
private def fromBytes := { policy with file := some (toExpr [65, 10]) }
#guard !fromBytes.statement.equal policy.statement
#guard !fromBytes.companion.equal policy.companion
#guard !fromBytes.statement.equal {fromBytes with file := some (toExpr [65, 32, 10])}.statement
private def untagged := {leaf with file := fromBytes.file}
#guard !(Binding.checkStatements [untagged] claims).isOk
#guard !untagged.statement.equal leaf.statement
#guard !untagged.companion.equal leaf.companion
#guard !untagged.statement.equal fromBytes.statement
#guard !untagged.companion.equal fromBytes.companion
#guard untagged.statement.getAppFn.isConstOf ``SourceFile.Plain.Statement
#guard untagged.companion.getAppFn.isConstOf ``SourceFile.Plain.Scope

-- A negative theorem must never satisfy a positive request. Changing
-- an input, a list of storage observations or the parsed-file flag
-- changes both replay roots of the negative certificate.
private def wrong : Counterexample := default
private def refuted := { policy with violation := some (.call wrong) }
#guard !refuted.statement.equal policy.statement
#guard !refuted.companion.equal policy.companion
#guard !refuted.statement.equal {refuted with file := fromBytes.file}.statement
private def otherCall := {wrong with input := {wrong.input with value := 3}}
private def otherState := {wrong with result := {wrong.result with slots := [(0, 1)]}}
#guard !refuted.companion.equal {refuted with violation := some (.call otherCall)}.companion
#guard !refuted.statement.equal {refuted with violation := some (.call otherState)}.statement

-- Keep the very same names AND the same theorem type, but replace the
-- proposition that name denotes by the satisfiability goal.
private def aliased (root : Name) : Binding.Lookup := fun n =>
  if n == root ++ `Statement then some (definition n (mkConst (root ++ `Satisfiable)))
  else claims n

#guard !(Binding.checkStatements [leaf] (aliased `Translation.Batch)).isOk
#guard !(Binding.checkStatements [leaf] (aliased leaf.root)).isOk
#guard !(Binding.checkStatements [leaf] fun n =>
  if n == leaf.root ++ `satisfiable then none else claims n).isOk
#guard !(Binding.checkStatements [leaf] fun n =>
  if n == leaf.root ++ `final then some (proof n (leaf.root ++ `Satisfiable)) else claims n).isOk

private def deployment (why : InitialClause) (n : Nat) : Binding.Leaf :=
  { policy with violation := some (.creation ⟨why, [(0, n)]⟩) }
private def broken := deployment .invariant 14

#guard !broken.statement.equal (deployment .postcondition 14).statement
#guard !broken.companion.equal (deployment .invariant 15).companion
#guard !broken.statement.equal policy.statement
#guard !broken.statement.equal refuted.statement
#guard broken.statement.getAppFn.isConstOf ``InitialFailure.Statement

-- An ordinary proof, a different template and a detached policy are not
-- evidence about the linked deployment.
private def linked := { leaf with linking := some (mkConst `plan) }

#guard linked.statement.getAppFn.isConstOf ``Link.Statement
#guard !(Binding.checkStatements [linked] claims).isOk
#guard !linked.statement.equal { linked with linking := some (mkConst `other) }.statement
#guard { linked with policy := some (mkConst `fake) }.statement.isConstOf ``False

private def rawLinked := { linked with file := some (mkConst `bytes) }
#guard rawLinked.statement.getAppFn.isConstOf ``SourceFile.Plain.Deployment
#guard !rawLinked.statement.equal linked.statement
#guard !rawLinked.companion.equal linked.companion
#guard !rawLinked.statement.equal { rawLinked with linking := none }.statement

end Certify.Tests.ProofStore
