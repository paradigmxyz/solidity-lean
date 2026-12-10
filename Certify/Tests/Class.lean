import Certify.Class

/-! The failure classes (`Certify.Class`): their names in the mutant table's order, with
`nonvacuity_missing` and `nonvacuity_failed` after `unclassified`, each read back from its name,
and the kind of a part's refusal record read from its decoded fields. -/

open Certify

#guard Class.all.map (·.name) == ["assembly_check", "stage_check", "ctx_gas_check", "gas_bound",
  "any_caller_check", "source_stage_check", "statement_check", "bytecode_bound", "generator_refused",
  "checker_refused", "axiom_audit", "kernel_replay", "spec_refuted", "below_strongest", "timeout",
  "recursion_depth", "memory", "infrastructure", "unclassified", "nonvacuity_missing", "nonvacuity_failed"]

#guard Class.all.all fun c => Class.ofName? c.name == some c

#guard Class.ofName? "check_final" == none

#guard Class.nonvacuityMissing.isCheck && Class.nonvacuityFailed.isCheck && !Class.unclassified.isCheck

#guard refusalKind? "{\"ok\": false, \"kind\": \"gas\", \"why\": \"x\"}" == some "gas"

#guard refusalKind? "{\"ok\": false, \"refused\": \"statement\"}" == some "refused statement"

#guard refusalKind? "{\"ok\": false}" == none && refusalKind? "not json" == none
