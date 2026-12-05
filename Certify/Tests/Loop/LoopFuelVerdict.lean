import Certify.Loop.LoopFuel

/-!
# The `loop_fuel` reader and its verdict

`LoopFuel.ofDocument` and `LoopFuel.verdict` on documents: word_limit's recorded out-of-gas
obligation as a 2.0 document (the reason fixed_fuel.py recorded, byte for byte), horn's
ok_transfer bounded at its largest iteration count, a literal limit, and the refusals: the schema
crate's fixture (its numbers do not fit), a bound that disagrees with `verdictOf`, another kind, a
draft's version, an unknown field, a missing field, a non-canonical integer and an unsupported loop.
-/

open Lean Certify.Loop

/-- The verdict of a document's text, as one line. -/
def fuelLine (s : String) : String :=
  match Json.parse s >>= LoopFuel.ofDocument with
  | .error e => s!"document: {e}"
  | .ok f => match f.verdict with
    | .ok G => s!"bounded {G}"
    | .error r => r

-- word_limit, as a recorded run refused it: the reason fixed_fuel.py recorded.
#guard fuelLine r#"{"body":{"final_evm_ir":"Evm8.json","function":"SumTo.run","outcome":{"outOfGas":{"numbers":{"body":"2","entry":"1","exit":"3","exit_gas":"2563606","fuel":"231584178474632390847141970017375815706539969331281128078915168015826259279874","gas":null,"header":5,"iterations":null,"limit":{"arg":0},"max_item_cost":"29","max_iterations":"14391281068580","memory":"6","per_iteration_gas":"1281800"},"why":"the fixed bound 148422299984391899293933288584136160286321466344418074985776731181343049572471246606 is at least 2^64"}},"selector":null},"kind":"loop_fuel","schema":"solar-certify","version":"2.4"}"# ==
  "resource: out of gas: the fixed bound 148422299984391899293933288584136160286321466344418074985776731181343049572471246606 is at least 2^64 (115792089237316195423570985008687907853269984665640564039457584007913129639935 iterations, word limit, of at most 2 blocks)"

-- horn ok_transfer, bounded at Kmax = 16051813499571.
#guard fuelLine r#"{"schema":"solar-certify","version":"2.4","kind":"loop_fuel","body":{"function":"Horn.transfer","selector":4244640165,"final_evm_ir":"Evm6.json","outcome":{"bounded":{"header":2,"body":"2","exit":"2","entry":"1","fuel":"32103626999145","iterations":null,"limit":{"arg":1},"max_item_cost":"26","memory":"3","per_iteration_gas":"1149200","exit_gas":"1723803","gas":null,"max_iterations":"16051813499571"}}}}"# == "bounded 18446744073708717003"

-- A literal limit of 10 iterations, with the bound the document states.
#guard fuelLine r#"{"schema":"solar-certify","version":"2.4","kind":"loop_fuel","body":{"function":"C.f","selector":null,"final_evm_ir":"Evm3.json","outcome":{"bounded":{"header":4,"body":"3","exit":"2","entry":"1","fuel":"33","iterations":"10","limit":{"literal":"10"},"max_item_cost":"10","memory":"0","per_iteration_gas":"663000","exit_gas":"663000","gas":"7293000","max_iterations":"27822842858537"}}}}"# == "bounded 7293000"

-- The document's bound is not verdictOf's.
#guard fuelLine r#"{"schema":"solar-certify","version":"2.4","kind":"loop_fuel","body":{"function":"C.f","selector":null,"final_evm_ir":"Evm3.json","outcome":{"bounded":{"header":4,"body":"3","exit":"2","entry":"1","fuel":"33","iterations":"10","limit":{"literal":"10"},"max_item_cost":"10","memory":"0","per_iteration_gas":"663000","exit_gas":"663000","gas":"7293001","max_iterations":"27822842858537"}}}}"# ==
  "input: the document's gas 7293001 differs from verdictOf's 7293000"

-- The schema crate's fixture: 69557906658187 iterations do not fit below 2^64 gas.
#guard fuelLine r#"{"schema":"solar-certify","version":"2.4","kind":"loop_fuel","body":{"final_evm_ir":"Evm4.json","function":"Bump.bump","outcome":{"bounded":{"body":"12","entry":"20","exit":"9","exit_gas":"198909","fuel":"231584178474632390847141970017375815706539969331281128078915168015826259279871","gas":null,"header":3,"iterations":null,"limit":{"arg":0},"max_item_cost":"22100","max_iterations":"69557906658187","memory":"9","per_iteration_gas":"265200"}},"selector":1807200729}}"# ==
  "input: the document is bounded, but verdictOf at 69557906658187 iterations is out of gas 18446756845751391309"

-- An unsupported loop.
#guard fuelLine r#"{"schema":"solar-certify","version":"2.4","kind":"loop_fuel","body":{"function":"C.f","selector":null,"final_evm_ir":"Evm3.json","outcome":{"unsupported":{"why":"a nested loop"}}}}"# == "loop: a nested loop"

-- An unknown kind (the drafts' `fixed_fuel`), another kind, a draft's version, an unknown field, a
-- missing field, a non-canonical integer.
#guard fuelLine r#"{"schema":"solar-certify","version":"2.4","kind":"fixed_fuel","body":{}}"# ==
  "document: envelope: unknown kind \"fixed_fuel\""
#guard fuelLine r#"{"schema":"solar-certify","version":"2.4","kind":"loop_leaves","body":{}}"# ==
  "document: expected a loop_fuel document, got loop_leaves"
#guard fuelLine (r#"{"schema":"solar-certify","version":"2.4","kind":"loop_fuel","body":{"function":"C.f","selector":null,"final_evm_ir":"Evm3.json","outcome":{"unsupported":{"why":"x"}}}}"#.replace "\"2.4\"" "\"1.13\"") ==
  "document: solar-certify document version 1.13 is not readable at version 2.4 or 2.5 or 2.6 or 2.7"
#guard fuelLine r#"{"schema":"solar-certify","version":"2.4","kind":"loop_fuel","body":{"function":"C.f","selector":null,"final_evm_ir":"Evm3.json","outcome":{"bounded":{"header":4,"body":"3","exit":"2","entry":"1","fuel":"33","iterations":"10","limit":{"literal":"10"},"max_item_cost":"10","memory":"0","per_iteration_gas":"663000","exit_gas":"663000","gas":null,"max_iterations":"27822842858537","extra":1}}}}"# ==
  "document: loop_fuel.outcome.bounded: unknown field \"extra\""
#guard fuelLine r#"{"schema":"solar-certify","version":"2.4","kind":"loop_fuel","body":{"function":"C.f","final_evm_ir":"Evm3.json","outcome":{"unsupported":{"why":"x"}}}}"# ==
  "document: loop_fuel: missing field \"selector\""
#guard fuelLine (r#"{"schema":"solar-certify","version":"2.4","kind":"loop_fuel","body":{"function":"C.f","selector":null,"final_evm_ir":"Evm3.json","outcome":{"bounded":{"header":4,"body":"3","exit":"2","entry":"1","fuel":"33","iterations":"10","limit":{"literal":"10"},"max_item_cost":"10","memory":"0","per_iteration_gas":"663000","exit_gas":"663000","gas":null,"max_iterations":"27822842858537"}}}}"#.replace "\"body\":\"3\"" "\"body\":\"03\"") ==
  "document: loop_fuel.outcome.bounded.body: integer \"03\" is not canonical"
