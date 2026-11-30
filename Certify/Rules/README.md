# certify_vc: the cascades it replaces

\`Certify/Rules.lean\` holds the rule sets and the one entry tactic, \`certify_vc\`, that replace the
tactic cascades solar's \`tools/certify\` generators print (inventory at solar 8d46e55f). A
generator writes \`certify_vc\` (with \`[h, ..]\` for a lemma the goal does not reach) where it wrote
the cascade; the theorem statements do not change.

| Generator line | Cascade | Goal | certify_vc rule |
|---|---|---|---|
| spec_connect.py:2313-2320 | `first \| tree_meets_fixed [ds] \| tree_meets_fixed_packed [ds]` | `TreeMeetsFixed b fs ctx n T` | generator `tree_meets_fixed`: `treeMeetsStepsWith ds certify_close (big := true)`; leaves by set `certify` (omega, then packed_close, …) |
| spec_connect.py:1508-1516 | `first \| tree_meets_map' [ds0] nil \| tree_meets_fixed [ds0] \| tree_meets_fixed_packed [ds0]` (earlier generators), `first \| fixed \| packed` (8d46e55f) | `TreeMeetsFixed b fs.noSucc ctx n T` | same generator; `FnSpec.noSucc` unfolds by `certify_unfold` |
| spec_connect.py:1508 (lits) | `tree_meets_map' [ds0] hsep` | `TreeMeetsFixed b fs.noSucc ..`, `hsep : MapSlotsSeparated ..` | generator `tree_meets_map'` (hypothesis from the context) |
| spec_connect.py:2305, 2310 | `tree_meets_map2 [ds] hsep`, `tree_meets_map [ds] hsep` | `TreeMeetsFixed ..` with `NestedSlotsSeparated` / `MapSlotsSeparated` | generators `tree_meets_map2` / `tree_meets_map` |
| spec_connect.py:2313 (no ghost) | `tree_meets [ds]` | `TreeMeets ..` | generator `tree_meets` (same steps, leaves by `certify`) |
| spec_connect.py:503-507, 1498-1502 | `tree_succeeds_try [ds]`, `tree_succeeds_map [ds] hsep`, `have hsep' := ..map hsep; tree_succeeds_map ..` | `TreeSucceeds ..` | generator `tree_succeeds_try` / `tree_succeeds_map` by the context |
| spec_connect.py:1164 | `intro a ha hne; have hca ..; tree_meets_fixed [ds0]` | `TreeMeetsFrom ..` | generator from every caller (`ctxAt` by `certify_unfold`, `hca` added) |
| spec_connect.py:1193-1198 | `intro a ha hne; have hca ..; tree_succeeds_try [ds]` | `∀ a, .. → TreeSucceedsAt ..` | generator `tree_succeeds_try` from every caller |
| spec_connect.py:1216-1222 | `first \| (simp [..] at hne; done) \| (try simp only [..] at hsat; simp_all; done)` | `ValueRefuses ..` after its intros | `certify_leaf`: unfold, Aesop norm simp_all, `(simp_all; done)` |
| spec_connect.py:376-378 | `simp [ds] at h; all_goals omega` | refutation, requires unsat | `certify_leaf` (omega, safe 0) |
| spec_connect.py:389-392 | `simp [deployed, ds]; all_goals first \| rfl \| decide \| omega` | refutation, invariants at deploy | `certify_vc [deployed]`: `certify_leaf` (omega 0, rfl 1, decide 2) |
| spec_connect.py:405-407, 418-434 | `refine .. <;> simp [ds]; all_goals first \| rfl \| decide` | refutations: value, succeeds, meets | `refine .. <;> certify_vc` |
| spec_connect.py:1427 | `· simp [spec, B] at hi <;> omega` | index past the specs | `certify_leaf` |
| spec_connect.py:1481 | `spec_pre_zero [spec, B]` | `Pre b fs ctx pre call args` | generator `spec_pre_zero` |
| shape_gen.py:683, 690 | `first \| exact Or.inl rfl \| exact Or.inr (by simp [valueGuarded, valueZero, B])` | `fs.succeedsIf = [] ∨ valueGuarded fs` | `certify_leaf`: unfold (`certify_unfold` has `valueGuarded`, `valueZero`), Or rules (`Or.inl` 60%, `Or.inr` 50%), rfl |
| shape_gen.py:700 | `· simp [B] at hi <;> omega` | index past the specs | `certify_leaf` |
| shape_gen.py (published) | `spec_pre_zero [B]` | `Pre ..` | generator `spec_pre_zero` |
| loop_final.py:672 | `and_intros <;> first \| decide \| exact Nat.zero_le _ \| rfl` | conjunction of closed facts | `certify_leaf` (Aesop splits `∧`; decide, omega, rfl) |
| loop_final.py:3818 | `first \| rfl \| decide \| simp [Bq, decodeWords, Ty.ofWord]` | words decode | `certify_vc [decodeWords, Ty.ofWord]` |
| loop_final.py:691 | `all_goals (revert hens; decide)` | rejection of a witness | `certify_leaf` (decide) after `revert hens` |

Not cascades, left as they are: `rcases hx with rfl \| .. <;> assumption` (loop_final.py:361, 2622,
2664, 2917, 3121; loop_resources.py:956, 1399; certify.py:348: one case split, every case by the same
tactic), `refine .. <;> exact Bool.false_ne_true ..` (shape_gen.py:867), the ctor precondition's
`simp only [ctorPost]; rw [creation_store ..] <;> simp [..] <;> omega` (loop_final.py:3819-3824,
one pipeline), `try unfold shapeOf at h` (shape_gen.py:70, the Lowering's form), and
loop_resources.py:364's `sym_exec_st` block facts (fuel, not a spec VC).

The leaf closers of the tree tactics in Verify/ (`tree_meets`'s `omega`, `tree_meets_fixed_packed`'s
`first \| omega \| packed_close`, `tree_succeeds_try`'s `first \| omega \| mul_close \| .. \| packed_close`)
are the rules of the Aesop set `certify`: `omega` safe 0; `packed_close` 90%, `mul_close` 80%,
`(simp_all; done)` 70%, `(simp_all; omega)` 60%, `spec_word_close` 50%, `(simp_all; spec_word_close)` 40%.

## Tested

On a corpus of 21 contracts' generated modules (their SpecConnect.lean and Shape.lean, built
against their own modules at solidity-lean adbf49fa6): the rows for `TreeMeetsFixed` (with and
without `noSucc`), `TreeSucceeds` (`tree_succeeds_try`), the `Or` guard, the index bound and
`spec_pre_zero`. Every theorem the cascades proved, `certify_vc` proves (same statements; the
`#print axioms` guards pass), and every mutant the cascades refuted (a tree's last addition made
a subtraction), it refutes. The other rows dispatch as listed but no corpus module reaches them.
`Certify/Tests/Rules.lean` checks the leaf rules and the extra lemmas on small goals.
