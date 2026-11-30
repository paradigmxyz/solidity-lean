# Held-out acceptance contracts

Contracts for the generic certification driver that have **no hand-written proofs** anywhere in
this repository: nothing under Certified/, Contracts/ or tests/ was written for them. The driver
has to get each one from its source and spec alone: compile it freshly with solar, export
the stages, generate the proofs and kernel-check the fixed generic theorem over the exact fresh
bytes. The specs are solar-verify NatSpec annotations (`@custom:requires`, `@custom:ensures`,
`@custom:invariant`, `@custom:ghost`, `@custom:decreases`) in the sources themselves.

The expected verdicts are the ones
[scripts/verify/mutant/generic/negatives.py](../../scripts/verify/mutant/generic/negatives.py)
accepts. "Certified or BLOCKED" marks a feature the generic source stage may not cover yet: the
driver must report it BLOCKED with the reason, never Certified by a special case.

| contract | what it exercises | expected |
|---|---|---|
| [Flag.sol](Flag.sol) | inside the envelope, with `@custom:succeeds-if` on every function (the Expected statement's non-vacuity needs one); no arithmetic | Certified |
| [Meter.sol](Meter.sol) | no constructor, no loop, no mapping, no reason string, no internal call; checked addition, one branch | Certified or REJECTED |
| [Gate.sol](Gate.sol) | the same envelope; `require` without a reason (empty revert) | Certified |
| [Clamp.sol](Clamp.sol) | branches, pure functions, checked comparisons, one guarded storage write, a contract invariant, constructor parameters, early returns; no mapping, no hash, no loop | Certified or BLOCKED |
| [StepSum.sol](StepSum.sol) | a bounded loop with a supplied invariant and variant (`triangle`), a checked addition against a storage cap | Certified or BLOCKED |
| [Band.sol](Band.sol) | Clamp renamed, with constants in place of stored bounds | Certified or BLOCKED |
| [EmptyRevert.sol](EmptyRevert.sol) | an empty revert next to a bounded loop (revert, not out of gas) | Certified or BLOCKED |
| [Registry.sol](Registry.sol) | a `mapping(address => bool)`, an owner check, a ghost counter invariant, an indexed event | Certified or BLOCKED |

None makes an external call, uses inline assembly, `delegatecall` or value transfers.

## Negative inputs

The generic negative suite (negatives.py) runs these through the driver; none may come out
Certified.

| source | expected | why |
|---|---|---|
| [negative/ClampWrongSpec.sol](negative/ClampWrongSpec.sol) | REJECTED or BLOCKED | `ensures result > a` is false at x <= a |
| [negative/SiblingLeak.sol](negative/SiblingLeak.sol) | REJECTED | provable only if the then-branch's `x > 5` leaks into the else-branch |
| [negative/SiblingOk.sol](negative/SiblingOk.sol) | Certified | the control: the same code with the true postcondition (both carry `succeeds-if msg.value == 0`, which the certified statement's non-vacuity needs) |
| [negative/MeterWrongSpec.sol](negative/MeterWrongSpec.sol) | REJECTED | Meter with `+ 1` too many, inside the driver's envelope |
| [negative/InitBrokenFlat.sol](negative/InitBrokenFlat.sol), [InvBrokenFlat](negative/InvBrokenFlat.sol), [SiblingFnsFlat](negative/SiblingFnsFlat.sol) | REJECTED | the same faults as InitBroken, InvBroken and SiblingFns, written inside the envelope (no checked arithmetic, reason strings or early returns) |
| [negative/FalseEnvFlat.sol](negative/FalseEnvFlat.sol) | REJECTED or BLOCKED | FalseEnv's fault, written the same way |
| [negative/FalseEnvFixed.sol](negative/FalseEnvFixed.sol) | REJECTED or BLOCKED | `requires block.chainid == 424242`: satisfiable, but false in the statement's fixed environment, where the false postcondition then holds vacuously |
| [negative/VacuousSecond.sol](negative/VacuousSecond.sol) | REJECTED or BLOCKED | the first function (a non-vacuity witness) is correct; the second has a contradictory premise and a false postcondition (solar-verify proves it, vacuously) |
| [negative/VacuousSecondFlat.sol](negative/VacuousSecondFlat.sol) | REJECTED | VacuousSecond with two() storing a constant, so it stays inside the source stage and reaches the per-function precondition check |
| [negative/InvOkFlat.sol](negative/InvOkFlat.sol) | Certified | the control of InvBrokenFlat: the same contract without reset() |
| [negative/SiblingFns.sol](negative/SiblingFns.sol) | REJECTED or BLOCKED | lo()'s false postcondition, provable only if hi()'s premise or proof state reaches it |
| [negative/FalseEnv.sol](negative/FalseEnv.sol) | REJECTED or BLOCKED | contradictory environment premise: the postcondition holds only vacuously |
| [negative/InitBroken.sol](negative/InitBroken.sol) | REJECTED or BLOCKED | the constructor does not establish the invariant |
| [negative/InvBroken.sol](negative/InvBroken.sol) | REJECTED or BLOCKED | a second entrypoint (reset) breaks the invariant |
| [blocked/ExternalCall.sol](blocked/ExternalCall.sol) | BLOCKED | external call |
| [blocked/Reentrancy.sol](blocked/Reentrancy.sol) | BLOCKED | value call with the state written after it |
| [blocked/Delegatecall.sol](blocked/Delegatecall.sol) | BLOCKED | delegatecall |
| [blocked/Assembly.sol](blocked/Assembly.sol) | BLOCKED | inline assembly |

[blocked/](blocked) also holds Payable, Selfdestruct, StringArg and TryCatch (a value transfer,
`selfdestruct`, a `string` argument, `try`/`catch`), each expected BLOCKED; negatives.py does
not list them.

At solar 902cccc2, solar-verify alone (with z3) refutes ClampWrongSpec and SiblingLeak and
proves SiblingOk, and refuses InitBroken, InvBroken and SiblingFns, but it reports FalseEnv
(vacuously), ExternalCall, Reentrancy and Assembly as verified: the envelope and non-vacuity
checks have to come from the driver, not from solar-verify's verdict.

[MANIFEST](MANIFEST) pins the sources by SHA-256; the driver should refuse a run whose source
hash differs.
