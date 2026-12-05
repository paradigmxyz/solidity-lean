# Call-trace model, slice 1: external CALLs into open-world callees

What slice 1 of the call-trace design (CALL_TRACE_DESIGN.md: §4 statement, §5 limits, §11 deviations)
proves, on two contracts compiled by solar.

## Headlines

Only the per-run theorems are headlines, each with a kernel-checked non-vacuity companion on the exact
bytecode.

| Headline (per run, admitted runs) | Non-vacuity companion |
|---|---|
| StrategyVault `Certified/c3_trace/Open.source_bytes_run` | `Certified/c3_trace/Witness/Logs.reentrant_source` (reentrant run) |
| Harvester `Certified/c3_keeper/Source/Open.source_bytes_run` | `Certified/c3_keeper/Witness.run_source` (`harvestAndTend()`) |

**Conditional lemmas, not headlines:** `openTrace_of_check_logs` and `open_trace_logs` (both contracts),
and the universal forms `openTrace_of_check_callee` and `open_trace` under `NoCalleeLogsRunIn`.
- No environment is shown to meet their premise (every gas and every call of the scope), so they have
  no non-vacuity companion and are not claimed beyond their premise.
- When the certify trace part generates `NAME.Statement` and `NAME.Final` for these contracts, `Final`
  states the per-run theorem, and the `check-final` rows list the `OpenTrace` lemmas only as conditional,
  non-headline lemmas.

## What is proved

**Per run** (`Open.source_bytes_run`, StrategyVault; the same for Harvester):
- Setting: an environment whose other accounts have distinct addresses below 2^160, neither the
  contract's nor the caller's (`env.WF`), and may hold any code, so a callee may reenter; a call of the
  scope; any gas below 2^256.
- Premise `RunLogsNoneIn env gas code call`: if the frame of the contract's message, run from env's
  state, ends normally or reverts, it ends with an empty log array, before any rollback. It puts no
  condition on a frame that halts exceptionally.
- Claim: each **admitted** run (one that returns an observation and meets the premise) has an observation
  that is SolidCore's result of the checked source under some lawful strategy, or the run halted
  exceptionally, failed, and left the contract's storage and logs unchanged.
- Compiler-side premises: all discharged by the kernel (`checkT1`, `checkCFE`, `patOk`, `noCreate2B`, the
  backend chain).

**What the premise says.** `RunLogsNoneIn` is one fact of the run, not the claim that no callee ever
logged.
- When the outer frame ends normally or reverts, it implies that no callee the run took back on
  success logged: a successful callee's logs are appended to the caller's
  (`AssembleTraceCutQV.child_logs_of_fin`), and a frame never drops a log
  (`AssembleTraceLogs.logs_prefix_runFrame`, any runner, every step of EthLib, no premise).
- It says nothing about a callee that logged and then reverted or failed: EthLib drops such a callee's
  logs, so they never reach the array.
- It says nothing about a run whose outer frame halts exceptionally: such a run meets it whatever its
  callees logged.
- A run whose outer frame ends normally or reverts with logs (a callee that logged and succeeded, say)
  is not admitted, and the theorem makes no claim about it. Callee logs are not modelled in SolidCore's
  observation; changing the shared SolarTV machine to carry them is out of scope.
- The other callee facts are proved from EthLib: the contract's account persists (by the nonce
  invariant), and a callee's output fits a word.

**No value calls, checked on the program.**
- `AssembleTraceValue.patOk` is a kernel check: every CALL comes right after `PUSH 0`, a DUP or PUSH, and GAS.
- `execC_pat` carries the stack invariant along the walk, so at a CALL the value is 0 (`value_zero`).
- Code with no CREATE2 byte (`noCreate2B`) rules out creations.

**Chain on one run:**
- The bytes are EVM IR under the run's oracle (`runs_of_checkCFR_inEV`, revert-relating, design §11.6).
- The EVM IR is the MIR (backend).
- The MIR under that oracle is the MIR under the run table's call-indexed oracle (`mir_FO_eq`, §11.7).
- That MIR is SolidCore under the run table's positional strategy (`stageT_run`, §11.5).
- Its post-call worlds are the sent worlds with the contract's storage replaced by a finite one
  (`setSelfStorage`, `storage_of_tx`, §11.8).
- The generic form is `AssembleTraceCallee.trace_source_bytes_in_logsE`.

**Shape:** `OpenTrace` (Verify/ShapeTrace.lean) in the environments in which every in-scope run whose
outer frame ends normally or reverts ends with no log (`openTrace_of_check_logs`,
`Open.open_trace_logs`).

**What is not proved.** This is observable refinement of each admitted run, not an equivalence of call
traces. It does not prove:
- runner totality (the statement is about runs that return an observation);
- that the bytecode's CALL requests match the source's (only the observation is related);
- full-world rollback (an abort is related on the contract's observation: failure, its storage, no logs).

## Targets

| | StrategyVault (Yearn-v2-style strategy bookkeeping) | Harvester (keeper) |
|---|---|---|
| Lean | `Certified/c3_trace/` | `Certified/c3_keeper/` |
| Bytecode | 330 bytes, solar 698bec18 -Ogas osaka | 478 bytes |
| Functions in scope | 3 getters; `withdrawFromStrategy(uint256)` (1 CALL); `harvestAndWithdraw()` (2 CALLs, target re-read from storage) | 4 getters; `harvestStrategy()`, `tendStrategy()`, `harvestAndTend()` (2 CALLs) |
| Per run | `Open.source_bytes_run` | `Source/Open.source_bytes_run` |
| Open shape | `Open.open_trace_logs` | `Source/Open.open_trace_logs` |
| Non-vacuity on the exact bytes | `Witness/Logs.reentrant_source` (reentrant run) | `Witness.run_source` (`harvestAndTend()`, two CALLs) |
| Non-vacuity at source and MIR | `nonvacuous_call` | `nonvacuous`, `nonvacuous_harvest` |

**Witness on StrategyVault's exact bytecode, on EthLib's processMessage** (`Certified/c3_trace/Witness/`):
- `Vault.callback`: during `harvestAndWithdraw()`, B (0x3000) runs exactly one nested message, the
  vault's `setStrategy(0x4000)`.
- `RunEnv.run_env`: the run succeeds with output 7 and slot 0 = 0x4000.
- `RunEnv.delta_env_env0`: it differs from the run without the callback only in slot 0.
- `Vault.run_envR`: a failing callee gives a failed run that changes nothing.
- `Logs.rest_logs` re-evaluates the run's last stage and checks that the frame ends with no error and an
  empty log array; `Logs.run_logs_none` is `RunLogsNoneIn` on the witness.
- `Logs.reentrant_source`: the reentrant run's observation (success, output 7, strategy = 0x4000) is
  SolidCore's result of the checked contract under a lawful strategy, from every initial world. It
  applies `Open.source_bytes_run` with every premise discharged by the kernel; the abort branch is refuted
  by the success.
- Kernel cost: `RunEnv` checkpoints the run with literal states proved equal by a local `kernel_rfl`
  command (`addDecl` of an `Eq.refl` theorem, checked by the kernel only). Peak about 4 GB.

**Witness on Harvester's exact bytecode** (`Certified/c3_keeper/Witness.lean`):
- The environment puts a hand-written strategy at Harvester's constant address: `harvest()` returns 7 and
  `tend()` returns 3.
- EthLib's `processMessage` runs `harvestAndTend()` (two CALLs), evaluated by the kernel through `pmF`.
- `run_env`: the run succeeds with no output and books lastProfit = 7, totalProfit = 7, totalInvested = 3.
  Its frame ends with no error and no log, so it meets `RunLogsNoneIn` (`run_logs_none`).
- `run_source`: `SourceCheck.source_bytes_run` applied to that run, every premise discharged by the kernel.
- The four run checks are evaluated one at a time (`set_option Elab.async false`), at about 6 GB each.

## Controls (each proved false by the kernel)

- **Bytes** (`Slice1.lean`, both): value operand mutated, CALL → DELEGATECALL, certificate without calls.
- **Program** (`AssembleTraceValue`): a CALL whose value is 1 (`progOne_refused`), or comes from before the
  block (`progStack_refused`), is refused by `patOk`. A CREATE2 byte is refused by `noCreate2B`
  (`noCreate2B_refused`).
- **MIR** (Harvester): CALL value 0 → 1, calls swapped, a storage read moved before a call or between calls.
  **MIR** (StrategyVault): wrong slot, wrong address mask.
- **Scope** (both): empty selector list, wrong order, foreign selector.
- **Program end**: `dynKD_ok` (E < code.size).

## Differential

A SolidCore replay of revm's own CALL outcomes agrees on every slice-1 case. The cases with a callee that
logs and succeeds mismatch, as designed: their outer frame ends normally or reverts with logs, so they
fail `RunLogsNoneIn` and are not admitted. forge: 10/10.

## Deviations from the design (§11)

- §11.5 Positional strategy.
- §11.6 Revert-relating bytes edge.
- §11.7 Two oracles bridged.
- §11.8 Post-call worlds from EthLib states.
- §11.9 The callee-log premise, now `RunLogsNoneIn`, a fact of one run.

Also:
- solar emits no EXTCODESIZE guard before a CALL that expects a word return; it relies on the
  returndatasize check.
- Code copies to refactor later: `AssembleTraceSimE`, `CutQR`/`CutQN`, `segTV` (`segTR` with the new premise, in
  the same file) and the `…V` wrappers.

## Still refused or open

- **Refused at the source (§5):**
  - three or more CALLs on a path, a call in a loop or modifier, a syntactic self-call;
  - STATICCALL (slice 2), DELEGATECALL/CALLCODE;
  - value calls, payable, balance reads, fallback/receive;
  - try, a gas option, a non-word return, creation, selfdestruct, assembly;
  - before a call: compound storage assignments, logs, if;
  - a write to an address-typed storage field (`check_setStrategy_refused`).
- **The spec (`Post`)** is trivial in both instances.
- **No source-level counterfactual** (`runS σFail ≠ obs`) is stated; the bytes-level one is (`run_envR`).
- **The driver's CERTIFIED line** waits on the certify driver's trace schema and the Lean certify trace part.

## Checking it

`lake build C3Trace` builds every C3 module. The C3 files hold 144 `#print axioms` pinned with
`#guard_msgs`, so the build checks them: each lists only `propext`, `Classical.choice` and `Quot.sound`
(some fewer). No `sorry`, `native_decide` or `bv_decide`. The heaviest module (`Certified.c3_keeper.Witness`)
peaks at about 6 GB in one `lean` process.
