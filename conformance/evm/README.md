# EVM conformance

This job runs the Ethereum execution test suite against the EVM model the refinement theorems
are stated over, so that a certificate's "the bytes behave like the source" rests on a model
that agrees with the reference tests where the certified bytes go.

## The model under test

Every published statement runs the runtime bytes with
`SolidCore.Verify.Generic.runAt` ([Verify/Generic/Expected.lean](../../Verify/Generic/Expected.lean)),
which is `SolidCore.Refinement.Final.Target.runWithFrom`
([SolidCore/Refinement/Solar/AssembleCtxGasFrom.lean](../../SolidCore/Refinement/Solar/AssembleCtxGasFrom.lean)):
EthLib's `processMessage` at fork `.fusaka` (Osaka) with the one-counter gas meter
(`Meter := Nat`). The backend composition of solar-tv states its result over EthLib's frame
interpreter at `.dencun` (Cancun). So the model is EthLib, at the revision
[lake-manifest.json](../../lake-manifest.json) resolves.

`vendor/evmyul` holds no EVM interpreter: only the data types, `UInt256` and Keccak that
`vendor/evm-interaction` and the source semantics import (see [vendor/README.md](../../vendor/README.md)).
No theorem runs bytecode on EVMYulLean's semantics, so there is no EVMYulLean model to test here.

Osaka and Cancun transactions run `runTransaction Nat`, which calls `processMessage` with the
same `Meter := Nat` instance the statements use, so a state test exercises the function the
statements name. The tests run EthLib's compiled code: the same definitions the kernel unfolds
(EthLib's specification has no `implemented_by`, `extern` or `csimp`), trusting Lean's compiler
and runtime on top of the kernel.

## What runs

The suite is execution-spec-tests, release `tests@v21.0.2` (commit `e27f097e`), pinned with its
URL, size and sha256 in [pins.toml](pins.toml). EthLib's fetcher checks the digest, and
[check_pins.py](check_pins.py) fails when EthLib's own pin of the archive, its toolchain, or the
EthLib revision in `lakefile.lean` and `lake-manifest.json` differ from what this job expects.
Each case runs EthLib's own runner for its format, unchanged
(`bindings/python/tests/parity/runners.py` in EthLib): a state test compares the post-state
root, the logs hash, the gas used and the receipt status with the fixture's.

| tier | cases |
|---|---|
| `certified` | state tests whose every code (each pre-state account's, and a creation's init code) uses only opcodes of the certified runtimes ([opcodes.json](opcodes.json): 50 opcodes from 44 distinct runtimes) |
| `all` state tests | every state test |
| `all` blockchain tests | every blockchain test |

[select_cases.py](select_cases.py) builds each tier from the fixtures' index. For the certified tier it reads
every byte of a code as an opcode, data included, so it can only leave cases out, never let a
case with another opcode in.

## Results at EthLib 2cd5d14a

Run on one machine from a fresh fixture cache; every selected case passes, none is out of scope.

| fork | certified tier (state tests) | every state test | every blockchain test |
|---|---:|---:|---:|
| Osaka | 1718 / 1718 | 14665 / 14665 | 17441 / 17441 |
| Cancun | 1152 / 1152 | 11578 / 11578 | 12875 / 12875 |
| Amsterdam | | 16908 / 16908 | |
| Prague | | 13919 / 13919 | |
| Shanghai | | 4086 / 4086 | |
| Paris | | 3887 / 3887 | |
| London | | 3872 / 3872 | |
| Berlin | | 3593 / 3593 | |
| Istanbul | | 2652 / 2652 | |
| ConstantinopleFix | | 2525 / 2525 | |
| Byzantium | | 2332 / 2332 | |
| SpuriousDragon | | 961 / 961 | |
| Homestead | | 883 / 883 | |
| TangerineWhistle | | 881 / 881 | |
| Frontier | | 813 / 813 | |

The certified tier leaves out 667 Osaka and 517 Cancun state tests whose accounts have no code
(they test transaction validity alone); the `all` tier runs them. Blockchain tests have no
certified tier, since every block calls the system contracts of the pre-state.

## Out of scope

[out-of-scope.toml](out-of-scope.toml) lists the cases EthLib knowingly fails that do not bear on
the certified bytes, each with its reason and source; each must fail (strict xfail), so a fixed
case fails the run until its entry goes. Only this list makes a case out of scope: an expected
failure it does not name counts as a failure. An entry names its case, fork and tier and holds
there only, never for the same id at another fork or tier. It is for state tests only (an entry
naming a case of another format is refused), and it excuses only a failed comparison of the
fixture: EthLib's runner raised an assertion, or pytest's `Failed` for an expected error that
did not happen, and fixture_check named a mismatch. The marker expects only those raises, and
the summary refuses any other as `excused_error`; no other format counts as compared, since
EthLib's blockchain runner, for one, asserts on a block that does not decode before it compares.
An entry is stale (and fails the run) only in a run of its tier that ran state tests at its fork
without its case; the blockchain run at the same fork and tier never makes it stale. A report
whose test case holds more than one outcome is refused, and so is a result recorded under another
tier than the selection's: it is counted in no column (passed, run or seen) but its own, and its
row fails. It is empty: no selected case fails.

Not covered by this job:

* SolidCore's own message and pre-state construction (`messageFromWith`, `preStateFrom`) and the
  observation it reads (`runWithFrom`): part of each statement, not of EthLib.
* Blockchain tests at forks other than Osaka and Cancun, and the engine, sync and transaction
  formats.

## Controls

A pass means something only if a wrong model fails. Each patch in [controls/](controls) makes
one change to EthLib that the certified bytes depend on:

| control | change | certified tier fails |
|---|---|---:|
| [add-overflow.patch](controls/add-overflow.patch) | ADD one too high when the sum wraps | 12 (6 Osaka, 6 Cancun) |
| [sstore-set-price.patch](controls/sstore-set-price.patch) | setting a zero slot costs 20001 gas instead of 20000 | 375 (235 Osaka, 140 Cancun) |
| [calldataload-tail.patch](controls/calldataload-tail.patch) | CALLDATALOAD past the end of the call data reads 0 instead of the zero-padded tail | 62 (31 Osaka, 31 Cancun) |

[check_refusals.sh](check_refusals.sh) shows each refusal of the runner bites (no archive cache,
no case, a format with no runner, an out-of-scope entry without a reason, with a blank reason,
with an unknown key, one that passes, one that names no selected case, a planted assertion, an
operational error in an out-of-scope case with and without the marker's guard, an out-of-scope
entry at another fork, at another tier, or for a blockchain test, no tier, a report of another
tier, a run whose every case is skipped), and [test_tools.py](test_tools.py) does the same for the scripts.

For every state test the job also records the verdict of [fixture_check.py](fixture_check.py):
its own comparison of the fixture's expected result (state root, logs hash, gas used, status,
rejection), decoded into types, with a second run of the transaction through EthLib. It names
the fields that differ, including a rejection for another reason than the fixture expects (matched
with the exception names of EthLib's own transaction tests). Only a `TransactionError` with a
nonzero code is a rejection: code 0 (an input EthLib could not read) and any other exception make
the verdict "error", never a rejection. A failure counts as caught only with such a mismatch and
only when the test itself ran to its comparison and failed there: a skipped or errored test is
never a catch, whatever the comparison recorded. An assertion without a mismatch is
"unexplained", and a case EthLib's runner passes but the comparison disputes fails.

CI applies `add-overflow.patch`, rebuilds, and requires the certified tier to fail
([check_control.py](check_control.py)). The control bites only when its run is complete, every
case it fails carries a fixture mismatch (never an unexplained assertion, an error, another
exception or a skip), the cases of [controls/add-overflow.expect](controls/add-overflow.expect)
are among those mismatches, some case passes (so a mutation that breaks the run does not count),
and every row ran at least its minimum with nothing skipped. check_refusals.sh plants an
`AssertionError` in place of EthLib's runner and requires check_control to refuse it.

## Accounting

A run passes only if the reports hold every selected case exactly once, under the fork and format
the selection gave it (a result reported under another fork or format is not that case's), and,
for each requested fork and format, exactly the number of cases the selection kept, which must not
be 0
([summarize.py](summarize.py)). So a fork the certified tier filters down to nothing, or one that
drops out of the reports, fails the run.

Every gate fails when it tested nothing. [minimums.toml](minimums.toml) gives the least number of
cases each tier must run for each fork and format, at the pinned fixtures; a pair without one is
refused by select_cases.py and summarize.py. The summary has a row with a verdict for every fork
and format selected or reported, counts skipped cases apart (never as passes or as run), and
fails a row that skipped every case or ran fewer than its minimum. check_refusals.sh counts the
refusals it checked and fails unless all of them ran, including one where every case is skipped.

## Documents

Every document the job reads (its pins and out-of-scope list, Lake's manifest, EthLib's sources,
the opcode table, the fixtures and their index, its cases and selection files, its summaries and
pytest's JUnit reports) is decoded once into a dataclass by
[conformance_schema.py](conformance_schema.py), which refuses a missing key, a value of the wrong
type and, in the job's own files, an unknown key. No script reads raw JSON, TOML or XML fields.

## Resource admission

CI turns swap off before anything runs, and every heavy step (the EthLib build, each tier, the
runner refusals, the control's rebuild and run) runs through [capped.sh](capped.sh): a transient
systemd scope with `MemoryMax` of `CONFORMANCE_MEMORY_MAX` (6G in CI, 7G for the EthLib build; both
under the runner's 7.75 GiB MemTotal), `MemoryHigh` of `CONFORMANCE_MEMORY_HIGH` (1G lower: the
kernel reclaims page cache there, so the peak, which counts page cache, keeps headroom under the
cap; without it the build's peak sat on its cap, and on 4 CPUs with a 7G cap and 6G high it
peaked at 6.45 GB) and
`MemorySwapMax=0`. Inside it [admission.py](admission.py) refuses to start unless it reads back a
finite `memory.max` within MemTotal, a finite `memory.high` below it, a `memory.swap.max` of 0 and SwapTotal 0; any value it cannot
read is a refusal. It records the step's `memory.peak` and the scope's OOM counters
(`memory.events` oom and oom_kill) in `out/admission/<step>.json`, and fails the step on an OOM
kill or a peak above the cap. The last step, `admission.py check`, fails unless every expected step
has exactly one such record and every record is bounded, swapless, OOM-free and successful.

## Running it

```
git clone https://github.com/ethereum/EthLib.git .ethlib
git -C .ethlib checkout "$(python3 conformance/evm/check_pins.py .)"
python3 conformance/evm/check_pins.py . .ethlib
(cd .ethlib && lake exe cache get && lake build --wfail EthLib Exports && \
  UV_PYTHON_PREFERENCE=only-managed uv sync --frozen --extra test --python 3.12)
export ETHLIB_ARCHIVES=$PWD/.archives
conformance/evm/run.sh .ethlib out certified Osaka,Cancun state_test
conformance/evm/run.sh .ethlib out all Osaka,Cancun state_test
conformance/evm/run.sh .ethlib out all Osaka,Cancun blockchain_test
```

[harvest.py](harvest.py) recomputes the opcode table from `Statement.lean` files of certified runs.
