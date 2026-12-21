# EVM differential

The conformance job ([../README.md](../README.md)) checks the EVM model against the reference
tests whose code uses only the opcodes of [../opcodes.json](../opcodes.json). This job checks
the model on the runtime bytes themselves: it runs each runtime fixture of
[runtimes.json](runtimes.json) under thousands of generated calls, through the model and through an
independent implementation of the same specification, and fails on any call where the two differ.

## The runtimes

[runtimes.json](runtimes.json) lists 30 runtime fixtures, by the sha256 of their bytes: exactly the
runtimes this repository's checked-in Lean files bind, each with every path that binds it. A
runtime is a fixture because its bytes are bound here, whatever the binding file proves about it,
and being one claims nothing about its proof. This job reads no proof: Harvester (`36d2ec99`) and
StrategyVault (`4666ac4c`) of the call-trace model, for instance, have only conditional per-run
proofs ([docs/CALL_TRACE_SLICE1.md](../../../docs/CALL_TRACE_SLICE1.md)).

[inventory.py](inventory.py) reads every file of the repository (outside `tests/`, whose fixtures
quote made-up sources inside strings, and `Certify/Tests/`, whose test modules bind toy and
deliberately malformed runtimes to exercise the certifier) and extracts each runtime literal bound by a name the
repository's Lean files use for one: `runtimeHex` and `bytecodeHex` strings, `runtimeBytes` and
`bytecode` byte lists, `runtimeNat` numbers with their size, `runtime` from `NatCode.ofNat`, and
every `bytecode.hex`. It finds 30 distinct runtimes, in `Certified/**` and in the other Lean
files that bind one (such as [Certified/bank/Final.lean](../../../Certified/bank/Final.lean)'s
`runtimeHex` and `runtimeBytes`). A definition of one of these names whose literal it cannot read
is an error, never an omission.

**Decision: the gated manifest is exactly the runtime fixtures bound in this repository's
checked-in files.** An earlier version also listed 33 runtimes known only from an outside corpus,
by their bytes. No checked-in file in this repository binds them, so they are no longer listed or
tested here; the 11 runtimes that were in both the corpus and the repository keep only their
repository sources. A runtime enters the manifest by being checked in with a file that binds it,
whatever that file proves about it.

`inventory.py REPO runtimes.json` recomputes the inventory from the tree and fails when a runtime
the repository binds is missing from the manifest, when an entry names other paths than the
inventory finds, has no source, has a source that is not a repository file that binds it (a
`"corpus"` source is refused outright), is bound by no repository file at all, or does not hash
to its sha256, and when a runtime is listed twice. `--control` drops each inventory runtime in
turn from a copy of the
manifest and requires the check to refuse every copy. [run.sh](run.sh) runs the check before it
generates a call.

## The two sides

* **Model**: EthLib at the revision [lake-manifest.json](../../../lake-manifest.json) resolves,
  through its Python bindings: [run_model.py](run_model.py) encodes each case as the conformance
  job encodes a state test (it imports [../fixture_check.py](../fixture_check.py)'s `encode`) and
  runs it with `ethlib.execution.transactions.run` at `fusaka` (Osaka) and `dencun` (Cancun):
  `runTransaction` over `processMessage` with the `Nat` gas meter, the function the statements
  name.
* **Reference**: the executable specification, `ethereum/execution-specs` at commit
  `e27f097ec7b3e6e8ee9c2c1873c183e8f7da7a6e` (the commit of the fixtures release
  `tests@v21.0.2` that [../pins.toml](../pins.toml) pins), installed from its own `uv.lock`
  (`uv sync --frozen --no-dev`, Python 3.12). [run_reference.py](run_reference.py) builds each
  pre-state in the specification's Merkle Patricia Trie state and applies the transaction with the
  fork's `process_transaction` (`ethereum.forks.osaka`, `ethereum.forks.cancun`).
  [check_reference.py](check_reference.py) fails when the checkout is at another commit, has
  changes, or runs another Python.

For every call that runs, each side records an observation: the state root after the
transaction, the Keccak-256 of the RLP of its logs (a state test's logs hash), the gas used, the
receipt's status and every account of the state after it (address, nonce, balance, code and
nonzero storage). [compare.py](compare.py) compares all five; the roots are the same encoding on
both sides, and the full accounts say where two roots differ. Every field of an observation is
required ([diff_schema.py](diff_schema.py) gives none a default): a missing, null, blank or
mistyped field is refused when the result is read. A call that did not run (rejected or skipped)
carries a reason and an observation of null, never observation fields, and never agrees: two
rejections fail the row, one rejection is a disagreement.

## The calls

[generate.py](generate.py) builds every call from the seed in
[differential.toml](differential.toml), with the standard library only (Keccak-256, RLP and
secp256k1 signing in [txcodec.py](txcodec.py)), so neither side builds the inputs it is compared
on. Each call is one signed legacy transaction (EIP-155, gas price 10, base fee 7, gas limit
1,000,000) from one funded account to the runtime, deployed with nonce 1 at a fixed address in a
fresh pre-state. For each runtime:

* for every selector the bytes push (each PUSH4 immediate, and a shorter immediate pushed between
  `DUP1` and `EQ`, which is how the dispatcher tests a selector with a leading zero byte): the
  selector with 0 to 5 random argument words; with 1 to 5 random addresses; with 1 to 3 words
  below 256 (arguments of small types); with an ABI-encoded dynamic array of 0, 1, 2 and 5 words;
  with one word of each of 0, 1, 2, 2^255, 2^256-1, the sender's address and two callees'
  addresses; with the pairs (2^256-1, 1), (2^256-1, 2^256-1), (2^255, 2^255) and (1, 2^256-1);
  with 1 and with 31 bytes of a word; with a nonzero value; and with gas limits of the intrinsic
  gas (with Osaka's call data floor) plus 0, 100 and 2300;
* empty call data, with and without a value and at exactly the intrinsic gas; 3 bytes of call
  data (a selector's first three bytes, and three random bytes); an unknown selector;
* random calls up to 40 distinct calls (with random 4-byte prefixes for a runtime that pushes no
  selector).

Each call runs on four storages of the runtime's account: a few seeded random slots, no storage,
slots 0 to 7 holding 2^256-1 minus the slot's number (so a stored counter overflows), and
"owned": slots 0 to 7 holding the sender's address and the sender's entry of a mapping at each of
slots 0 to 7 holding 10^30 (so an owner check or a balance of the sender can pass). Two more
accounts hold code a runtime may call: one reverts, one returns the word 2^256-1.

## Results at EthLib 2cd5d14a

Run by the workflow on a GitHub-hosted runner from a clean checkout of this tree: every call
agrees.

| fork | rows (runtimes) | calls | agree | disagree | rejected or skipped | calls that succeed |
|---|---:|---:|---:|---:|---:|---:|
| Osaka | 30 / 30 pass | 18848 | 18848 | 0 | 0 | 7288 |
| Cancun | 30 / 30 pass | 18848 | 18848 | 0 | 0 | 7222 |

A row is one runtime at one fork, 60 rows in all; a row passes only when it compared at least
`min_calls` (30) calls and every one agreed. Rows run 160 to 2184 calls; 466 calls of the 28
runtimes other than OwnableCtor's two emit logs (the OwnableCtor runtimes' calls were not
counted). The reference's tracer records which instructions each call executed: 3331 of the
runtimes' 4166 instructions ran, and every opcode of [../opcodes.json](../opcodes.json) but
`PUSH8` ran at least once (`PUSH8` was in the runtimes of the corpus that are no longer tested).

| runtime (sha256) | bytes | calls per fork | agree (both forks) | succeed (Osaka / Cancun) | instructions run |
|---|---:|---:|---:|---:|---:|
| `0d5f4f05ad1046d8` | 42 | 312 | 624 | 264 / 264 | 29 / 29 |
| `24d2438e4d77b39b` | 68 | 312 | 624 | 44 / 44 | 47 / 47 |
| `2adbc0ada80d1649` | 62 | 456 | 912 | 396 / 396 | 42 / 42 |
| `31f5c33cf15e660c` | 1200 | 2184 | 4368 | 1109 / 1069 | 476 / 684 |
| `36d2ec99dc1a60af` | 478 | 1464 | 2928 | 536 / 532 | 155 / 261 |
| `42ecdc71b09d3392` | 186 | 456 | 912 | 24 / 24 | 134 / 134 |
| `43bd25ba9b579f06` | 168 | 744 | 1488 | 270 / 266 | 92 / 106 |
| `45b59ba1054b5b36` | 103 | 312 | 624 | 12 / 12 | 74 / 74 |
| `4666ac4cf5afe6df` | 330 | 1320 | 2640 | 480 / 480 | 144 / 230 |
| `4ac6a427e10e54ab` | 36 | 168 | 336 | 116 / 116 | 26 / 26 |
| `4ebf12dcd2d28ab9` | 51 | 168 | 336 | 72 / 72 | 37 / 37 |
| `509845d3b18cf635` | 248 | 1176 | 2352 | 435 / 435 | 157 / 173 |
| `54fc908d64d9873d` | 103 | 312 | 624 | 44 / 44 | 64 / 74 |
| `57d81566f328461c` | 3 | 160 | 320 | 156 / 156 | 3 / 3 |
| `5ad38c8bca24e0ca` | 130 | 312 | 624 | 72 / 72 | 41 / 63 |
| `61663d362a98e5e0` | 92 | 456 | 912 | 412 / 404 | 41 / 41 |
| `7913fabebc485079` | 225 | 312 | 624 | 4 / 4 | 82 / 115 |
| `7d6dcddfebfc519f` | 230 | 1032 | 2064 | 358 / 354 | 137 / 137 |
| `7e4fced8401133d8` | 113 | 456 | 912 | 4 / 4 | 79 / 79 |
| `83ee403925f2dbc4` | 634 | 456 | 912 | 12 / 12 | 238 / 363 |
| `8a21bc207d9dd8be` | 107 | 312 | 624 | 37 / 37 | 77 / 77 |
| `8d899f9ae46a7854` | 220 | 600 | 1200 | 232 / 232 | 118 / 154 |
| `aa9af719f0a17c8f` | 89 | 312 | 624 | 34 / 34 | 64 / 64 |
| `bff0578068ce4ab4` | 454 | 744 | 1488 | 213 / 209 | 209 / 266 |
| `d2077d9c7b301490` | 68 | 456 | 912 | 396 / 396 | 46 / 46 |
| `d74a847b897f855f` | 496 | 1320 | 2640 | 446 / 446 | 245 / 294 |
| `daed21b0c790bb2c` | 83 | 456 | 912 | 217 / 217 | 58 / 58 |
| `dc9b316028e6184a` | 685 | 1320 | 2640 | 383 / 383 | 348 / 421 |
| `f689833eb749e750` | 94 | 600 | 1200 | 510 / 508 | 65 / 65 |
| `fb46926419d6c8a6` | 3 | 160 | 320 | 0 / 0 | 3 / 3 |

## Controls

A run that agrees means something only if a wrong model disagrees. [control.sh](control.sh) runs
the same calls through EthLib with one mutation of [../controls](../controls) applied (and
nothing else changed) and requires [compare.py](compare.py) `--control` to find it: the run
complete, at least one disagreement, each on a field of a call both sides ran (never a rejection
or a skip), and at least one call that still agrees.

| control | change | calls that disagree (Osaka / Cancun) | runtimes |
|---|---|---:|---:|
| [add-overflow.patch](../controls/add-overflow.patch) | ADD one too high when the sum wraps | 177 / 177 | 10 / 10 |
| [sstore-set-price.patch](../controls/sstore-set-price.patch) | setting a zero slot costs 20001 gas | 599 / 599 | 13 / 13 |
| [calldataload-tail.patch](../controls/calldataload-tail.patch) | CALLDATALOAD past the end reads 0 | 568 / 660 | 20 / 27 |

## Gates that fail when they test nothing

Every gate refuses a run that compared nothing, and
[test_differential.py](test_differential.py) shows each refusal: the generator refuses no
runtimes, a runtime with no source, no fork, a runtime whose bytes do not match its digest, and a
minimum below 1; each runner refuses an empty cases file; a result is refused when a field of its
observation is missing, null, blank or mistyped, when a call that ran has no observation, and
when a call that did not run carries one; [compare.py](compare.py) fails the run on empty input,
zero rows, a result missing, repeated, of the other side or of no case, a run where every call
was skipped, a rejected or skipped call, a row below its minimum, and any disagreement, and never
counts a pair that did not run as agreeing; `compare.py --check` reads a written summary back
and refuses one with no rows, a row of a runtime and fork without exactly one verdict, a blank
verdict, a lowered minimum, or a pass whose counts do not add up; `inventory.py` refuses a
manifest missing any runtime the repository binds, a `"corpus"` source and an entry no
repository file binds; and the memory recorder and gate refuse each case below. Every document
(the configuration, the
runtimes, the cases, both sides' results and the summary) is decoded into closed dataclasses
([diff_schema.py](diff_schema.py)) with [../conformance_schema.py](../conformance_schema.py)'s
`parse`.

## Running it

```
# EthLib as ../README.md builds it, then the reference:
git clone https://github.com/ethereum/execution-specs .execution-specs
git -C .execution-specs checkout "$(python3 conformance/evm/differential/check_reference.py \
  conformance/evm/differential/differential.toml)"
(cd .execution-specs && UV_PYTHON_PREFERENCE=only-managed uv sync --frozen --no-dev --python 3.12)
python3 conformance/evm/differential/inventory.py . conformance/evm/differential/runtimes.json
conformance/evm/differential/run.sh .ethlib .execution-specs out
python3 -m unittest conformance/evm/differential/test_differential.py
```

## Memory

Every heavy step (the EthLib build, the reference install, the differential, and each mutant
rebuild and control) runs through [scoped.sh](scoped.sh): a transient systemd scope with
`MemoryMax`, `MemoryHigh` (1G under the cap, where the kernel reclaims page cache, so the peak,
which counts page cache, keeps headroom: without it the EthLib build's peak sat exactly on its cap)
and `MemorySwapMax=0`, in which [mem_step.py](mem_step.py) reads its own cgroup (v2) and refuses
to start unless `memory.max` is a finite integer, `memory.high` is finite and below it,
`memory.swap.max` is 0 and
`/proc/meminfo`'s `SwapTotal` is 0 (an unreadable value is a refusal). It then runs the step and
records `memory.peak` and `memory.events` (`oom`, `oom_kill`), one JSON record per step, and
fails on a failed command, any OOM event (the cap was hit, with or without a kill) or an
unreadable value. [mem_gate.py](mem_gate.py) loads
every record and fails when an expected step has none, the set is empty, a cap is unbounded or
above `MemTotal`, a `memory.high` is not below its cap, swap is not 0, `oom` or `oom_kill` is above 0, or a peak is above its cap. The workflow
turns swap off before anything else, runs the EthLib build with a 7G cap and every other heavy step
with a 6G cap, each with `MemoryHigh` 1G lower (measured cold on 4 CPUs with a 7G cap, the build
peaked at 7516192768 without it and 6446518272 with a 6G high) (it fits the 8 GB
GitHub-hosted runner, and each step runs one process at a time: the runners are single
processes and Lake builds with the runner's few cores), uploads the records, and ends with the
gate; it also records the runner's MemTotal and SwapTotal ([runner_memory.py](runner_memory.py)).
On a GitHub-hosted runner, the largest peaks were 6.38 GB (the EthLib build, under its 7G cap),
1.33 GB (the differential) and 1.21 GB (a mutant rebuild), with no OOM event.

## Limits

* One transaction on a fresh pre-state per call: no sequences of calls (so no approval followed
  by a transfer), no creation (the runtime is placed in the state, so no init code runs), legacy
  transactions only, and two forks.
* Only the 30 runtime fixtures this repository's files bind are tested: the 33 runtimes of the
  outside corpus that no checked-in file binds are not (see the decision above). Agreement here
  is a property of the model on these bytes; it certifies none of the runtimes.
* Coverage is of instructions, not paths: 835 of 4166 instructions never ran. Most are revert
  paths behind conditions no single call meets (an error string, an allowance, a loop bound).
  The runtimes with the most unrun code are `31f5c33cf15e660c` (476 / 684), `83ee403925f2dbc4`
  (238 / 363) and `36d2ec99dc1a60af` (155 / 261); the table has every runtime's count. A
  mutation that only unrun code observes would go unseen.
* A mutation shows only where the calls reach it and its effect reaches the state, logs, gas or
  status. A tracer over the reference run of the 28 runtimes other than OwnableCtor's two found:
  11 runtimes execute an ADD that wraps, and 10 of them disagree under add-overflow; in
  `83ee403925f2dbc4` the wrapped sum plus one never changed the outcome of a call, and 4 more
  runtimes that execute an ADD (`31f5c33cf15e660c`, `54fc908d64d9873d`, `8a21bc207d9dd8be`,
  `8d899f9ae46a7854`) never wrap it on these calls. All 13 runtimes that execute an SSTORE set a
  zero slot, and all 13 disagree under sstore-set-price. 26 runtimes read call data past its end
  with a nonzero tail, and all 26 disagree under calldataload-tail at Cancun; `8d899f9ae46a7854`
  never does. The two OwnableCtor runtimes were not traced: `7d6dcddfebfc519f` disagrees under
  calldataload-tail at both forks and under neither other control, and `57d81566f328461c`
  (`PUSH0 PUSH0 RETURN`) disagrees under none.
* At Osaka a short call pays EIP-7623's call data floor whatever it executes, so a change whose
  only effect is the gas of a short call that reverts either way is invisible there: 7 runtimes
  show calldataload-tail at Cancun but not at Osaka.
* The reference is independent code, but EthLib is written from the same specification, so a
  misreading the two share would agree here; the conformance job's fixtures guard against that.
* The model runs as EthLib's compiled code, as in the conformance job: the kernel unfolds the same
  definitions, and the tests trust Lean's compiler and runtime on top of it. SolidCore's own
  message and pre-state construction (`messageFromWith`, `preStateFrom`) is not exercised.
* The backend theorem's frame interpreter at Cancun is exercised only inside whole transactions.
* The calls are fixed by one seed; another seed gives other calls.
