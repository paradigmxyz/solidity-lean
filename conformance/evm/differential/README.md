# EVM differential

The conformance job ([../README.md](../README.md)) checks the EVM model against the reference
tests where their code uses the certified runtimes' opcodes. This job checks the model on the
certified bytes themselves: it runs each runtime of [runtimes.json](runtimes.json) under
thousands of generated calls, through the model and through an independent implementation of the
same specification, and fails on any call where the two differ.

## The runtimes

[runtimes.json](runtimes.json) lists 59 runtime bytecodes, by the sha256 of their bytes, each with
its sources:

* **the repository's**: [inventory.py](inventory.py) reads every file of the repository (outside
  `tests/`, whose fixtures quote made-up sources inside strings) and extracts each runtime
  literal bound by a name the certification files use for one: `runtimeHex` and `bytecodeHex`
  strings, `runtimeBytes` and `bytecode` byte lists, `runtimeNat` numbers with their size,
  `runtime` from `NatCode.ofNat`, and every `bytecode.hex`. It finds 26 distinct runtimes, in
  `Certified/**` and in the other Lean files that bind one (such as
  [Certified/bank/Final.lean](../../../Certified/bank/Final.lean)'s `runtimeHex` and
  `runtimeBytes`); each entry lists every path that binds it. A definition of one of these names
  whose literal it cannot read is an error, never an omission.
* **the certified corpus** (`"corpus"`): the 44 distinct runtimes of the certified corpus. 11 of
  them are also bound in the repository; the other 33 are known here by their bytes only.

`inventory.py REPO runtimes.json` recomputes the inventory from the tree and fails when a runtime
the repository binds is missing from the manifest, when an entry names other paths than the
inventory finds, has no source or an unknown one, or does not hash to its sha256, and when a
runtime is listed twice. `--control` drops each inventory runtime in turn from a copy of the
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

Run on one machine from a clean checkout of this tree: every call agrees.

| fork | rows (runtimes) | calls | agree | disagree | rejected or skipped | calls that succeed |
|---|---:|---:|---:|---:|---:|---:|
| Osaka | 59 / 59 pass | 26896 | 26896 | 0 | 0 | 13754 |
| Cancun | 59 / 59 pass | 26896 | 26896 | 0 | 0 | 13533 |

A row is one runtime at one fork; it passes only when it compared at least `min_calls` (30) calls
and every one agreed. Rows run 160 to 2184 calls; 626 calls emit logs. The reference's tracer
records which instructions each call executed: 4454 of the runtimes' 5097 instructions ran, and
every opcode of [../opcodes.json](../opcodes.json) ran at least once. In the table, source is
repo (bound in the repository only), corpus (the certified corpus only) or both.

| runtime (sha256) | source | bytes | calls per fork | agree (both forks) | succeed (Osaka / Cancun) | instructions run |
|---|---|---:|---:|---:|---:|---:|
| `048f236f3c69d4b8` | corpus | 95 | 456 | 912 | 160 / 156 | 66 / 66 |
| `061d6d4ed739c745` | corpus | 42 | 312 | 624 | 264 / 264 | 29 / 29 |
| `0c4f72ed067daa4c` | corpus | 75 | 168 | 336 | 72 / 72 | 55 / 55 |
| `0d5f4f05ad1046d8` | both | 42 | 312 | 624 | 264 / 264 | 29 / 29 |
| `12305e2c671c6306` | corpus | 88 | 600 | 1200 | 560 / 536 | 53 / 53 |
| `24d2438e4d77b39b` | both | 68 | 312 | 624 | 44 / 44 | 47 / 47 |
| `2adbc0ada80d1649` | both | 62 | 456 | 912 | 396 / 396 | 42 / 42 |
| `31f5c33cf15e660c` | repo | 1200 | 2184 | 4368 | 1109 / 1069 | 476 / 684 |
| `3d6ced91171c76e6` | corpus | 30 | 168 | 336 | 140 / 136 | 22 / 22 |
| `3e0584397584b828` | corpus | 50 | 312 | 624 | 256 / 256 | 34 / 34 |
| `42ecdc71b09d3392` | repo | 186 | 456 | 912 | 24 / 24 | 134 / 134 |
| `43bd25ba9b579f06` | repo | 168 | 744 | 1488 | 270 / 266 | 92 / 106 |
| `45b59ba1054b5b36` | repo | 103 | 312 | 624 | 12 / 12 | 74 / 74 |
| `4ac6a427e10e54ab` | both | 36 | 168 | 336 | 116 / 116 | 26 / 26 |
| `4e1b622f82898fc9` | corpus | 105 | 456 | 912 | 228 / 228 | 74 / 74 |
| `4ebf12dcd2d28ab9` | both | 51 | 168 | 336 | 72 / 72 | 37 / 37 |
| `509845d3b18cf635` | both | 248 | 1176 | 2352 | 435 / 435 | 157 / 173 |
| `50a14c5eb77a3401` | corpus | 46 | 312 | 624 | 256 / 256 | 31 / 31 |
| `54fc908d64d9873d` | repo | 103 | 312 | 624 | 44 / 44 | 64 / 74 |
| `555ff037b981045a` | corpus | 62 | 456 | 912 | 396 / 396 | 42 / 42 |
| `5ad38c8bca24e0ca` | repo | 130 | 312 | 624 | 72 / 72 | 41 / 63 |
| `61663d362a98e5e0` | repo | 92 | 456 | 912 | 412 / 404 | 41 / 41 |
| `6339f5f5d01b6446` | corpus | 68 | 456 | 912 | 198 / 198 | 45 / 45 |
| `677b07ea988db2de` | corpus | 43 | 168 | 336 | 128 / 124 | 30 / 30 |
| `6822ae3ae80ffd14` | corpus | 34 | 168 | 336 | 129 / 128 | 25 / 25 |
| `70da83a00e6865c4` | corpus | 59 | 312 | 624 | 268 / 256 | 40 / 40 |
| `7913fabebc485079` | repo | 225 | 312 | 624 | 4 / 4 | 82 / 115 |
| `7e4fced8401133d8` | both | 113 | 456 | 912 | 4 / 4 | 79 / 79 |
| `83ee403925f2dbc4` | repo | 634 | 456 | 912 | 12 / 12 | 238 / 363 |
| `8551df69c843d1b7` | corpus | 67 | 600 | 1200 | 512 / 488 | 42 / 42 |
| `89ea6db126d6ed42` | corpus | 95 | 312 | 624 | 96 / 96 | 70 / 70 |
| `8a21bc207d9dd8be` | both | 107 | 312 | 624 | 37 / 37 | 77 / 77 |
| `8d899f9ae46a7854` | repo | 220 | 600 | 1200 | 232 / 232 | 118 / 154 |
| `8e232b44be7243ea` | corpus | 117 | 600 | 1200 | 324 / 324 | 83 / 83 |
| `9da7730d63896837` | corpus | 52 | 456 | 912 | 420 / 404 | 33 / 33 |
| `aa9af719f0a17c8f` | both | 89 | 312 | 624 | 34 / 34 | 64 / 64 |
| `b0c8755e79999914` | corpus | 42 | 312 | 624 | 280 / 272 | 28 / 28 |
| `b7b42c594ae1ad7f` | corpus | 105 | 600 | 1200 | 351 / 351 | 71 / 71 |
| `b9aaaf38441c3c4a` | corpus | 53 | 168 | 336 | 4 / 4 | 38 / 38 |
| `be250a1557caec89` | corpus | 75 | 168 | 336 | 128 / 120 | 55 / 55 |
| `bf7d17a2e085e1b8` | corpus | 91 | 312 | 624 | 96 / 96 | 67 / 67 |
| `bff0578068ce4ab4` | repo | 454 | 744 | 1488 | 213 / 209 | 209 / 266 |
| `ccbca91fa376083a` | corpus | 77 | 168 | 336 | 72 / 72 | 33 / 33 |
| `cd14381175c7c3ca` | corpus | 87 | 600 | 1200 | 560 / 536 | 58 / 58 |
| `d2077d9c7b301490` | repo | 68 | 456 | 912 | 396 / 396 | 46 / 46 |
| `d277515bc052183f` | corpus | 46 | 312 | 624 | 233 / 232 | 31 / 31 |
| `d48881ad1e104009` | corpus | 68 | 168 | 336 | 140 / 132 | 50 / 50 |
| `d74a847b897f855f` | repo | 496 | 1320 | 2640 | 446 / 446 | 245 / 294 |
| `d9f98d45933bf4da` | corpus | 75 | 600 | 1200 | 497 / 496 | 49 / 49 |
| `daed21b0c790bb2c` | both | 83 | 456 | 912 | 217 / 217 | 58 / 58 |
| `dc084a8a1707847b` | corpus | 31 | 168 | 336 | 140 / 136 | 22 / 22 |
| `dc9b316028e6184a` | repo | 685 | 1320 | 2640 | 383 / 383 | 348 / 421 |
| `de5ab84c02673267` | corpus | 90 | 456 | 912 | 228 / 228 | 64 / 64 |
| `e7b0cb12a8e3598d` | corpus | 30 | 168 | 336 | 140 / 136 | 22 / 22 |
| `f10e25b577ba0d47` | corpus | 120 | 600 | 1200 | 268 / 264 | 83 / 83 |
| `f689833eb749e750` | both | 94 | 600 | 1200 | 510 / 508 | 65 / 65 |
| `fb46926419d6c8a6` | repo | 3 | 160 | 320 | 0 / 0 | 3 / 3 |
| `fef931c350359875` | corpus | 103 | 744 | 1488 | 444 / 432 | 66 / 66 |
| `ff5b2dabd7309b6a` | corpus | 103 | 168 | 336 | 8 / 8 | 51 / 51 |

## Controls

A run that agrees means something only if a wrong model disagrees. [control.sh](control.sh) runs
the same calls through EthLib with one mutation of [../controls](../controls) applied (and
nothing else changed) and requires [compare.py](compare.py) `--control` to find it: the run
complete, at least one disagreement, each on a field of a call both sides ran (never a rejection
or a skip), and at least one call that still agrees.

| control | change | calls that disagree (Osaka / Cancun) | runtimes |
|---|---|---:|---:|
| [add-overflow.patch](../controls/add-overflow.patch) | ADD one too high when the sum wraps | 354 / 354 | 15 / 15 |
| [sstore-set-price.patch](../controls/sstore-set-price.patch) | setting a zero slot costs 20001 gas | 1479 / 1479 | 23 / 23 |
| [calldataload-tail.patch](../controls/calldataload-tail.patch) | CALLDATALOAD past the end reads 0 | 820 / 984 | 41 / 54 |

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
verdict, a lowered minimum, or a pass whose counts do not add up; and `inventory.py` refuses a
manifest missing any runtime the repository binds. Every document (the configuration, the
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

The workflow also turns swap off and records the runner's MemTotal and SwapTotal and its
cgroup's memory.max, memory.swap.max and memory.peak at the end
([runner_memory.py](runner_memory.py)), in the uploaded reports.

## Limits

* One transaction on a fresh pre-state per call: no sequences of calls (so no approval followed
  by a transfer), no creation (the runtime is placed in the state, so no init code runs), legacy
  transactions only, and two forks.
* Coverage is of instructions, not paths: 643 of 5097 instructions never ran. Most are revert
  paths behind conditions no single call meets (an error string, an allowance, a loop bound).
  The runtimes with the most unrun code are `83ee403925f2dbc4` (238 / 363), `31f5c33cf15e660c`
  (476 / 684) and `dc9b316028e6184a` (348 / 421); the table has every runtime's count. A
  mutation that only unrun code observes would go unseen.
* A mutation shows only where the calls reach it and its effect reaches the state, logs, gas or
  status. A tracer over the reference run found: 18 runtimes execute an ADD that wraps, and 15 of
  them disagree under add-overflow; in the other 3 (`83ee403925f2dbc4`, `bf7d17a2e085e1b8`,
  `de5ab84c02673267`) the wrapped sum plus one never changed the outcome of a call, and 9 more
  runtimes with an ADD never wrap it on these calls. 23 runtimes set a zero slot, and all 23
  disagree under sstore-set-price (`6822ae3ae80ffd14` has an SSTORE but never sets a zero slot).
  54 runtimes read call data past its end with a nonzero tail, and all 54 disagree under
  calldataload-tail at Cancun; 4 never do (`8551df69c843d1b7`, `89ea6db126d6ed42`,
  `8d899f9ae46a7854`, `d277515bc052183f`).
* At Osaka a short call pays EIP-7623's call data floor whatever it executes, so a change whose
  only effect is the gas of a short call that reverts either way is invisible there: 13 runtimes
  show calldataload-tail at Cancun but not at Osaka.
* The corpus runtimes that are not in the repository are checked here by their bytes, not
  against a checked-in certificate.
* The reference is independent code, but EthLib is written from the same specification, so a
  misreading the two share would agree here; the conformance job's fixtures guard against that.
* The model runs as EthLib's compiled code, as in the conformance job: the kernel unfolds the same
  definitions, and the tests trust Lean's compiler and runtime on top of it. SolidCore's own
  message and pre-state construction (`messageFromWith`, `preStateFrom`) is not exercised.
* The backend theorem's frame interpreter at Cancun is exercised only inside whole transactions.
* The calls are fixed by one seed; another seed gives other calls.
