# EVM differential

The conformance job ([../README.md](../README.md)) checks the EVM model against the reference
tests where their code uses the certified runtimes' opcodes. This job checks the model on the
certified bytes themselves: it runs each of the 44 distinct certified runtime bytecodes
([runtimes.json](runtimes.json), by the sha256 of their bytes) under thousands of generated calls,
through the model and through an independent implementation of the same specification, and fails
on any call where the two differ.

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

For every call both sides report the state root after the transaction, the Keccak-256 of the RLP
of its logs (a state test's logs hash), the gas used, the receipt's status and every account of
the state after it (address, nonce, balance, code and nonzero storage). [compare.py](compare.py)
compares all five; the roots are the same encoding on both sides, and the full accounts say where
two roots differ.

## The calls

[generate.py](generate.py) builds every call from the seed in
[differential.toml](differential.toml), with the standard library only (Keccak-256, RLP and
secp256k1 signing in [txcodec.py](txcodec.py)), so neither side builds the inputs it is compared
on. Each call is one signed legacy transaction (EIP-155, gas price 10, base fee 7, gas limit
1,000,000) from one funded account to the runtime, deployed with nonce 1 at a fixed address in a
fresh pre-state. For each runtime:

* for every selector the bytes push (each PUSH4 immediate, and a shorter immediate pushed between
  `DUP1` and `EQ`, which is how the dispatcher tests a selector with a leading zero byte): the
  selector with 0 to 5 random argument words; with 1 to 5 random addresses; with one word of each
  of 0, 1, 2, 2^255, 2^256-1, the sender's address and two callees' addresses; with the pairs
  (2^256-1, 1), (2^256-1, 2^256-1), (2^255, 2^255) and (1, 2^256-1); with 1 and with 31 bytes of
  a word; with a nonzero value; and with gas limits of the intrinsic gas (with Osaka's call data
  floor) plus 0, 100 and 2300;
* empty call data, with and without a value and at exactly the intrinsic gas; 3 bytes of call
  data (a selector's first three bytes, and three random bytes); an unknown selector;
* random calls up to 40 distinct calls.

Each call runs on three storages of the runtime's account: a few seeded random slots, no storage,
and slots 0 to 7 holding 2^256-1 minus the slot's number (so a stored counter overflows). Two more
accounts hold code a runtime may call: one reverts, one returns the word 2^256-1.

## Results at EthLib 2cd5d14a

Run on one machine from a clean checkout of this tree: every call agrees.

| fork | rows (runtimes) | calls | agree | disagree | rejected or skipped | calls that succeed |
|---|---:|---:|---:|---:|---:|---:|
| Osaka | 44 / 44 pass | 10470 | 10470 | 0 | 0 | 5930 |
| Cancun | 44 / 44 pass | 10470 | 10470 | 0 | 0 | 5807 |

A row is one runtime at one fork; it passes only when it compared at least `min_calls` (30) calls
and every one agreed. Rows run 120 to 714 calls; 90 calls emit logs. The reference's tracer
records which instructions each call executed: 2243 of the runtimes' 2259 instructions ran, and
every opcode of [../opcodes.json](../opcodes.json) ran at least once.

| runtime (sha256) | bytes | calls per fork | agree (both forks) | succeed (Osaka / Cancun) | instructions run |
|---|---:|---:|---:|---:|---:|
| `048f236f3c69d4b8` | 95 | 279 | 558 | 99 / 96 | 66 / 66 |
| `061d6d4ed739c745` | 42 | 192 | 384 | 156 / 156 | 29 / 29 |
| `0c4f72ed067daa4c` | 75 | 120 | 240 | 39 / 39 | 55 / 55 |
| `0d5f4f05ad1046d8` | 42 | 192 | 384 | 156 / 156 | 29 / 29 |
| `12305e2c671c6306` | 88 | 366 | 732 | 336 / 318 | 53 / 53 |
| `24d2438e4d77b39b` | 68 | 192 | 384 | 15 / 15 | 47 / 47 |
| `2adbc0ada80d1649` | 62 | 279 | 558 | 234 / 234 | 42 / 42 |
| `3d6ced91171c76e6` | 30 | 120 | 240 | 99 / 96 | 22 / 22 |
| `3e0584397584b828` | 50 | 192 | 384 | 150 / 150 | 34 / 34 |
| `4ac6a427e10e54ab` | 36 | 120 | 240 | 75 / 75 | 26 / 26 |
| `4e1b622f82898fc9` | 105 | 279 | 558 | 128 / 128 | 74 / 74 |
| `4ebf12dcd2d28ab9` | 51 | 120 | 240 | 45 / 45 | 37 / 37 |
| `509845d3b18cf635` | 248 | 714 | 1428 | 244 / 244 | 157 / 173 |
| `50a14c5eb77a3401` | 46 | 192 | 384 | 150 / 150 | 31 / 31 |
| `555ff037b981045a` | 62 | 279 | 558 | 234 / 234 | 42 / 42 |
| `6339f5f5d01b6446` | 68 | 279 | 558 | 104 / 104 | 45 / 45 |
| `677b07ea988db2de` | 43 | 120 | 240 | 84 / 81 | 30 / 30 |
| `6822ae3ae80ffd14` | 34 | 120 | 240 | 91 / 90 | 25 / 25 |
| `70da83a00e6865c4` | 59 | 192 | 384 | 159 / 150 | 40 / 40 |
| `7e4fced8401133d8` | 113 | 279 | 558 | 3 / 3 | 79 / 79 |
| `8551df69c843d1b7` | 67 | 366 | 732 | 300 / 282 | 42 / 42 |
| `89ea6db126d6ed42` | 95 | 192 | 384 | 30 / 30 | 70 / 70 |
| `8a21bc207d9dd8be` | 107 | 192 | 384 | 11 / 11 | 77 / 77 |
| `8e232b44be7243ea` | 117 | 366 | 732 | 178 / 178 | 83 / 83 |
| `9da7730d63896837` | 52 | 279 | 558 | 252 / 240 | 33 / 33 |
| `aa9af719f0a17c8f` | 89 | 192 | 384 | 9 / 9 | 64 / 64 |
| `b0c8755e79999914` | 42 | 192 | 384 | 168 / 162 | 28 / 28 |
| `b7b42c594ae1ad7f` | 105 | 366 | 732 | 203 / 203 | 71 / 71 |
| `b9aaaf38441c3c4a` | 53 | 120 | 240 | 3 / 3 | 38 / 38 |
| `be250a1557caec89` | 75 | 120 | 240 | 84 / 78 | 55 / 55 |
| `bf7d17a2e085e1b8` | 91 | 192 | 384 | 50 / 50 | 67 / 67 |
| `ccbca91fa376083a` | 77 | 120 | 240 | 42 / 42 | 33 / 33 |
| `cd14381175c7c3ca` | 87 | 366 | 732 | 336 / 318 | 58 / 58 |
| `d277515bc052183f` | 46 | 192 | 384 | 132 / 132 | 31 / 31 |
| `d48881ad1e104009` | 68 | 120 | 240 | 99 / 93 | 50 / 50 |
| `d9f98d45933bf4da` | 75 | 366 | 732 | 288 / 288 | 49 / 49 |
| `daed21b0c790bb2c` | 83 | 279 | 558 | 123 / 123 | 58 / 58 |
| `dc084a8a1707847b` | 31 | 120 | 240 | 99 / 96 | 22 / 22 |
| `de5ab84c02673267` | 90 | 279 | 558 | 128 / 128 | 64 / 64 |
| `e7b0cb12a8e3598d` | 30 | 120 | 240 | 99 / 96 | 22 / 22 |
| `f10e25b577ba0d47` | 120 | 366 | 732 | 138 / 135 | 83 / 83 |
| `f689833eb749e750` | 94 | 366 | 732 | 299 / 297 | 65 / 65 |
| `fef931c350359875` | 103 | 453 | 906 | 255 / 246 | 66 / 66 |
| `ff5b2dabd7309b6a` | 103 | 120 | 240 | 3 / 3 | 51 / 51 |

## Controls

A run that agrees means something only if a wrong model disagrees. [control.sh](control.sh) runs
the same calls through EthLib with one mutation of [../controls](../controls) applied (and
nothing else changed) and requires [compare.py](compare.py) `--control` to find it: the run
complete, at least one disagreement, each on a field of a call both sides ran (never a rejection
or a skip), and at least one call that still agrees.

| control | change | calls that disagree (Osaka / Cancun) | runtimes |
|---|---|---:|---:|
| [add-overflow.patch](../controls/add-overflow.patch) | ADD one too high when the sum wraps | 205 / 205 | 10 / 10 |
| [sstore-set-price.patch](../controls/sstore-set-price.patch) | setting a zero slot costs 20001 gas | 884 / 884 | 17 / 17 |
| [calldataload-tail.patch](../controls/calldataload-tail.patch) | CALLDATALOAD past the end reads 0 | 411 / 537 | 30 / 41 |

## Gates that fail when they test nothing

Every gate refuses a run that compared nothing, and
[test_differential.py](test_differential.py) shows each refusal: the generator refuses no
runtimes, no fork, a runtime whose bytes do not match its digest, and a minimum below 1; each
runner refuses an empty cases file; [compare.py](compare.py) fails the run on empty input, zero
rows, a result missing, repeated, of the other side or of no case, a run where every call was
skipped, a rejected or skipped call, a row below its minimum, and any disagreement; and
`compare.py --check` reads a written summary back and refuses one with no rows, a row of a
runtime and fork without exactly one verdict, a blank verdict, a lowered minimum, or a pass whose
counts do not add up. Every document (the configuration, the runtimes, the cases, both sides'
results and the summary) is decoded into closed dataclasses ([diff_schema.py](diff_schema.py))
with [../conformance_schema.py](../conformance_schema.py)'s `parse`.

## Running it

```
# EthLib as ../README.md builds it, then the reference:
git clone https://github.com/ethereum/execution-specs .execution-specs
git -C .execution-specs checkout "$(python3 conformance/evm/differential/check_reference.py \
  conformance/evm/differential/differential.toml)"
(cd .execution-specs && UV_PYTHON_PREFERENCE=only-managed uv sync --frozen --no-dev --python 3.12)
conformance/evm/differential/run.sh .ethlib .execution-specs out
python3 -m unittest conformance/evm/differential/test_differential.py
```

## Limits

* One transaction on a fresh pre-state per call: no sequences of calls, no creation (the runtime
  is placed in the state, so no init code runs), legacy transactions only, and two forks.
* Coverage is of instructions, not paths. 16 instructions of one runtime
  (`509845d3b18cf635`, a loop body reached only when slot 1 is at least slot 0 plus a small
  nonzero argument) never ran, so a mutation that only that loop observes would go unseen.
* A mutation shows only where the calls reach it and its effect reaches the state, logs, gas or
  status. A tracer over the reference run found: 12 runtimes execute an ADD that wraps, and 10 of
  them disagree under add-overflow; in the other 2 (`bf7d17a2e085e1b8`, `de5ab84c02673267`)
  every wrapping ADD feeds an overflow check that reverts the same way for the sum and the sum plus
  one, and the remaining 6 runtimes with an ADD never wrap it on these calls. 17 runtimes set a
  zero slot, and all 17 disagree under sstore-set-price (`6822ae3ae80ffd14` has an SSTORE but
  never sets a zero slot). 41 runtimes read call data past its end with a nonzero tail, and all 41
  disagree under calldataload-tail at Cancun; 3 never do (`8551df69c843d1b7`,
  `89ea6db126d6ed42`, `d277515bc052183f`).
* At Osaka a short call pays EIP-7623's call data floor whatever it executes, so a change whose
  only effect is the gas of a short call that reverts either way is invisible there: 11 runtimes
  show calldataload-tail at Cancun but not at Osaka.
* The reference is independent code, but EthLib is written from the same specification, so a
  misreading the two share would agree here; the conformance job's fixtures guard against that.
* The model runs as EthLib's compiled code, as in the conformance job: the kernel unfolds the same
  definitions, and the tests trust Lean's compiler and runtime on top of it. SolidCore's own
  message and pre-state construction (`messageFromWith`, `preStateFrom`) is not exercised.
* The backend theorem's frame interpreter at Cancun is exercised only inside whole transactions.
* The calls are fixed by one seed; another seed gives other calls.
