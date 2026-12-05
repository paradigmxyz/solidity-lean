# runAt's context against the specification

The conformance and differential jobs ([../README.md](../README.md),
[../differential/README.md](../differential/README.md)) run the EVM model through EthLib's own
transaction and test harnesses. The generic statements of `SolidCore.Verify.Generic`, though,
run the bytes through `SolidCore.Verify.Generic.runAt` ([Verify/Generic/Expected.lean](../../../Verify/Generic/Expected.lean)),
which builds its own message, block, transaction and pre-state
(`messageFromWith` and `preStateFrom` of `SolidCore.Refinement.Target`, the block of
`Statement.blockEnv` in [SolidCore/Refinement/Statement.lean](../../../SolidCore/Refinement/Statement.lean)).
This job checks that environment: each case runs through `runAt` itself and through
ethereum/execution-specs' Osaka `process_message` on the same call, built independently in the
specification's types, and every row must agree on everything `Observable` holds. Statements
stated outside `Verify.Generic` are not covered by this job.

## The stated environment

[run_reference.py](run_reference.py) writes these values again from the statement's definitions;
it imports nothing from the model.

| Part | Value |
|---|---|
| Block | chain id 1, number 1, timestamp 1, gas limit 30,000,000, coinbase 0x0, base fee 0, prevrandao 0, excess blob gas 0, parent beacon root 0, no block hashes |
| Transaction | origin = the caller, gas price 0, no blob hashes, no access list |
| Code account 0x1000 | nonce 1, balance 0, the runtime as code, the call's storage |
| Caller | nonce 0, empty code, balance exactly the call value |
| Message | caller to 0x1000, depth 0, the call's value transferred, precompiles enabled, not static, the case's gas |
| Accessed sets | empty (`Substate.empty`) |

The block lists no hashes. The specification indexes the last one for `BLOCKHASH(0)` at block
1 (and would raise), where the model reads 0 for a missing hash, so the reference lists block 0's
hash as the zero word: the value the model reads.

## The cases

[generate.py](generate.py) draws from the differential's seed (`{seed}:context:{sha}`) and reuses
its call generator over the 30 runtime fixtures of [runtimes.json](../differential/runtimes.json):

- the differential's calls of each runtime on each of its storages. The first four calls of each
  runtime run from all seven callers (0x2000, the differential's sender, 0x0, 0x1, 0x0fff, 0x1001
  and 2^160 − 1); each later case takes the next caller in that list, cycling by the case's index.
  A low-gas call of the differential (its intrinsic gas plus 0, 100 or 2300) starts the message
  with that 0, 100 or 2300 gas, every other call with 10^6;
- an environment probe: a hand-assembled runtime that returns 38 words (the gas left and the cost of
  `BALANCE` on six accounts and of `SLOAD` first, then the call, transaction and block opcodes,
  `BLOCKHASH` of blocks 0 and 1, balances and code hashes, and the gas left at the end), stores the caller in slot 1 and logs once.
  It runs from every caller with values 0, 1 and 10^18, at 10^7, 10^6, 3000, 2700, 100 and 0 gas,
  with two calldatas: 252 cases.

Each case observes slots 0 to 15, the seeded slots and keccak(caller ‖ k) for k < 8. A first pass
records the slots the reference wrote, and the second pass adds them, so every slot any successful
call writes is observed. [compare.py](compare.py) fails a row whose model run wrote a slot outside
the case's slots, so storage equality on the observed slots is equality of 0x1000's storage.

## Complete observations

An EVM error (a revert, running out of gas, an invalid opcode) is an observation with success
false. A harness error is not: the probe exits 1 if `runAt` gives `none` for any case, and
run_reference.py exits 1 if the reference raises on any case, after writing every row with a null
result and the exception. compare.py fails a row that is not a complete observation on either
side (a result with a boolean success, hex output, well-formed logs, storage at exactly the case's
slots, and the list of written slots), whatever it expects, and fails an empty case file. Hex is
strict (`0x` and hex digits only, whole bytes for output and log data), every storage key and
value, log topic and written slot is below 2^256, and a successful environment-probe run must
return exactly its 38 words. So no gate row and no control passes on a missing or malformed
observation, and a missing probe word never counts as a changed one. test_compare.py holds a
refusing test for each of these, and the job runs it first.

## Result

At execution-specs `e27f097e` (the commit [differential.toml](../differential/differential.toml)
pins): 21,980 cases, 21,980 equal, 0 incomplete, 0 unobserved writes. The probe gave an
observation for every case and the reference raised on none.

## The transaction's warm set: a measured divergence

`runAt` starts the message with empty accessed sets. A transaction to 0x1000 starts with the
origin, the coinbase (EIP-3651), the target and the precompiles warm. `--warmth transaction`
changes only that warm set on the reference side (the sender's nonce bump, the other difference
from a transaction, is the caller-nonce control below), and the job requires the cold/warm costs
of the caller and of 0x1000 to differ:

- 84 rows differ, every one the environment probe's successful runs (7 callers × 3 values ×
  2 gases × 2 calldatas), in the output only.
- The words that differ are the cold/warm `BALANCE` costs of the caller, 0x1000 and 0x100 and
  the gas left at the end (84 rows each), and those of the coinbase and 0x1 (72; not where the
  caller is that address).
- No case of the 30 runtime fixtures differs: none of them observes the starting warmth.

So the statement's gas is that of a message whose accounts start cold, where a transaction would
charge some accesses as warm; for the fixtures, success, output, logs and storage do not depend
on it.

The nonce bump is observable: an account with nonce 0, no balance and no code is empty, so
`EXTCODEHASH(CALLER)` reads 0, and with nonce 1 it reads the empty code's hash. `runAt`'s caller
has nonce 0, as a message's caller that is not a transaction's sender may; the caller-nonce
control measures the difference.

## Refusing controls

Each control changes one input of the reference only, and the job requires it to differ from the
model in the environment word that input reaches (`compare.py --require`), in a probe row where
both sides succeeded:

| Control | Change | Required word | Rows that differ |
|---|---|---|---|
| `value-zero` | the message carries no value | `callvalue` | 277 (fixtures' rows among them) |
| `origin` | the origin is not the caller | `origin` | 84 |
| `balance` | the caller holds one more wei | `balance:caller` | 84 |
| `no-transfer` | the value is not transferred | `selfbalance` | 56 |
| `chain-id` | chain id 2 | `chainid` | 84 |
| `block-hash` | block 0's hash is not zero | `blockhash:0` | 84 |
| `caller-nonce` | the caller has nonce 1 | `extcodehash:caller` | 84, the probe's only; no fixture row |

## Running it

```sh
lake build Verify.Generic.Expected
(cd EXECUTION_SPECS && uv sync --frozen --no-dev --python 3.12)
conformance/evm/context/run.sh EXECUTION_SPECS out/context
```

[run.sh](run.sh) checks the execution-specs checkout against the pin, runs both passes, the gate,
the warmth comparison and the seven controls, and exits 1 if any case lacks a complete
observation, and unless the gate is equal on every row and the warmth comparison and every
control differ at their required words. The summaries (`gate.json`,
`transaction.json`, `control-*.json`) list differences by field, by label and, for the
probe, by word. The refinement workflow runs it after the Verify build, with uv 0.13.6 from its
release archive, checked against its sha256.
