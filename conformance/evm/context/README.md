# runAt's context against the specification

The conformance and differential jobs ([../README.md](../README.md),
[../differential/README.md](../differential/README.md)) run the EVM model through EthLib's own
transaction and test harnesses. Every published statement, though, runs the bytes through
`SolidCore.Verify.Generic.runAt` ([Verify/Generic/Expected.lean](../../../Verify/Generic/Expected.lean)),
which builds its own message, block, transaction and pre-state
(`messageFromWith` and `preStateFrom` of `SolidCore.Refinement.Target`, the block of
`Statement.blockEnv` in [SolidCore/Refinement/Statement.lean](../../../SolidCore/Refinement/Statement.lean)).
This job checks that environment: each case runs through `runAt` itself and through
ethereum/execution-specs' Osaka `process_message` on the same call, built independently in the
specification's types, and every row must agree on everything `Observable` holds.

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
its call generator over the 28 runtime fixtures of [runtimes.json](../differential/runtimes.json):

- the calls of each runtime, from the caller 0x2000; the first four of each also from every other
  caller (the differential's sender, 0x0, 0x1, 0x0fff, 0x1001 and 2^160 − 1), and also at 0, 100
  and 2300 gas;
- an environment probe: a hand-assembled runtime that returns 38 words (the gas left and the cost of
  `BALANCE` on six accounts and of `SLOAD` first, then the call, transaction and block opcodes,
  `BLOCKHASH` of blocks 0 and 1, balances and code hashes, and the gas left at the end), stores the caller in slot 1 and logs once.
  It runs from every caller with values 0, 1 and 10^18, at 10^7, 10^6, 3000, 2700, 100 and 0 gas,
  with two calldatas: 252 cases.

Each case observes slots 0 to 15, the seeded slots and keccak(caller ‖ k) for k < 8. A first pass
records the slots the reference wrote, and the second pass adds them, so every slot any successful
call writes is observed. [compare.py](compare.py) fails a row whose model run wrote a slot outside
the case's slots, so storage equality on the observed slots is equality of 0x1000's storage.

## Result

At execution-specs `e27f097e` (the commit [differential.toml](../differential/differential.toml)
pins): 20,596 cases, 20,596 equal, 0 unobserved writes, 0 exceptions on either side.

## The transaction's warmth: a measured divergence

`runAt` starts the message with empty accessed sets. A transaction to 0x1000 starts with the
origin, the coinbase (EIP-3651), the target and the precompiles warm, and bumps the origin's nonce.
`--warmth transaction` runs the reference that way, and the job requires it to differ:

- 84 rows differ, every one the environment probe's successful runs (7 callers × 3 values ×
  2 gases × 2 calldatas), in the output only.
- The words that differ are the cold/warm `BALANCE` costs of the caller, 0x1000 and 0x100 and
  the gas left at the end (84 rows each), and those of the coinbase and 0x1 (72; not where the
  caller is that address).
- No case of the 28 runtime fixtures differs: none of them observes the starting warmth.

So the statement's gas is that of a message whose accounts start cold, where a transaction would
charge some accesses as warm; for the fixtures, success, output, logs and storage do not depend
on it. No opcode reads the origin's nonce, so its bump is not observable here.

## Refusing controls

Each control changes one input of the reference only, and the job requires it to differ from the
model:

| Control | Change | Rows that differ |
|---|---|---|
| `value-zero` | the message carries no value | 257 (fixtures' rows among them) |
| `origin` | the origin is not the caller | 84 |
| `balance` | the caller holds one more wei | 84 |
| `no-transfer` | the value is not transferred | 56 |
| `chain-id` | chain id 2 | 84 |
| `block-hash` | block 0's hash is not zero | 84 |

## Running it

```sh
lake build Verify.Generic.Expected
(cd EXECUTION_SPECS && uv sync --frozen --no-dev --python 3.12)
conformance/evm/context/run.sh EXECUTION_SPECS out/context
```

[run.sh](run.sh) checks the execution-specs checkout against the pin, runs both passes, the gate,
the warmth comparison and the six controls, and exits 1 unless the gate is equal on every row and
the warmth comparison and every control differ. The summaries (`gate.json`,
`transaction.json`, `control-*.json`) list differences by field, by label and, for the
probe, by word. The refinement workflow runs it after the Verify build.
