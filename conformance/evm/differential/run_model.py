"""Run the differential's cases through the model: EthLib's compiled transaction function.

    ETHLIB/.venv/bin/python -I run_model.py CASES.jsonl OUT.jsonl

Runs in the virtual environment of an EthLib checkout whose Python bindings are built. For each
case it encodes the pre-state and the block environment exactly as the conformance job encodes a
state test (conformance/evm/fixture_check.py's encode, imported, not copied) and runs the signed
transaction with ethlib.execution.transactions.run at fusaka (Osaka) or dencun (Cancun): the
runTransaction over processMessage with the Nat gas meter that the conformance job tests. It
records the state root, logs hash, gas used and status the run returns, and every account of the
state after it.

A TransactionError with a nonzero code is EthLib's refusal of the transaction ("rejected"); code 0
(EthLib could not read the input) and any other exception are "skipped" with the message, and
compare.py fails the row.
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

from conformance_schema import SchemaError, dump_jsonl  # noqa: E402
from fixture_check import Config, Env, Post, StateTest, encode  # noqa: E402
from fixture_check import PreAccount as FixtureAccount  # noqa: E402

from diff_schema import Case, Observation, PostAccount, Result, Slot, load_cases  # noqa: E402

FORK = {"Osaka": "fusaka", "Cancun": "dencun"}


def state_test(case: Case) -> StateTest:
    """The case as the state test fixture_check.encode reads."""
    b = case.block
    return StateTest(
        config=Config(chainid=hex(b.chain_id)),
        env=Env(currentCoinbase=b.coinbase, currentGasLimit=hex(b.gas_limit),
                currentNumber=hex(b.number), currentTimestamp=hex(b.timestamp),
                currentDifficulty="0x0", currentBaseFee=hex(b.base_fee),
                currentRandom=b.prev_randao, currentExcessBlobGas=hex(b.excess_blob_gas)),
        pre={a.address: FixtureAccount(nonce=hex(a.nonce), balance=a.balance, code=a.code,
                                       storage={s.key: s.value for s in a.storage})
             for a in case.pre},
        post={case.fork: [Post(hash="0x", logs="0x", txbytes=case.tx)]},
    )


def run(case: Case) -> Result:
    from ethlib.errors import TransactionError
    from ethlib.execution import transactions

    head = {"id": case.id, "runtime": case.runtime, "fork": case.fork, "side": "model"}
    chain_id, tx, state, env = encode(state_test(case), case.fork)
    try:
        out = transactions.run(FORK[case.fork], chain_id, tx, state, env)
    except TransactionError as e:
        if e.code == 0:
            return Result(**head, status="skipped", reason=f"EthLib could not read it: {e.message}",
                          observation=None, pcs=[])
        return Result(**head, status="rejected", reason=e.message, observation=None, pcs=[])
    accounts = [PostAccount("0x" + bytes(address).hex(), int(nonce), f"0x{int(balance):x}",
                            "0x" + bytes(code).hex(),
                            [Slot("0x" + bytes(k).rjust(32, b"\0").hex(), f"0x{int(v):x}")
                             for k, v in sorted(storage) if int(v)])
                for address, nonce, balance, code, storage in sorted(out.accounts)]
    seen = Observation(state_root="0x" + bytes(out.state_root).hex(),
                       logs_hash="0x" + bytes(out.logs_hash).hex(), gas_used=int(out.gas_used),
                       succeeded=bool(out.succeeded), accounts=accounts)
    return Result(**head, status="ran", reason="", observation=seen, pcs=[])


def main() -> int:
    try:
        cases = load_cases(sys.argv[1])
    except SchemaError as e:
        print(f"run_model: {e}", file=sys.stderr)
        return 1
    results = []
    for case in cases:
        try:
            results.append(run(case))
        except Exception as e:  # noqa: BLE001 - recorded, and compare.py fails the row.
            results.append(Result(id=case.id, runtime=case.runtime, fork=case.fork, side="model",
                                  status="skipped", reason=f"{type(e).__name__}: {e}",
                                  observation=None, pcs=[]))
    Path(sys.argv[2]).write_text(dump_jsonl(results))
    counts = {s: sum(r.status == s for r in results) for s in ("ran", "rejected", "skipped")}
    print(f"run_model: {len(results)} cases: {counts}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
