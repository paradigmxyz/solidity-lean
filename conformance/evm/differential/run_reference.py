"""Run the differential's cases through the reference: ethereum/execution-specs' Python package.

    EXECUTION_SPECS/.venv/bin/python -I run_reference.py CASES.jsonl OUT.jsonl

Runs in the virtual environment of an execution-specs checkout at the commit differential.toml
pins (uv sync --frozen --no-dev). For each case it builds the pre-state in the specification's
own Merkle Patricia Trie state (ethereum.state_mpt.State), decodes the signed transaction, and
applies it with the fork's process_transaction (ethereum.forks.osaka or ethereum.forks.cancun),
the function the specification's block processing calls for each transaction. It records the
state root after the transaction (State.compute_state_root of the block's diff), the Keccak-256
of the RLP of its logs (a state test's logs hash), the gas the block used, the receipt's status,
and every account of the state after it. A tracer (ethereum.trace) records which instructions of
the runtime the call executed, for compare.py's coverage report.

A transaction the specification refuses (InvalidTransaction or InvalidBlock) is "rejected" with
the exception's class; any other exception is "skipped" with its message, and compare.py fails
the row.
"""

import importlib
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

from conformance_schema import SchemaError, dump_jsonl  # noqa: E402
from ethereum.crypto.hash import Hash32, keccak256  # noqa: E402
from ethereum.exceptions import InvalidBlock, InvalidTransaction  # noqa: E402
from ethereum.merkle_patricia_trie import trie_get  # noqa: E402
from ethereum.state import Account  # noqa: E402
from ethereum.state_mpt import (  # noqa: E402
    State,
    apply_changes_to_state,
    set_account,
    set_storage,
    store_code,
)
from ethereum.trace import OpStart, set_evm_trace  # noqa: E402
from ethereum_rlp import rlp  # noqa: E402
from ethereum_types.bytes import Bytes, Bytes20, Bytes32  # noqa: E402
from ethereum_types.numeric import U64, U256, Uint  # noqa: E402

from diff_schema import Case, Observation, PostAccount, Result, Slot, load_cases  # noqa: E402

PACKAGE = {"Osaka": "ethereum.forks.osaka", "Cancun": "ethereum.forks.cancun"}


class Coverage:
    """A tracer that records the offsets of the instructions run at one address."""

    def __init__(self) -> None:
        self.address = b""
        self.pcs: dict[int, None] = {}

    def __call__(self, evm, event) -> None:
        if isinstance(event, OpStart) and bytes(evm.message.code_address) == self.address:
            self.pcs.setdefault(int(evm.pc))


TRACE = Coverage()


def hexbytes(value: str) -> bytes:
    return bytes.fromhex(value.removeprefix("0x"))


def accounts_of(state: State) -> list[PostAccount]:
    """Every account of the state, with its code and its nonzero storage, sorted by address."""
    found = []
    for address, account in sorted(state._main_trie._data.items()):
        trie = state._storage_tries.get(address)
        slots = sorted((bytes(k), int(v)) for k, v in (trie._data.items() if trie else ()) if v)
        found.append(PostAccount("0x" + bytes(address).hex(), int(account.nonce),
                                 f"0x{int(account.balance):x}",
                                 "0x" + bytes(state.get_code(account.code_hash)).hex(),
                                 [Slot("0x" + k.hex(), f"0x{v:x}") for k, v in slots]))
    return found


def run(case: Case) -> Result:
    fork = importlib.import_module(PACKAGE[case.fork] + ".fork")
    vm = importlib.import_module(PACKAGE[case.fork] + ".vm")
    tracker = importlib.import_module(PACKAGE[case.fork] + ".state_tracker")
    transactions = importlib.import_module(PACKAGE[case.fork] + ".transactions")

    state = State()
    for a in case.pre:
        address = Bytes20(hexbytes(a.address))
        set_account(state, address, Account(nonce=Uint(a.nonce), balance=U256(int(a.balance, 16)),
                                            code_hash=store_code(state, Bytes(hexbytes(a.code)))))
        for slot in a.storage:
            set_storage(state, address, Bytes32(hexbytes(slot.key)), U256(int(slot.value, 16)))

    raw = hexbytes(case.tx)
    if not raw or raw[0] < 0xC0:
        raise ValueError("the generator signs legacy transactions only")
    tx = rlp.decode_to(transactions.LegacyTransaction, raw)

    b = case.block
    block_state = tracker.BlockState(pre_state=state)
    env = vm.BlockEnvironment(
        chain_id=U64(b.chain_id),
        state=block_state,
        block_gas_limit=Uint(b.gas_limit),
        # The hashes EthLib's state-test environment gives (conformance/evm/fixture_check.py).
        block_hashes=[keccak256(str(n).encode()) for n in range(max(0, b.number - 256), b.number)],
        coinbase=Bytes20(hexbytes(b.coinbase)),
        number=Uint(b.number),
        base_fee_per_gas=Uint(b.base_fee),
        time=U256(b.timestamp),
        prev_randao=Bytes32(hexbytes(b.prev_randao)),
        excess_blob_gas=U64(b.excess_blob_gas),
        parent_beacon_block_root=Hash32(bytes(32)),
    )
    output = vm.BlockOutput()
    head = {"id": case.id, "runtime": case.runtime, "fork": case.fork, "side": "reference"}
    TRACE.address, TRACE.pcs = hexbytes(case.to), {}
    try:
        fork.process_transaction(env, output, tx, Uint(0))
    except (InvalidTransaction, InvalidBlock) as e:
        return Result(**head, status="rejected", reason=f"{type(e).__name__}: {e}",
                      observation=None, pcs=[])
    diff = tracker.extract_block_diff(block_state)
    state_root = state.compute_state_root(diff)
    apply_changes_to_state(state, diff)
    # A legacy transaction's receipt is stored as the Receipt itself, not as typed bytes.
    receipt = trie_get(output.receipts_trie, rlp.encode(Uint(0)))
    if not isinstance(receipt, fork.Receipt):
        raise TypeError(f"the receipt of a legacy transaction is {type(receipt).__name__}")
    seen = Observation(state_root="0x" + bytes(state_root).hex(),
                       logs_hash="0x" + bytes(keccak256(rlp.encode(output.block_logs))).hex(),
                       gas_used=int(output.block_gas_used), succeeded=bool(receipt.succeeded),
                       accounts=accounts_of(state))
    return Result(**head, status="ran", reason="", observation=seen, pcs=list(TRACE.pcs))


def main() -> int:
    try:
        cases = load_cases(sys.argv[1])
    except SchemaError as e:
        print(f"run_reference: {e}", file=sys.stderr)
        return 1
    set_evm_trace(TRACE)
    results = []
    for case in cases:
        try:
            results.append(run(case))
        except Exception as e:  # noqa: BLE001 - recorded, and compare.py fails the row.
            results.append(Result(id=case.id, runtime=case.runtime, fork=case.fork,
                                  side="reference", status="skipped",
                                  reason=f"{type(e).__name__}: {e}", observation=None, pcs=[]))
    Path(sys.argv[2]).write_text(dump_jsonl(results))
    counts = {s: sum(r.status == s for r in results) for s in ("ran", "rejected", "skipped")}
    print(f"run_reference: {len(results)} cases: {counts}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
