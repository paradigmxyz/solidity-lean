"""An independent comparison of a state test's expected result with EthLib's run of it.

EthLib's runner (bindings/python/tests/parity/runners.py) decides whether a state test passes.
This module decides it a second time, from the fixture decoded into types: it runs the
transaction with ethlib.execution.transactions.run and names each field of the fixture's expected
result that the run does not meet. The conformance test records that verdict for every state
test, so a case counts as caught by a mutation only when this comparison names what differs, and
a case passes only when both comparisons agree.

Fields: state_root, logs_hash, gas_used, status (the run against the fixture's post state),
exception (the fixture expects the transaction to be rejected, and the run accepted it, or the
other way round), and rejection_reason (both reject it, for different reasons).

A rejection is only EthLib's TransactionError with a nonzero code: the specification's verdict
on the transaction. Code 0 means EthLib could not read the input (the error module's convention),
and that, like any other exception, is an operational error: the comparison did not happen, and
the verdict is "error", never a rejection. The reason is matched against the fixture's expected
exception names with the mapping of EthLib's own transaction tests (names_in_block), passed in.
"""

from collections.abc import Callable
from dataclasses import dataclass, field
from functools import lru_cache
from pathlib import Path

from conformance_schema import load_json, schema


@schema(closed=False)
class PreAccount:
    nonce: str
    balance: str
    code: str
    storage: dict[str, str]


@schema(closed=False)
class Env:
    currentCoinbase: str
    currentGasLimit: str
    currentNumber: str
    currentTimestamp: str
    currentDifficulty: str
    currentBaseFee: str = "0x0"
    currentRandom: str = "0x0"
    currentExcessBlobGas: str = "0x0"
    slotNumber: str = "0x0"


@schema(closed=False)
class Config:
    chainid: str


@schema(closed=False)
class Receipt:
    cumulativeGasUsed: str | None = None
    status: bool | None = None


@schema(closed=False)
class Post:
    hash: str
    logs: str
    txbytes: str
    expectException: str | None = None
    receipt: Receipt = field(default_factory=Receipt)


@schema(closed=False)
class StateTest:
    config: Config
    env: Env
    pre: dict[str, PreAccount]
    post: dict[str, list[Post]]


class OperationalError(Exception):
    """The comparison could not run: EthLib could not read the encoded input."""


@dataclass(frozen=True)
class Outcome:
    """What EthLib's run of the transaction gave: rejected with its reason, or its result."""

    rejected: bool
    reason: str = ""
    state_root: bytes = b""
    logs_hash: bytes = b""
    gas_used: int = 0
    succeeded: bool = False


def hexbytes(value: str) -> bytes:
    return bytes.fromhex(value.removeprefix("0x"))


def scalar(value: str) -> bytes:
    n = int(value, 16)
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


Names = Callable[[str, str], bool]


def mismatches(post: Post, outcome: Outcome, names: Names) -> list[str]:
    """The fields of the expected result that the outcome does not meet, in a fixed order.
    names(exception, reason) says whether a rejection's reason is the fixture's exception."""
    expected = post.expectException
    if expected is not None or outcome.rejected:
        if (expected is not None) != outcome.rejected:
            return ["exception"]
        if not any(names(e, outcome.reason) for e in expected.split("|") if e):
            return ["rejection_reason"]
        return []
    found = []
    if outcome.state_root != hexbytes(post.hash):
        found.append("state_root")
    if outcome.logs_hash != hexbytes(post.logs):
        found.append("logs_hash")
    if post.receipt.cumulativeGasUsed is not None and \
            outcome.gas_used != int(post.receipt.cumulativeGasUsed, 16):
        found.append("gas_used")
    if post.receipt.status is not None and outcome.succeeded != post.receipt.status:
        found.append("status")
    return found


def encode(test: StateTest, fork_network: str) -> tuple[int, bytes, bytes, bytes]:
    """The chain id, transaction, state and block environment of transactions.run."""
    from ethlib.cryptography.keccak import keccak256
    from ethlib.serialization import rlp

    (post,) = test.post[fork_network]
    state = rlp.encode([[hexbytes(address), scalar(a.nonce), scalar(a.balance), hexbytes(a.code),
                         [[int(k, 16).to_bytes(32, "big"), scalar(v)] for k, v in a.storage.items()]]
                        for address, a in test.pre.items()])
    e = test.env
    number = int(e.currentNumber, 16)
    env = rlp.encode([
        hexbytes(e.currentCoinbase), scalar(e.currentGasLimit), scalar(e.currentNumber),
        scalar(e.currentTimestamp), scalar(e.currentDifficulty), scalar(e.currentBaseFee),
        int(e.currentRandom, 16).to_bytes(32, "big"), scalar(e.currentExcessBlobGas),
        [keccak256(str(n).encode()) for n in range(max(0, number - 256), number)],
        scalar(e.slotNumber)])
    return int(test.config.chainid, 16), hexbytes(post.txbytes), state, env


def run_ethlib(test: StateTest, fork_network: str, fork: str) -> Outcome:
    """EthLib's run of the test's one transaction at the network's fork. Raises
    OperationalError when EthLib could not read the input, and lets any other error through."""
    from ethlib.errors import TransactionError
    from ethlib.execution import transactions

    chain_id, tx, state, env = encode(test, fork_network)
    try:
        run = transactions.run(fork, chain_id, tx, state, env)
    except TransactionError as e:
        if e.code == 0:
            raise OperationalError(f"EthLib could not read the input: {e.message}") from e
        return Outcome(rejected=True, reason=e.message)
    return Outcome(False, "", run.state_root, run.logs_hash, run.gas_used, run.succeeded)


@lru_cache(maxsize=16)
def load_tests(path: Path) -> dict[str, StateTest]:
    return load_json(dict[str, StateTest], path)


def verdict(path: Path, case_id: str, fork_network: str, fork: str, names: Names) -> list[str]:
    """The mismatching fields of one state test of the fixture file at path."""
    test = load_tests(path)[case_id]
    (post,) = test.post[fork_network]
    return mismatches(post, run_ethlib(test, fork_network, fork), names)
