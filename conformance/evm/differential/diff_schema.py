"""Typed documents of the EVM differential.

Every document the differential reads (its configuration, the runtimes, the cases, the two
runners' results and the summary) is decoded into one of these frozen dataclasses with
conformance_schema.parse, which refuses a missing key, a value of the wrong type and, since every
schema here is closed, an unknown key. No script indexes raw JSON or TOML.

Words that may exceed 64 bits (balances, values, storage) are 0x-prefixed hex strings; counts and
gas are ints.
"""

import sys
from dataclasses import field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from conformance_schema import SchemaError, load_jsonl, schema  # noqa: E402


# differential.toml.
@schema(closed=True)
class ReferencePin:
    repository: str
    commit: str
    python: str


@schema(closed=True)
class RunConfig:
    seed: int
    # The least number of calls each row (runtime x fork) must compare.
    min_calls: int
    # The number of distinct calls the generator pads each runtime to, at least (each then runs
    # on each of the three storages).
    target_calls: int
    forks: list[str]


@schema(closed=True)
class Config:
    reference: ReferencePin
    run: RunConfig


# runtimes.json.
@schema(closed=True)
class RuntimeCode:
    sha256: str
    bytes: int
    hex: str


@schema(closed=True)
class RuntimeSet:
    about: str
    runtimes: list[RuntimeCode]


# cases.jsonl, written by generate.py.
@schema(closed=True)
class Slot:
    key: str
    value: str


@schema(closed=True)
class PreAccount:
    address: str
    nonce: int
    balance: str
    code: str
    storage: list[Slot]


@schema(closed=True)
class Block:
    chain_id: int
    coinbase: str
    gas_limit: int
    number: int
    timestamp: int
    base_fee: int
    prev_randao: str
    excess_blob_gas: int


@schema(closed=True)
class Case:
    id: str
    runtime: str
    fork: str
    index: int
    # What the call tries, such as sel:0c55699c/w2 or lowgas+100.
    label: str
    # random (the runtime's seeded slots), empty, or high (slots 0 to 7 near 2^256).
    storage: str
    pre: list[PreAccount]
    block: Block
    sender: str
    to: str
    value: str
    gas: int
    data: str
    # The signed transaction both runners decode.
    tx: str


# model.jsonl and reference.jsonl, written by run_model.py and run_reference.py.
@schema(closed=True)
class PostAccount:
    address: str
    nonce: int
    balance: str
    code: str
    storage: list[Slot]


@schema(closed=True)
class Result:
    id: str
    runtime: str
    fork: str
    # model or reference.
    side: str
    # ran; rejected (the transaction was refused, with its reason); skipped (the runner could
    # not run the case, with its reason).
    status: str
    reason: str = ""
    state_root: str = ""
    logs_hash: str = ""
    gas_used: int = 0
    succeeded: bool = False
    accounts: list[PostAccount] = field(default_factory=list)
    # The offsets of the runtime's instructions the call executed, in order of first execution:
    # the reference records them for coverage; they are not compared.
    pcs: list[int] = field(default_factory=list)


# summary.json, written by compare.py.
@schema(closed=True)
class Row:
    runtime: str
    fork: str
    calls: int
    agreed: int
    disagreed: int
    rejected: int
    skipped: int
    # Calls whose transaction succeeded on the reference (reached a RETURN or STOP).
    succeeded: int
    minimum: int
    # pass, or fail when a call disagreed, was rejected or skipped, or calls < minimum.
    verdict: str


@schema(closed=True)
class Disagreement:
    id: str
    runtime: str
    fork: str
    label: str
    # The fields that differ: rejected, state_root, logs_hash, gas_used, status, accounts.
    fields: list[str]
    model: str
    reference: str


@schema(closed=True)
class Coverage:
    runtime: str
    instructions: int
    # The instructions some call executed on the reference, at either fork.
    executed: int
    # Each instruction no call executed, as offset:opcode.
    unexecuted: list[str]


@schema(closed=True)
class Summary:
    rows: list[Row]
    disagreements: list[Disagreement]
    coverage: list[Coverage]
    # Opcodes of ../opcodes.json (the certified runtimes' opcodes) no call executed.
    opcodes_unexecuted: list[str]
    # Problems of the run as a whole: missing or extra results, empty input, a skipped-only run.
    problems: list[str]


def load_cases(path) -> list[Case]:
    """The cases of a cases file; a file with none is refused, so a runner never reports an
    empty run as done."""
    cases = load_jsonl(Case, path)
    if not cases:
        raise SchemaError(f"{path} holds no case")
    return cases
