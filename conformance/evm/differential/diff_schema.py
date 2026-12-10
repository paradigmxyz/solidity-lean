"""Typed documents of the EVM differential.

Every document the differential reads (its configuration, the runtimes, the cases, the two
runners' results and the summary) is decoded into one of these frozen dataclasses with
conformance_schema.parse, which refuses a missing key, a value of the wrong type and, since every
schema here is closed, an unknown key. No script indexes raw JSON or TOML.

Words that may exceed 64 bits (balances, values, storage) are 0x-prefixed hex strings; counts and
gas are ints.
"""

import re
import sys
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
    # The repository files that bind the runtime (inventory.py); nothing else is a source.
    sources: list[str]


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
    # random (the runtime's seeded slots), empty, high (slots 0 to 7 near 2^256) or owned.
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


WORD = re.compile(r"0x[0-9a-f]{64}")
STATUSES = ("ran", "rejected", "skipped")


@schema(closed=True)
class Observation:
    """What one side saw a call leave. Every field is required and none has a default, so a
    missing, null, blank or mistyped field is refused when the result is decoded."""

    state_root: str
    logs_hash: str
    gas_used: int
    succeeded: bool
    accounts: list[PostAccount]

    def __post_init__(self) -> None:
        for name in ("state_root", "logs_hash"):
            if not WORD.fullmatch(getattr(self, name)):
                raise SchemaError(f"{name} {getattr(self, name)!r} is not a 32-byte hex word")
        if self.gas_used <= 0:
            raise SchemaError(f"gas_used {self.gas_used} is not positive")
        if not self.accounts:
            raise SchemaError("an observation with no account (the sender always has one)")


@schema(closed=True)
class Result:
    """One side's result of one call. A call that ran carries its observation and no reason; a
    call that did not run (rejected: the transaction was refused; skipped: the runner could not
    run it) carries a reason, an observation of null and no instructions. Anything else is
    refused, so a call that did not run has no fields that could compare equal."""

    id: str
    runtime: str
    fork: str
    # model or reference.
    side: str
    # ran, rejected or skipped.
    status: str
    reason: str
    observation: Observation | None
    # The offsets of the runtime's instructions the call executed, in order of first execution:
    # the reference records them for coverage; they are not compared.
    pcs: list[int]

    def __post_init__(self) -> None:
        if self.status not in STATUSES:
            raise SchemaError(f"{self.id}: status {self.status!r} is not one of {STATUSES}")
        if self.status == "ran":
            if self.observation is None:
                raise SchemaError(f"{self.id}: a call that ran carries no observation")
            if self.reason:
                raise SchemaError(f"{self.id}: a call that ran carries a reason")
        else:
            if self.observation is not None:
                raise SchemaError(f"{self.id}: a call that {self.status} carries an observation")
            if not self.reason.strip():
                raise SchemaError(f"{self.id}: a call that {self.status} carries no reason")
            if self.pcs:
                raise SchemaError(f"{self.id}: a call that {self.status} executed instructions")

    @property
    def ran(self) -> bool:
        return self.status == "ran"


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


# The records of mem_step.py and the verdict of mem_gate.py. Values read from the cgroup and
# /proc are kept as read ("unreadable" when they could not be), and the gate parses them.
@schema(closed=True)
class StepRecord:
    step: str
    command: list[str]
    cgroup: str
    # memory.max, memory.swap.max of the step's own cgroup, in bytes as read; SwapTotal and
    # MemTotal in kB as read.
    memory_max: str
    # memory.high, where the kernel starts reclaiming page cache; finite and below memory_max.
    memory_high: str
    memory_swap_max: str
    swap_total_kb: str
    mem_total_kb: str
    started: bool
    exit_code: int
    memory_peak: str
    oom: str
    oom_kill: str
    problems: list[str]
    began: str
    ended: str


@schema(closed=True)
class GateVerdict:
    expected: list[str]
    records: list[str]
    problems: list[str]
    verdict: str
