"""Typed documents of the EVM conformance job.

Every document the job reads is decoded once, here, into a frozen dataclass, and the scripts use
its fields; none of them indexes raw JSON, TOML or XML. A closed schema (a file this job writes
or owns) refuses unknown keys; an open one (EthLib's files and the fixtures, which carry more
than the job reads) ignores them. Both refuse a missing key and a value of the wrong type.
"""

import json
import tomllib
import types
import typing
import xml.etree.ElementTree as ET
from dataclasses import MISSING, asdict, dataclass, field, fields, is_dataclass
from pathlib import Path


class SchemaError(ValueError):
    """A document that does not have the shape of its schema."""


def schema(*, closed: bool):
    """Make a frozen dataclass a schema, closed or open to unknown keys."""

    def wrap(cls):
        cls = dataclass(frozen=True)(cls)
        cls.__schema_closed__ = closed
        return cls

    return wrap


def parse(tp, value, where: str = "$"):
    """Decode value as type tp: a schema, list[T], dict[str, T], T | None, str, int or bool."""
    if is_dataclass(tp):
        if not isinstance(value, dict):
            raise SchemaError(f"{where}: expected an object, got {type(value).__name__}")
        hints = typing.get_type_hints(tp)
        names = [f.name for f in fields(tp)]
        if tp.__schema_closed__ and (extra := sorted(set(value) - set(names))):
            raise SchemaError(f"{where}: unknown keys {extra}")
        decoded = {}
        for f in fields(tp):
            if f.name in value:
                decoded[f.name] = parse(hints[f.name], value[f.name], f"{where}.{f.name}")
            elif f.default is MISSING and f.default_factory is MISSING:
                raise SchemaError(f"{where}: missing key {f.name!r}")
        return tp(**decoded)
    origin, args = typing.get_origin(tp), typing.get_args(tp)
    if origin in (typing.Union, types.UnionType):
        if value is None and type(None) in args:
            return None
        (inner,) = [a for a in args if a is not type(None)]
        return parse(inner, value, where)
    if origin is list:
        if not isinstance(value, list):
            raise SchemaError(f"{where}: expected a list, got {type(value).__name__}")
        return [parse(args[0], v, f"{where}[{i}]") for i, v in enumerate(value)]
    if origin is dict:
        if not isinstance(value, dict) or not all(isinstance(k, str) for k in value):
            raise SchemaError(f"{where}: expected an object with string keys")
        return {k: parse(args[1], v, f"{where}.{k}") for k, v in value.items()}
    if tp is bool:
        ok = isinstance(value, bool)
    elif tp is int:
        ok = isinstance(value, int) and not isinstance(value, bool)
    elif tp is str:
        ok = isinstance(value, str)
    else:
        raise TypeError(f"no decoder for {tp}")
    if not ok:
        raise SchemaError(f"{where}: expected {tp.__name__}, got {type(value).__name__}")
    return value


def load_json(tp, path):
    return parse(tp, json.loads(Path(path).read_text()), str(path))


def load_toml(tp, path):
    return parse(tp, tomllib.loads(Path(path).read_text()), str(path))


def load_jsonl(tp, path) -> list:
    lines = Path(path).read_text().splitlines()
    return [parse(tp, json.loads(line), f"{path}:{n}") for n, line in enumerate(lines, 1)
            if line.strip()]


def dump_json(obj) -> str:
    return json.dumps(asdict(obj), indent=1, sort_keys=True) + "\n"


def dump_jsonl(rows) -> str:
    return "".join(json.dumps(asdict(r), sort_keys=True) + "\n" for r in rows)


# pins.toml (closed).
@schema(closed=True)
class FixturePin:
    repository: str
    release: str
    commit: str
    archive: str
    url: str
    size: int
    sha256: str


@schema(closed=True)
class ToolchainPin:
    lean: str


@schema(closed=True)
class Pins:
    fixtures: FixturePin
    toolchain: ToolchainPin


# lake-manifest.json (open: Lake's format).
@schema(closed=False)
class LakePackage:
    name: str
    rev: str | None = None


@schema(closed=False)
class LakeManifest:
    packages: list[LakePackage]


# EthLib's tests/sources.toml (open).
@schema(closed=False)
class SourceArchive:
    url: str
    size: int
    sha256: str


@schema(closed=False)
class EthLibSources:
    archives: dict[str, SourceArchive] = field(default_factory=dict)


# out-of-scope.toml (closed).
@schema(closed=True)
class OutOfScope:
    id: str
    fork: str
    reason: str
    source: str
    # The tier the entry holds for (certified or all); it never applies at another.
    tier: str


@schema(closed=True)
class OutOfScopeList:
    case: list[OutOfScope] = field(default_factory=list)


# opcodes.json (closed).
@schema(closed=True)
class Runtime:
    sha256_prefix: str
    bytes: int


@schema(closed=True)
class Opcode:
    byte: str
    runtimes: int


@schema(closed=True)
class OpcodeTable:
    about: str
    runtimes: list[Runtime]
    opcodes: dict[str, Opcode]

    def bytes(self) -> set[int]:
        return {int(op.byte, 16) for op in self.opcodes.values()}


# The fixtures' fixtures/.meta/index.json (open).
@schema(closed=False)
class IndexEntry:
    id: str
    fork: str
    format: str
    json_path: str


@schema(closed=False)
class FixtureIndex:
    test_cases: list[IndexEntry]


# The parts of a fixture that hold code (open).
@schema(closed=False)
class Account:
    code: str = "0x"


@schema(closed=False)
class StateTransaction:
    data: list[str]
    to: str | None = None


@schema(closed=False)
class Indexes:
    data: int


@schema(closed=False)
class StatePost:
    indexes: Indexes


@schema(closed=False)
class StateFixture:
    pre: dict[str, Account]
    transaction: StateTransaction
    post: dict[str, list[StatePost]]


@schema(closed=False)
class BlockTransaction:
    data: str = "0x"
    to: str | None = None


@schema(closed=False)
class Block:
    transactions: list[BlockTransaction] = field(default_factory=list)


@schema(closed=False)
class BlockFixture:
    pre: dict[str, Account]
    blocks: list[Block] = field(default_factory=list)


# The cases file and its selection counts, written by select_cases.py (closed).
@schema(closed=True)
class CaseRow:
    id: str
    fork: str
    format: str
    path: str
    ops: list[str]


@schema(closed=True)
class SelectionRow:
    fork: str
    format: str
    cases: int
    selected: int
    without_code: int


@schema(closed=True)
class Selection:
    tier: str
    rows: list[SelectionRow]


# minimums.toml (closed).
@schema(closed=True)
class Minimum:
    tier: str
    fork: str
    format: str
    cases: int


@schema(closed=True)
class Minimums:
    minimum: list[Minimum]

    def of(self, tier: str) -> dict[tuple[str, str], int]:
        """The minimum of each fork and format of a tier; a pair listed twice is refused."""
        found: dict[tuple[str, str], int] = {}
        for m in self.minimum:
            if m.tier != tier:
                continue
            if (m.fork, m.format) in found:
                raise SchemaError(f"minimums.toml lists {tier} {m.fork} {m.format} twice")
            if m.cases < 1:
                raise SchemaError(f"minimums.toml: {tier} {m.fork} {m.format} must be at least 1")
            found[(m.fork, m.format)] = m.cases
        return found


# The summary of a run, written by summarize.py (closed).
@schema(closed=True)
class Count:
    fork: str
    format: str
    cases: int
    passed: int
    failed: int
    out_of_scope: int
    skipped: int
    # The cases that ran: every case but the skipped ones.
    ran: int
    minimum: int
    # pass, or fail when a case did not pass, any was skipped, any result was of another tier,
    # or ran is below minimum.
    verdict: str
    # Results recorded under another tier than the selection's: never counted in the columns
    # above, and any makes the row fail.
    wrong_tier: int = 0


@schema(closed=True)
class Failure:
    id: str
    fork: str
    format: str
    # mismatch (fixture_check named the fields that differ), unexplained (EthLib's runner failed
    # but fixture_check found the result matched), check_error (fixture_check raised), exception
    # (a failure of a format fixture_check does not cover), error, skipped, undeclared_xfail,
    # disagreement (the runner passed but fixture_check found a mismatch), or module.
    kind: str
    message: str
    # The test's own outcome as pytest reported it: failure, error, skipped, xfail or passed.
    outcome: str
    mismatch: list[str] = field(default_factory=list)


@schema(closed=True)
class Summary:
    counts: list[Count]
    failures: list[Failure]
    accounting: list[str]


# One test case of a pytest JUnit report, with the properties test_evm_conformance.py records.
@dataclass(frozen=True)
class ReportCase:
    name: str
    # passed, failure, error, skipped or xfail.
    result: str
    message: str
    # None for a check of the module rather than a case.
    case_id: str | None
    fork: str
    format: str
    # The tier the runner ran it under (CONFORMANCE_TIER).
    tier: str
    out_of_scope: str | None
    # fixture_check's verdict for a state test: match, mismatch or error; None for other formats.
    verdict: str | None
    mismatch: list[str]
    # The class of what ended EthLib's runner, when it raised.
    raised: str | None


REPORT_PROPERTIES = {"case_id", "fork", "format", "tier", "out_of_scope", "verdict", "mismatch",
                     "raised"}
# Properties that, when present, must hold a value (mismatch alone may be empty, for a match).
NON_BLANK = REPORT_PROPERTIES - {"mismatch"}
# What EthLib's runner raises when the fixture's comparison fails: an assertion, or pytest's
# Failed when an expected error did not happen.
FIXTURE_FAILURES = {"AssertionError", "Failed"}
VERDICTS = {"match", "mismatch", "error"}
MISMATCH_FIELDS = {"state_root", "logs_hash", "gas_used", "status", "exception",
                   "rejection_reason"}


def stale_out_of_scope(keys, cases, tier: str) -> list[tuple[str, str, str]]:
    """The out-of-scope entries (id, fork, tier) that a run should have met and did not: entries
    of the run's tier at a fork where it ran state tests, naming no state test it ran there.
    Entries hold for state tests only, so a run of another format (such as the blockchain tests
    at the same fork and tier) never makes one stale. cases are (id, fork, format)."""
    state = {(i, f) for i, f, fmt in cases if fmt == "state_test"}
    forks = {f for _, f in state}
    return sorted(k for k in keys if k[2] == tier and k[1] in forks and k[:2] not in state)


def read_junit(path) -> list[ReportCase]:
    """The test cases of a JUnit report, each with its one result and its known properties."""
    cases = []
    for case in ET.parse(path).getroot().iter("testcase"):
        props: dict[str, str] = {}
        for p in case.iter("property"):
            name, value = p.get("name"), p.get("value")
            if name not in REPORT_PROPERTIES or value is None or name in props:
                raise SchemaError(f"{path}: {case.get('name')}: unexpected property {name!r}")
            if name in NON_BLANK and not value.strip():
                # A blank value is never absent: only a missing property may be inferred.
                raise SchemaError(f"{path}: {case.get('name')}: blank property {name!r}")
            props[name] = value
        result, message = "passed", ""
        outcomes = [child for child in case if child.tag in ("failure", "error", "skipped")]
        if len(outcomes) > 1:
            # Such as a failure in the call and an error in teardown: no one outcome to keep.
            raise SchemaError(f"{path}: {case.get('name')}: {len(outcomes)} outcomes "
                              f"{[c.tag for c in outcomes]}")
        for child in outcomes:
            if child.tag in ("failure", "error"):
                result, message = child.tag, child.get("message") or ""
            else:
                kind = "xfail" if child.get("type") == "pytest.xfail" else "skipped"
                result, message = kind, child.get("message") or ""
        if "raised" in props and result == "passed":
            raise SchemaError(f"{path}: {case.get('name')}: passed yet raised {props['raised']!r}")
        case_id = props.pop("case_id", None)
        if case_id is not None and not {"fork", "format", "tier"} <= set(props):
            raise SchemaError(f"{path}: case {case_id} lacks its fork, format or tier")
        verdict = props.pop("verdict", None)
        raw = props.pop("mismatch", None)
        if (verdict is None) != (raw is None) or (verdict is not None and verdict not in VERDICTS):
            raise SchemaError(f"{path}: case {case_id}: verdict {verdict!r} with mismatch {raw!r}")
        mismatch = [f for f in (raw or "").split(",") if f]
        if verdict == "mismatch" and (not mismatch or not set(mismatch) <= MISMATCH_FIELDS):
            raise SchemaError(f"{path}: case {case_id}: mismatch fields {raw!r}")
        if verdict == "match" and mismatch:
            raise SchemaError(f"{path}: case {case_id}: a match with mismatch fields {raw!r}")
        cases.append(ReportCase(case.get("name") or "", result, message, case_id,
                                props.pop("fork", ""), props.pop("format", ""),
                                props.pop("tier", ""),
                                props.pop("out_of_scope", None), verdict,
                                mismatch if verdict == "mismatch" else [],
                                props.pop("raised", None)))
    return cases
