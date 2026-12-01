"""Compare the model's and the reference's results of the differential's cases.

    python3 compare.py CASES MODEL REFERENCE SUMMARY --runtimes R --config C [--control]
    python3 compare.py --check SUMMARY --runtimes R --config C

A row is one runtime of R at one fork of C, and gets a verdict: pass when it compared at least
min_calls calls and both sides ran every one to the same state root, logs hash, gas used, status
and accounts after it; fail otherwise. A call either side rejected or skipped never agrees: the
generator signs only valid calls, so a rejection is a broken input, not a comparison.

The run fails (exit 1) on an empty cases file, no results, a result missing, repeated, of
another side or of no case, zero rows, a row of R and C without its verdict, a run where every
call was skipped, or any failed row. --check reads a written summary back and applies the same
refusals. --control instead exits 0 only when the run is complete and the model disagreed with
the reference: every disagreement on a field of a call both sides ran (never a rejection or a
skip), at least one, and at least one call that still agrees (so a mutation that broke the run
does not count).
"""

import argparse
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

from conformance_schema import OpcodeTable, dump_json, load_json, load_jsonl, load_toml  # noqa: E402

from diff_schema import (  # noqa: E402
    Case,
    Config,
    Coverage,
    Disagreement,
    Result,
    Row,
    RuntimeSet,
    Summary,
)

OPCODES = load_json(OpcodeTable, HERE.parent / "opcodes.json")
NAMES = {int(op.byte, 16): name for name, op in OPCODES.opcodes.items()}
VERDICTS = {"pass", "fail"}


def differences(m: Result, r: Result) -> list[str]:
    """The fields on which two results of one call that both ran differ. Only two observations
    can agree: a pair with a result that did not run is refused."""
    if not (m.ran and r.ran) or m.observation is None or r.observation is None:
        raise ValueError(f"{m.id}: only two results that ran can be compared")
    a, b = m.observation, r.observation
    found = []
    if a.state_root != b.state_root:
        found.append("state_root")
    if a.logs_hash != b.logs_hash:
        found.append("logs_hash")
    if a.gas_used != b.gas_used:
        found.append("gas_used")
    if a.succeeded != b.succeeded:
        found.append("status")
    if a.accounts != b.accounts:
        found.append("accounts")
    return found


def describe(r: Result) -> str:
    if r.observation is None:
        return f"{r.status}: {r.reason}"
    o = r.observation
    return (f"gas_used={o.gas_used} succeeded={o.succeeded} state_root={o.state_root} "
            f"logs_hash={o.logs_hash}")


def compare(cases: list[Case], model: list[Result], reference: list[Result],
            expected: list[tuple[str, str]], minimum: int) -> Summary:
    problems: list[str] = []
    if not cases:
        problems.append("no cases: the differential compared nothing")
    if not expected:
        problems.append("no rows: no runtime or no fork to compare")
    if dup := sorted(i for i, n in Counter(c.id for c in cases).items() if n > 1):
        problems.append(f"cases listed twice: {dup[:5]}")
    ids = {c.id for c in cases}
    sides: dict[str, dict[str, Result]] = {}
    for name, results in (("model", model), ("reference", reference)):
        if not results:
            problems.append(f"no {name} results")
        index: dict[str, Result] = {}
        for r in results:
            if r.side != name:
                problems.append(f"{name} results hold {r.id} of side {r.side!r}")
            if r.id in index:
                problems.append(f"{name} result {r.id} given twice")
            index[r.id] = r
        if extra := sorted(set(index) - ids):
            problems.append(f"{name} results of no case: {extra[:5]}")
        sides[name] = index

    counts = {key: Counter() for key in expected}
    disagreements = []
    for case in cases:
        key = (case.runtime, case.fork)
        if key not in counts:
            problems.append(f"case {case.id} is of no expected row {key}")
            continue
        c = counts[key]
        c["calls"] += 1
        m, r = sides["model"].get(case.id), sides["reference"].get(case.id)
        if m is None or r is None:
            problems.append(f"case {case.id} has no {'model' if m is None else 'reference'} result")
            c["skipped"] += 1
            continue
        if (m.runtime, m.fork) != key or (r.runtime, r.fork) != key:
            problems.append(f"case {case.id}: a result names another runtime or fork")
            c["skipped"] += 1
            continue
        if "skipped" in (m.status, r.status):
            c["skipped"] += 1
            continue
        if not (m.ran and r.ran):
            # A rejection never agrees: both rejected fails the row, one rejected disagrees.
            if m.ran or r.ran:
                c["disagreed"] += 1
                disagreements.append(Disagreement(case.id, case.runtime, case.fork, case.label,
                                                  ["rejected"], describe(m), describe(r)))
            else:
                c["rejected"] += 1
            continue
        fields = differences(m, r)
        if fields:
            c["disagreed"] += 1
            disagreements.append(Disagreement(case.id, case.runtime, case.fork, case.label, fields,
                                              describe(m), describe(r)))
        else:
            c["agreed"] += 1
            c["succeeded"] += r.observation.succeeded
    rows = []
    for (runtime, fork), c in counts.items():
        ok = c["calls"] >= minimum and c["agreed"] == c["calls"]
        rows.append(Row(runtime, fork, c["calls"], c["agreed"], c["disagreed"], c["rejected"],
                        c["skipped"], c["succeeded"], minimum, "pass" if ok else "fail"))
    if cases and all(row.skipped == row.calls for row in rows):
        problems.append("every call was skipped: the run compared nothing")
    coverage, unexecuted = coverage_of(cases, reference)
    return Summary(rows, disagreements, coverage, unexecuted, problems)


def instructions(code: bytes) -> dict[int, int]:
    """Each instruction's offset in code, with its opcode (push data is not an instruction)."""
    found = {}
    pc = 0
    while pc < len(code):
        found[pc] = code[pc]
        pc += 1 + (code[pc] - 0x5F if 0x60 <= code[pc] <= 0x7F else 0)
    return found


def coverage_of(cases: list[Case], reference: list[Result]) -> tuple[list[Coverage], list[str]]:
    """Which instructions of each runtime some call executed on the reference, and the opcodes
    of opcodes.json that none executed."""
    code = {}
    for c in cases:
        (account,) = [a for a in c.pre if a.address == c.to]
        code.setdefault(c.runtime, bytes.fromhex(account.code.removeprefix("0x")))
    run: dict[str, set[int]] = {r: set() for r in code}
    for r in reference:
        if r.runtime in run:
            run[r.runtime].update(r.pcs)
    coverage, executed_ops = [], set()
    for runtime, body in code.items():
        ins = instructions(body)
        executed_ops.update(op for pc, op in ins.items() if pc in run[runtime])
        missed = [f"{pc}:{NAMES.get(op, f'0x{op:02x}')}" for pc, op in ins.items()
                  if pc not in run[runtime]]
        coverage.append(Coverage(runtime, len(ins), len(ins) - len(missed), missed))
    unexecuted = sorted(name for byte, name in NAMES.items() if byte not in executed_ops)
    return coverage, unexecuted


def check(summary: Summary, expected: list[tuple[str, str]], minimum: int) -> list[str]:
    """What makes a summary fail as a record of a complete run, whatever its rows' verdicts."""
    found = list(summary.problems)
    if not summary.rows:
        found.append("the summary has no rows")
    seen = Counter((r.runtime, r.fork) for r in summary.rows)
    for key in expected:
        if seen[key] != 1:
            found.append(f"row {key[0][:16]} {key[1]} has {seen[key]} verdicts, not one")
    if extra := sorted(set(seen) - set(expected)):
        found.append(f"rows of no runtime and fork expected: {extra[:5]}")
    for r in summary.rows:
        name = f"row {r.runtime[:16]} {r.fork}"
        if r.verdict not in VERDICTS:
            found.append(f"{name} has no verdict ({r.verdict!r})")
        if r.minimum != minimum:
            found.append(f"{name} has minimum {r.minimum}, not {minimum}")
        if r.calls != r.agreed + r.disagreed + r.rejected + r.skipped:
            found.append(f"{name}: {r.calls} calls are not the sum of its outcomes")
        if r.verdict == "pass" and (r.calls < r.minimum or r.agreed != r.calls):
            found.append(f"{name} passes with {r.agreed} of {r.calls} calls agreeing "
                         f"(minimum {r.minimum})")
    if summary.rows and sum(r.calls for r in summary.rows) == 0:
        found.append("no row compared a call")
    if summary.rows and all(r.skipped == r.calls for r in summary.rows):
        found.append("every call was skipped: the run compared nothing")
    return found


def control_problems(summary: Summary, expected: list[tuple[str, str]], minimum: int) -> list[str]:
    """Why a control run does not show the mutation, or [] when it does."""
    found = check(summary, expected, minimum)
    if short := [f"{r.runtime[:16]} {r.fork}" for r in summary.rows if r.calls < r.minimum]:
        found.append(f"control rows below their minimum: {short[:5]}")
    if bad := [f"{r.runtime[:16]} {r.fork}" for r in summary.rows if r.skipped or r.rejected]:
        found.append(f"control rows with rejected or skipped calls: {bad[:5]}")
    if rejected := [d.id for d in summary.disagreements if "rejected" in d.fields]:
        found.append(f"control calls one side rejected: {rejected[:5]}")
    if not summary.disagreements:
        found.append("the control caused no disagreement: the mutation is not reached")
    if sum(r.agreed for r in summary.rows) == 0:
        found.append("the control agreed on no call: it broke the run, not the model")
    return found


def expected_rows(runtimes: RuntimeSet, config: Config) -> list[tuple[str, str]]:
    return [(r.sha256, fork) for r in runtimes.runtimes for fork in config.run.forks]


def report(summary: Summary) -> None:
    for fork in sorted({r.fork for r in summary.rows}):
        rows = [r for r in summary.rows if r.fork == fork]
        total = Counter()
        for r in rows:
            total.update(calls=r.calls, agreed=r.agreed, disagreed=r.disagreed,
                         rejected=r.rejected, skipped=r.skipped, succeeded=r.succeeded)
        passed = sum(r.verdict == "pass" for r in rows)
        print(f"| {fork} | {passed}/{len(rows)} runtimes pass | {total['calls']} calls | "
              f"{total['agreed']} agree | {total['disagreed']} disagree | {total['rejected']} "
              f"rejected | {total['skipped']} skipped | {total['succeeded']} succeeded |")
    for r in summary.rows:
        if r.verdict != "pass":
            print(f"compare: fail {r.runtime[:16]} {r.fork}: {r.agreed}/{r.calls} agree, "
                  f"{r.disagreed} disagree, {r.rejected} rejected, {r.skipped} skipped, "
                  f"minimum {r.minimum}")
    fields = Counter(f for d in summary.disagreements for f in d.fields)
    if summary.disagreements:
        print(f"compare: {len(summary.disagreements)} disagreements, by field {dict(fields)}")
    executed = sum(c.executed for c in summary.coverage)
    total = sum(c.instructions for c in summary.coverage)
    print(f"compare: coverage: {executed} of {total} instructions of "
          f"{len(summary.coverage)} runtimes executed on the reference; opcodes of opcodes.json "
          f"never executed: {summary.opcodes_unexecuted or 'none'}")
    for d in summary.disagreements[:10]:
        print(f"  {d.id} {d.label} {d.fields}\n    model:     {d.model}\n    reference: {d.reference}")


def main(argv: list[str]) -> int:
    p = argparse.ArgumentParser()
    p.add_argument("files", nargs="*")
    p.add_argument("--runtimes", required=True)
    p.add_argument("--config", required=True)
    p.add_argument("--control", action="store_true")
    p.add_argument("--check")
    a = p.parse_args(argv)
    config = load_toml(Config, a.config)
    expected = expected_rows(load_json(RuntimeSet, a.runtimes), config)
    minimum = config.run.min_calls
    if a.check:
        if a.files or a.control:
            p.error("--check takes only the summary")
        summary = load_json(Summary, a.check)
    else:
        if len(a.files) != 4:
            p.error("give CASES MODEL REFERENCE SUMMARY")
        cases, model, reference, out = a.files
        summary = compare(load_jsonl(Case, cases), load_jsonl(Result, model),
                          load_jsonl(Result, reference), expected, minimum)
        Path(out).write_text(dump_json(summary))
    report(summary)
    if a.control:
        problems = control_problems(summary, expected, minimum)
        for problem in problems:
            print(f"control: {problem}", file=sys.stderr)
        if not problems:
            labels = Counter(d.label.split("/")[-1] for d in summary.disagreements)
            print(f"control: ok: {len(summary.disagreements)} disagreements in "
                  f"{sum(r.disagreed > 0 for r in summary.rows)} rows, by call {dict(labels)}")
        return 1 if problems else 0
    problems = check(summary, expected, minimum)
    for problem in problems:
        print(f"compare: {problem}", file=sys.stderr)
    failed = [r for r in summary.rows if r.verdict != "pass"]
    if not problems and not failed:
        print(f"compare: ok: {len(summary.rows)} rows pass, "
              f"{sum(r.calls for r in summary.rows)} calls agree")
    return 1 if problems or failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
