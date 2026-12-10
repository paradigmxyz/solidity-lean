"""Select the execution-spec-tests cases of a tier, from the fixtures' own index.

    python3 select_cases.py FIXTURES OPCODES OUT --forks Osaka,Cancun --formats state_test --tier certified

FIXTURES is the directory that holds fixtures/ (the unpacked release). OPCODES is opcodes.json.
OUT gets one CaseRow per line, sorted by id, and OUT.stats.json gets the Selection: the counts of
each fork and format before and after the tier.

Tiers:
  certified  state tests whose every code (each pre-state account's code, and the transaction's
             data when it creates a contract) is made only of opcodes that the certified runtimes
             in opcodes.json contain, and that have some code. A byte that is never executed
             (data after the code, or a PUSH's argument cut short at the end) still counts, so the
             tier can only be smaller than the exact one, never larger.
  all        every case of the forks and formats.

With --list-dirs it prints the archive directories the requested cases live in, and stops.
"""

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from conformance_schema import (  # noqa: E402
    BlockFixture,
    CaseRow,
    FixtureIndex,
    Minimums,
    OpcodeTable,
    Selection,
    SelectionRow,
    StateFixture,
    dump_json,
    dump_jsonl,
    load_json,
    load_toml,
)


def opcodes_of(code: bytes) -> set[int]:
    """The opcode bytes of code, skipping PUSH arguments."""
    ops, i = set(), 0
    while i < len(code):
        op = code[i]
        ops.add(op)
        i += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
    return ops


def hexbytes(value: str) -> bytes:
    return bytes.fromhex(value.removeprefix("0x"))


def state_codes(fixture: StateFixture, fork: str) -> list[bytes]:
    """Every code a state test can run: the pre-state's, and a creation's init code."""
    codes = [hexbytes(a.code) for a in fixture.pre.values()]
    if not fixture.transaction.to:
        for post in fixture.post[fork]:
            codes.append(hexbytes(fixture.transaction.data[post.indexes.data]))
    return [c for c in codes if c]


def block_codes(fixture: BlockFixture) -> list[bytes]:
    codes = [hexbytes(a.code) for a in fixture.pre.values()]
    codes += [hexbytes(tx.data) for b in fixture.blocks for tx in b.transactions if not tx.to]
    return [c for c in codes if c]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("opcodes", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--forks", required=True)
    parser.add_argument("--formats", default="state_test")
    parser.add_argument("--tier", choices=("certified", "all"), required=True)
    parser.add_argument("--list-dirs", action="store_true")
    parser.add_argument("--minimums", type=Path)
    args = parser.parse_args()
    forks = args.forks.split(",")
    formats = args.formats.split(",")
    if args.tier == "certified" and formats != ["state_test"]:
        # A blockchain test's pre-state holds the system contracts, which every block calls.
        print("select: the certified tier is made of state tests only", file=sys.stderr)
        return 1
    index = load_json(FixtureIndex, args.fixtures / "fixtures/.meta/index.json")
    wanted = [e for e in index.test_cases if e.fork in forks and e.format in formats]
    if missing := sorted(set(forks) - {e.fork for e in wanted}):
        print(f"select: the index has no case of {missing}", file=sys.stderr)
        return 1
    if args.list_dirs:
        # A case of a fork can live in a transition's directory, so read the index's paths.
        print("\n".join(sorted({"/".join(("fixtures/" + e.json_path).split("/")[:3])
                                for e in wanted})))
        return 0
    if args.minimums is None:
        print("select: --minimums is required to select cases", file=sys.stderr)
        return 1
    least = load_toml(Minimums, args.minimums).of(args.tier)
    pairs = [(f, fmt) for f in forks for fmt in formats]
    if unlisted := [f"{f} {fmt}" for f, fmt in pairs if (f, fmt) not in least]:
        print(f"select: minimums.toml has no {args.tier} minimum for {unlisted}", file=sys.stderr)
        return 1
    table = load_json(OpcodeTable, args.opcodes)
    allowed = table.bytes()
    if not allowed:
        print("select: opcodes.json lists no opcode", file=sys.stderr)
        return 1
    by_file: dict[str, list] = {}
    for e in wanted:
        by_file.setdefault(e.json_path, []).append(e)
    total: dict[tuple[str, str], int] = {}
    kept: dict[tuple[str, str], int] = {}
    no_code: dict[tuple[str, str], int] = {}
    rows = []
    for path, entries in sorted(by_file.items()):
        file = args.fixtures / "fixtures" / path
        kind = StateFixture if entries[0].format == "state_test" else BlockFixture
        if any(e.format != entries[0].format for e in entries):
            print(f"select: {path} holds cases of several formats", file=sys.stderr)
            return 1
        fixtures = load_json(dict[str, kind], file)
        for e in entries:
            key = (e.fork, e.format)
            total[key] = total.get(key, 0) + 1
            if e.id not in fixtures:
                print(f"select: {path} has no case {e.id}", file=sys.stderr)
                return 1
            fixture = fixtures[e.id]
            codes = state_codes(fixture, e.fork) if kind is StateFixture else block_codes(fixture)
            ops = set().union(*map(opcodes_of, codes)) if codes else set()
            if args.tier == "certified":
                if not codes:
                    no_code[key] = no_code.get(key, 0) + 1
                    continue
                if not ops <= allowed:
                    continue
            kept[key] = kept.get(key, 0) + 1
            rows.append(CaseRow(e.id, e.fork, e.format, "fixtures/" + path,
                                sorted(f"{o:02x}" for o in ops)))
    rows.sort(key=lambda r: r.id)
    args.out.write_text(dump_jsonl(rows))
    selection = Selection(args.tier, [
        SelectionRow(f, fmt, total.get((f, fmt), 0), kept.get((f, fmt), 0), no_code.get((f, fmt), 0))
        for f in forks for fmt in formats])
    Path(str(args.out) + ".stats.json").write_text(dump_json(selection))
    for r in selection.rows:
        print(f"{r.fork} {r.format}: {r.selected} of {r.cases} ({r.without_code} without code)")
    # Every requested fork and format must keep a case, or a run could pass without it.
    if empty := [f"{r.fork} {r.format}" for r in selection.rows if r.selected == 0]:
        print(f"select: the tier selects no case of {empty}", file=sys.stderr)
        return 1
    if short := [f"{r.fork} {r.format}: {r.selected} < {least[(r.fork, r.format)]}"
                 for r in selection.rows if r.selected < least[(r.fork, r.format)]]:
        print(f"select: fewer cases than the minimum: {short}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
