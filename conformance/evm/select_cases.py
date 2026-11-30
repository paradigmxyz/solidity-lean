"""Select the execution-spec-tests cases of a tier, from the fixtures' own index.

    python3 select_cases.py FIXTURES OPCODES OUT --forks Osaka,Cancun --formats state_test --tier certified

FIXTURES is the directory that holds fixtures/ (the unpacked release). OPCODES is opcodes.json.
OUT gets one JSON line per selected case: {id, fork, format, path, ops}, sorted by id, and
OUT.stats.json gets the counts of each fork and format before and after the tier.

Tiers:
  certified  cases whose every code (each pre-state account's code, and the transaction's data
             when it creates a contract) is made only of opcodes that the certified runtimes in
             opcodes.json contain, and that have some code. A byte that is never executed (data
             after the code, or a PUSH's argument cut short at the end) still counts, so the tier
             can only be smaller than the exact one, never larger.
  all        every case of the forks and formats.
"""

import argparse
import json
import sys
from collections import Counter
from pathlib import Path


def opcodes_of(code: bytes) -> set[int]:
    """The opcode bytes of code, skipping PUSH arguments."""
    ops, i = set(), 0
    while i < len(code):
        op = code[i]
        ops.add(op)
        i += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
    return ops


def hexbytes(value: str) -> bytes:
    value = value[2:] if value.startswith("0x") else value
    return bytes.fromhex(value)


def codes_of(fixture: dict, fork: str, fmt: str) -> list[bytes]:
    """Every code the case can run: the pre-state's, and a creation's init code."""
    codes = [hexbytes(a.get("code", "0x")) for a in fixture.get("pre", {}).values()]
    if fmt == "state_test":
        tx = fixture["transaction"]
        if not tx.get("to"):
            for post in fixture["post"][fork]:
                codes.append(hexbytes(tx["data"][post["indexes"]["data"]]))
    else:
        for block in fixture.get("blocks", []):
            for tx in block.get("transactions", []):
                if not tx.get("to"):
                    codes.append(hexbytes(tx.get("data", "0x")))
    return [c for c in codes if c]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("opcodes", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--forks", required=True)
    parser.add_argument("--formats", default="state_test")
    parser.add_argument("--tier", choices=("certified", "all"), required=True)
    parser.add_argument("--list-dirs", action="store_true",
                        help="print the archive directories the cases read, and stop")
    args = parser.parse_args()
    forks = args.forks.split(",")
    formats = args.formats.split(",")
    if args.tier == "certified" and formats != ["state_test"]:
        # A blockchain test's pre-state holds the system contracts, which every block calls.
        print("select: the certified tier is made of state tests only", file=sys.stderr)
        return 1
    allowed = {int(v["byte"], 16) for v in json.loads(args.opcodes.read_text())["opcodes"].values()}
    if not allowed:
        print("select: opcodes.json lists no opcode", file=sys.stderr)
        return 1
    index = json.loads((args.fixtures / "fixtures/.meta/index.json").read_text())["test_cases"]
    wanted = [e for e in index if e["fork"] in forks and e["format"] in formats]
    seen_forks = {e["fork"] for e in wanted}
    if missing := sorted(set(forks) - seen_forks):
        print(f"select: the index has no case of {missing}", file=sys.stderr)
        return 1
    if args.list_dirs:
        # A case of a fork can live in a transition's directory, so read the index's paths.
        dirs = sorted({"/".join(("fixtures/" + e["json_path"]).split("/")[:3]) for e in wanted})
        print("\n".join(dirs))
        return 0
    by_file: dict[str, list[dict]] = {}
    for e in wanted:
        by_file.setdefault(e["json_path"], []).append(e)
    total, kept, no_code = Counter(), Counter(), Counter()
    rows = []
    for path, entries in sorted(by_file.items()):
        data = json.loads((args.fixtures / "fixtures" / path).read_text())
        for e in entries:
            key = (e["fork"], e["format"])
            total[key] += 1
            codes = codes_of(data[e["id"]], e["fork"], e["format"])
            ops = set().union(*map(opcodes_of, codes)) if codes else set()
            if args.tier == "certified":
                if not codes:
                    no_code[key] += 1
                    continue
                if not ops <= allowed:
                    continue
            kept[key] += 1
            rows.append({"id": e["id"], "fork": e["fork"], "format": e["format"],
                         "path": "fixtures/" + path, "ops": sorted(f"{o:02x}" for o in ops)})
    rows.sort(key=lambda r: r["id"])
    with args.out.open("w") as out:
        for r in rows:
            out.write(json.dumps(r, sort_keys=True) + "\n")
    stats = {f"{f} {fmt}": {"cases": total[(f, fmt)], "selected": kept[(f, fmt)],
                            "without_code": no_code[(f, fmt)]}
             for f in forks for fmt in formats}
    Path(str(args.out) + ".stats.json").write_text(json.dumps({"tier": args.tier, **stats},
                                                              indent=1) + "\n")
    print(json.dumps(stats))
    return 0 if rows else 1


if __name__ == "__main__":
    sys.exit(main())
