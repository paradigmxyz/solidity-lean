"""Compare the model's and the reference's runs of the context cases.

    python3 -I compare.py CASES.jsonl MODEL.jsonl REFERENCE.jsonl SUMMARY.json
        [--expect differ --require WORD...] [--name NAME]

Rows pair by id; both files must hold exactly the cases' ids, and there must be at least one case.
Every row must be a complete observation: a result object with a boolean success, a hex output,
logs of hex topics and data, the storage at exactly the case's slots, and the list of slots it
wrote. Hex bytes are 0x and an even number of hex digits, and words (topics, slots, values) are
below 2^256; a successful run of the environment probe returns exactly one word per ENV_WORDS
entry, so a missing word can neither match nor count as changed. A null result (the model's
`none`, a reference harness error) or a missing or malformed field fails the row as
"incomplete", whatever --expect says: an EVM revert is a complete observation with success
false, a harness error is not one. A row is equal when both sides have the same success,
output, logs and storage at the case's slots. Each side also reports the slots of 0x1000 it
wrote; every such slot must be among the case's slots, so that equal storage at the slots means
equal storage everywhere (a slot neither side wrote holds its pre-state value on both). A write
outside the slots fails the row as "unobserved" whatever --expect says: rerun generate.py with
--written.

By default (the gate) every row must be equal. With --expect differ (a refusing control, or the
transaction warmth) every word named by --require (a name of ENV_WORDS of generate.py; at least
one) must differ in some environment-probe row where both sides succeeded: the change the
control makes must show where it should, not only somewhere. The summary records how many rows
differ and where: by field, by the case's label, and, for the environment probe's rows, by the
word of the output that differs.

Exits 0 when the expectation holds, 1 otherwise.
"""

import argparse
import importlib.util
import json
import re
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("context_generate", HERE / "generate.py")
_gen = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_gen)
ENV_NAMES = [name for name, _ in _gen.ENV_WORDS]
FIELDS = ("success", "output", "logs", "storage")


def load(path: str) -> dict:
    rows = {}
    for line in Path(path).read_text().splitlines():
        if line.strip():
            row = json.loads(line)
            if row["id"] in rows:
                raise ValueError(f"{path}: id {row['id']} twice")
            rows[row["id"]] = row
    return rows


def norm(result: dict | None) -> dict | None:
    """The result with every number as an int, so that hex spellings do not matter."""
    if result is None:
        return None
    return {"success": result["success"], "output": result["output"].lower(),
            "logs": [([int(t, 16) for t in log["topics"]], log["data"].lower())
                     for log in result["logs"]],
            "storage": sorted((int(k, 16), int(v, 16)) for k, v in result["storage"])}


BYTES = re.compile(r"0x(?:[0-9a-fA-F]{2})*")
WORD = re.compile(r"0x[0-9a-fA-F]+")


def _hex(value, *, word: bool = False) -> bool:
    """value is hex bytes (0x and an even number of hex digits), or with word an EVM word (0x and
    hex digits, below 2^256). Nothing else passes: no sign, space or underscore int() accepts."""
    if not isinstance(value, str):
        return False
    if not word:
        return BYTES.fullmatch(value) is not None
    return WORD.fullmatch(value) is not None and int(value, 16) < 2**256


def incomplete(row: dict, slots: set[int], probe: bool = False) -> str | None:
    """Why the row is not a complete observation at the case's slots, or None. A successful run
    of the environment probe must return exactly one word for each of ENV_WORDS."""
    result, written = row.get("result"), row.get("written")
    if result is None:
        return row.get("error") or "no observation"
    if not isinstance(result, dict) or set(result) != set(FIELDS):
        return "the result's fields are not success, output, logs and storage"
    if not isinstance(result["success"], bool):
        return "success is not a boolean"
    if not _hex(result["output"]):
        return "the output is not hex bytes"
    logs = result["logs"]
    if not isinstance(logs, list) or not all(
            isinstance(log, dict) and set(log) == {"topics", "data"} and _hex(log["data"])
            and isinstance(log["topics"], list)
            and all(_hex(t, word=True) for t in log["topics"]) for log in logs):
        return "the logs are malformed"
    storage = result["storage"]
    if not isinstance(storage, list) or not all(
            isinstance(kv, list) and len(kv) == 2 and all(_hex(x, word=True) for x in kv)
            for kv in storage):
        return "the storage is malformed"
    keys = [int(k, 16) for k, _ in storage]
    if len(keys) != len(set(keys)) or set(keys) != slots:
        return "the storage is not at exactly the case's slots"
    if not isinstance(written, list) or not all(_hex(k, word=True) for k in written):
        return "no list of written slots"
    if probe and result["success"] and len(result["output"]) != 2 + 64 * len(ENV_NAMES):
        return f"a successful probe run did not return its {len(ENV_NAMES)} words"
    return None


def env_words(output: str) -> list[int]:
    data = bytes.fromhex(output[2:])
    return [int.from_bytes(data[i:i + 32], "big") for i in range(0, len(data), 32)]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("cases")
    parser.add_argument("model")
    parser.add_argument("reference")
    parser.add_argument("summary")
    parser.add_argument("--expect", choices=("equal", "differ"), default="equal")
    parser.add_argument("--name", default="gate")
    parser.add_argument("--require", action="append", default=[], choices=ENV_NAMES)
    args = parser.parse_args()
    if args.expect == "differ" and not args.require:
        parser.error("--expect differ needs --require")
    if args.expect == "equal" and args.require:
        parser.error("--require is for --expect differ")
    cases = load(args.cases)
    if not cases:
        print(f"compare {args.name}: no cases", file=sys.stderr)
        return 1
    model, reference = load(args.model), load(args.reference)
    for side, rows in (("model", model), ("reference", reference)):
        if rows.keys() != cases.keys():
            print(f"compare {args.name}: {side} rows are not the cases' ids "
                  f"({len(rows)} rows, {len(cases)} cases)", file=sys.stderr)
            return 1

    differ, unobserved, bad, examples = [], [], [], []
    by_field, by_label, by_word = Counter(), Counter(), Counter()
    for id, case in cases.items():
        slots = {int(k, 16) for k in case["slots"]}
        m, r = model[id], reference[id]
        probe = id.startswith("env-")
        problems = [(side, incomplete(row, slots, probe))
                    for side, row in (("model", m), ("reference", r))]
        problems = [(side, why) for side, why in problems if why]
        if problems:
            bad.extend({"id": id, "side": side, "why": why} for side, why in problems)
            continue
        for side, row in (("model", m), ("reference", r)):
            outside = {int(k, 16) for k in row["written"]} - slots
            if outside:
                unobserved.append({"id": id, "side": side, "slots": sorted(map(hex, outside))})
        a, b = norm(m["result"]), norm(r["result"])
        if a == b:
            continue
        differ.append(id)
        label = case["label"].split("/")[0] if not id.startswith("env-") else "env"
        by_label[label] += 1
        for f in FIELDS:
            if a[f] != b[f]:
                by_field[f] += 1
        if probe and a["success"] and b["success"] and a["output"] != b["output"]:
            # Both outputs hold exactly len(ENV_NAMES) words (incomplete checked it).
            for name, x, y in zip(ENV_NAMES, env_words(a["output"]), env_words(b["output"]),
                                  strict=True):
                if x != y:
                    by_word[name] += 1
        if len(examples) < 20:
            examples.append({"id": id, "label": case["label"], "caller": case["caller"],
                             "gas": case["gas"], "model": m["result"], "reference": r["result"]})

    missing = [w for w in args.require if not by_word[w]]
    ok = not bad and not unobserved and (
        not differ if args.expect == "equal" else bool(differ) and not missing)
    summary = {"name": args.name, "expect": args.expect, "ok": ok, "rows": len(cases),
               "equal": len(cases) - len(differ) - len({b["id"] for b in bad}),
               "differ": len(differ), "incomplete": bad[:50], "incomplete_count": len(bad),
               "require": args.require, "require_missing": missing,
               "unobserved": unobserved[:50],
               "unobserved_count": len(unobserved), "by_field": dict(by_field),
               "by_label": dict(by_label.most_common()), "env_words": dict(by_word.most_common()),
               "examples": examples}
    Path(args.summary).write_text(json.dumps(summary, indent=1) + "\n")
    print(f"compare {args.name}: {len(cases)} rows, {len(differ)} differ, "
          f"{len(bad)} incomplete, {len(unobserved)} unobserved writes, expect {args.expect}"
          + (f" ({', '.join(args.require)}; missing: {', '.join(missing) or 'none'})"
             if args.require else "") + ": "
          f"{'ok' if ok else 'FAILED'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
