"""Compare the model's and the reference's runs of the context cases.

    python3 -I compare.py CASES.jsonl MODEL.jsonl REFERENCE.jsonl SUMMARY.json
        [--expect differ] [--name NAME]

Rows pair by id; both files must hold exactly the cases' ids. A row is equal when both results
are null, or both are objects with the same success, output, logs and storage at the case's
slots. Each side also reports the slots of 0x1000 it wrote; every such slot must be among the
case's slots, so that equal storage at the slots means equal storage everywhere (a slot neither
side wrote holds its pre-state value on both). A write outside the slots fails the row as
"unobserved" whatever --expect says: rerun generate.py with --written.

By default (the gate) every row must be equal. With --expect differ (a refusing control, or the
transaction warmth) at least one row must differ, and the summary records how many and where:
by field, by the case's label, and, for the environment probe's rows, by the word of the output
(ENV_WORDS of generate.py) that differs.

Exits 0 when the expectation holds, 1 otherwise.
"""

import argparse
import importlib.util
import json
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
    args = parser.parse_args()
    cases = load(args.cases)
    model, reference = load(args.model), load(args.reference)
    for side, rows in (("model", model), ("reference", reference)):
        if rows.keys() != cases.keys():
            print(f"compare {args.name}: {side} rows are not the cases' ids "
                  f"({len(rows)} rows, {len(cases)} cases)", file=sys.stderr)
            return 1

    differ, unobserved, examples = [], [], []
    by_field, by_label, by_word, nulls = Counter(), Counter(), Counter(), Counter()
    for id, case in cases.items():
        slots = {int(k, 16) for k in case["slots"]}
        m, r = model[id], reference[id]
        for side, row in (("model", m), ("reference", r)):
            if row["result"] is None:
                nulls[side] += 1
            outside = {int(k, 16) for k in row.get("written", [])} - slots
            if outside:
                unobserved.append({"id": id, "side": side, "slots": sorted(map(hex, outside))})
        a, b = norm(m["result"]), norm(r["result"])
        if a == b:
            continue
        differ.append(id)
        label = case["label"].split("/")[0] if not id.startswith("env-") else "env"
        by_label[label] += 1
        if a is None or b is None:
            by_field["null"] += 1
        else:
            for f in FIELDS:
                if a[f] != b[f]:
                    by_field[f] += 1
            if id.startswith("env-") and a["output"] != b["output"]:
                wa, wb = env_words(a["output"]), env_words(b["output"])
                for i, name in enumerate(ENV_NAMES):
                    if i >= len(wa) or i >= len(wb) or wa[i] != wb[i]:
                        by_word[name] += 1
        if len(examples) < 20:
            examples.append({"id": id, "label": case["label"], "caller": case["caller"],
                             "gas": case["gas"], "model": m["result"], "reference": r["result"]})

    ok = not unobserved and (not differ if args.expect == "equal" else bool(differ))
    summary = {"name": args.name, "expect": args.expect, "ok": ok, "rows": len(cases),
               "equal": len(cases) - len(differ), "differ": len(differ),
               "null": dict(nulls), "unobserved": unobserved[:50],
               "unobserved_count": len(unobserved), "by_field": dict(by_field),
               "by_label": dict(by_label.most_common()), "env_words": dict(by_word.most_common()),
               "examples": examples}
    Path(args.summary).write_text(json.dumps(summary, indent=1) + "\n")
    print(f"compare {args.name}: {len(cases)} rows, {len(differ)} differ, "
          f"{len(unobserved)} unobserved writes, expect {args.expect}: "
          f"{'ok' if ok else 'FAILED'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
