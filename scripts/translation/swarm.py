#!/usr/bin/env -S python3 -I
"""Combine pinned, single-request worker proposals. Only fresh independent replay can accept a store."""
import argparse
import json
import os
from pathlib import Path
import re
import stat
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify as c

MAX_BYTES = 512 * 1024 * 1024
MAX_FILES = 16384


def load_plan(path, sha):
    c.require(path.stat().st_size <= 4 * 1024 * 1024, "plan too large")
    raw = path.read_bytes()
    c.require(c.digest(raw) == sha, "expected a separately pinned plan")
    doc = json.loads(raw, object_pairs_hook=c.unique)
    c.require(set(doc) == {"format", "checker_sha256", "jobs"} and doc["format"] == "translation-pool/1",
              "wrong plan schema")
    pin = doc["checker_sha256"]
    c.require(re.fullmatch(c.SHA, pin) and pin == os.environ.get("TRANSLATION_CHECKER_SHA256")
              and Path(os.environ.get("TRANSLATION_CHECKER", "")).is_absolute(), "need the approved checker")
    jobs = doc["jobs"]
    c.require(isinstance(jobs, list) and 1 <= len(jobs) <= 64, "expected 1 to 64 proposals")
    seen = set()
    for job in jobs:
        c.require(set(job) <= {"request", "sourceText", "proof_sha256", "violation", "hints"}
                  and type(job["sourceText"]) is bool, "bad job")
        req = job["request"]
        c.require(re.fullmatch(c.SHA, req) and req not in seen and re.fullmatch(c.SHA, job["proof_sha256"]),
                  "invalid or duplicate job")
        seen.add(req)
        ref = {"file": f"objects/{req}/certify_request.json", "sha256": req}
        if job["sourceText"]:
            ref["sourceText"] = True
        for key in ("violation", "hints"):
            if key in job:
                c.require(job[key] is not None, f"empty {key}")
                ref[key] = job[key]
        job["inputs_sha256"] = c.digest(c.compact([ref]) + b"\n")
    return jobs


def regular_tree(path):
    """Reject links and special files before Lean reads data. Require quiescent private snapshots."""
    def raise_error(e):
        raise e

    c.require(stat.S_ISDIR(path.lstat().st_mode), "not a standalone proposal directory")
    total = count = 0
    for at, dirs, files in os.walk(path, onerror=raise_error):
        count += len(files) + len(dirs)
        c.require(count <= MAX_FILES, "too many proposal files")
        for d in dirs:
            c.require(stat.S_ISDIR((Path(at) / d).lstat().st_mode), "linked proposal directory")
        for name in files:
            st = (Path(at) / name).lstat()
            c.require(stat.S_ISREG(st.st_mode) and st.st_nlink == 1, "not an isolated regular file")
            total += st.st_size
            c.require(total <= MAX_BYTES, "oversize proposal")
    return total, count


def collect(root, out, jobs):
    c.require(not out.is_relative_to(root) and not root.is_relative_to(out), "overlapping output and inbox")
    c.require({f.name for f in root.iterdir()} == {str(i) for i in range(len(jobs))}, "wrong proposal set")
    resume, verify = ["resume"], ["verify"]
    total = count = 0
    for i, job in enumerate(jobs):
        draft = root / str(i)
        size, entries = regular_tree(draft)
        total += size
        count += entries
        c.require(total <= MAX_BYTES and count <= MAX_FILES, "cohort too large")
        c.require({x.name for x in draft.iterdir()} == {"inputs.json", "Proof.json", "objects"},
                  "expected a proposal, not a receipt or module")
        for file, key in [("inputs.json", "inputs_sha256"), ("Proof.json", "proof_sha256")]:
            c.require(c.file_digest(draft / file) == job[key], f"job {i}: different {file}")
        dst = str(out / str(i))
        resume.extend([str(draft), job["inputs_sha256"], job["proof_sha256"], dst])
        verify.extend([dst, job["inputs_sha256"]])
    return resume, verify


def inspect(report, status, jobs, verifying):
    bad = any("violation" in j for j in jobs)
    c.require(status == (3 if bad else 0), "unexpected cohort exit")
    if len(jobs) == 1:
        results = [report]
    else:
        c.require(report["ok"] is (not bad) and report["result"] ==
                  ("policy_refuted" if bad else "translations_replayed"), "wrong cohort verdict")
        results = report["stores"]
        common = report["shared_proofs"]
        c.require(type(common) is int and 0 <= common <= min(r["proofs"] for r in results)
                  and report["proofs_checked"] == sum(r["proofs"] for r in results) - (len(jobs) - 1) * common,
                  "invalid replay accounting")
    for item, job in zip(results, jobs, strict=True):
        c.check_report(item, 3 if "violation" in job else 0, verifying=verifying)
        c.require(item["requests"][0]["request"] == job["request"] and
                  all(item["store"][key] == job[key] for key in ("inputs_sha256", "proof_sha256")),
                  "different proposal replayed")
    return results


def save(path, obj):
    with path.open("xb") as f:
        f.write(c.compact(obj) + b"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("plan", type=Path)
    parser.add_argument("plan_sha256")
    parser.add_argument("inbox", type=Path)
    parser.add_argument("output", type=Path)
    opts = parser.parse_args()
    jobs = load_plan(opts.plan, opts.plan_sha256)
    root = opts.inbox.resolve(strict=True)
    c.require(not opts.output.is_symlink(), "linked output")
    out = opts.output.resolve()
    cmd = c.checker(out)
    resume, verify = collect(root, out, jobs)
    out.mkdir(mode=0o700)
    first, code = c.run(cmd, *resume)
    assembled = inspect(first, code, jobs, False)
    save(out / "assembled.json", first)
    second, status = c.run(cmd, *verify)
    checked = inspect(second, status, jobs, True)
    for a, b in zip(assembled, checked, strict=True):
        c.require(c.compact(dict(a["store"], verified_store=True)) == c.compact(b["store"])
                  and all(c.compact(a[k]) == c.compact(b[k]) for k in ("binding", "result", "replay", "scope")),
                  "independent store verification differs")
    save(out / "verified.json", second)
    result = {"ok": status == 0, "result": second["result"], "plan_sha256": opts.plan_sha256,
              "checker_sha256": os.environ["TRANSLATION_CHECKER_SHA256"],
              "proofs_checked": second["proofs_checked"] if len(jobs) > 1 else second["proofs"],
              "receipts": [c.receipt(r, "verify") for r in checked]}
    # The sole completion marker. An interrupted write must not look like a complete pool.
    tmp = out / ".complete"
    save(tmp, result)
    os.link(tmp, out / "result.json")
    tmp.unlink()
    print(json.dumps(result, sort_keys=True))
    return status


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, LookupError, TypeError, AttributeError, RecursionError) as exc:
        print(json.dumps({"ok": False, "result": "blocked", "error": str(exc)}))
        sys.exit(1)
