#!/usr/bin/env python3
"""The control harness for Verify/Gas/Path: each control is one textual change to a module (or
none, for a positive control), compiled alone with "lake env lean" against the unmutated
dependencies.

A control expects one of three outcomes:

* accepted: lean exits 0 with no error.
* refused: lean exits nonzero and some error lies inside the declaration the control names (decl,
  its lines in the mutated file) and matches the control's diagnostic (a regular expression,
  matched against that error's whole message). Any other error is not a refusal: a mutant that
  fails for a reason unrelated to the claim it changes (a syntax error, an unknown identifier, an
  error in another declaration) is not counted as refused.
* not-credited: a control of the harness itself. lean exits nonzero, and the error is NOT credited
  as the refusal named by decl and diagnostic (the mutant fails for an unrelated reason).

A run of no controls fails: it would show nothing. summary.json holds one Result per control; the
run exits 1 unless every control has its expected outcome.
"""

import dataclasses
import json
import pathlib
import re
import subprocess
import sys

OUTCOMES = ("accepted", "refused", "not-credited")
_HEAD = re.compile(r"^(?P<file>[^\s:][^:\n]*\.lean):(?P<line>\d+):(?P<col>\d+): (?P<kind>error|warning|info)", re.M)
_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                   r"(?:theorem|lemma|def|abbrev|instance|example|inductive|structure)\s+([^\s:(]+)")


@dataclasses.dataclass(frozen=True)
class Control:
    """One control: its name, the module it changes, the text it replaces and the replacement
    (both None for a positive control), its expected outcome, the declaration and diagnostic a
    refusal (or a not-credited mutant) is judged by, and why it exists."""

    name: str
    file: str
    old: str | None
    new: str | None
    expect: str
    why: str
    decl: str | None = None
    diagnostic: str | None = None

    def __post_init__(self):
        if self.expect not in OUTCOMES:
            raise ValueError(f"{self.name}: expect {self.expect!r} is not one of {OUTCOMES}")
        if (self.old is None) != (self.new is None):
            raise ValueError(f"{self.name}: old and new are both given or both None")
        if self.expect == "accepted" and (self.decl or self.diagnostic):
            raise ValueError(f"{self.name}: an accepted control names no refusal")
        if self.expect != "accepted" and not (self.old and self.decl and self.diagnostic):
            raise ValueError(f"{self.name}: a {self.expect} control needs a mutation, decl and diagnostic")


@dataclasses.dataclass(frozen=True)
class ErrorBlock:
    line: int
    message: str


@dataclasses.dataclass(frozen=True)
class Result:
    name: str
    file: str
    expect: str
    why: str
    decl: str | None
    diagnostic: str | None
    exit: int | None
    errors: int
    credited: bool
    matched_error: str | None
    first_error: str | None
    outcome: str
    passed: bool


def error_blocks(log):
    """Each error of a lean log: its line and its whole message (to the next message header)."""
    heads = list(_HEAD.finditer(log))
    out = []
    for i, m in enumerate(heads):
        if m.group("kind") != "error":
            continue
        end = heads[i + 1].start() if i + 1 < len(heads) else len(log)
        out.append(ErrorBlock(int(m.group("line")), log[m.start():end]))
    return out


def decl_span(text, decl):
    """The lines (1-based, inclusive) of the declaration named decl in text, or None."""
    lines = text.splitlines()
    starts = [(i + 1, m.group(1)) for i, l in enumerate(lines) if (m := _DECL.match(l))]
    for k, (ln, name) in enumerate(starts):
        if name == decl:
            stop = starts[k + 1][0] - 1 if k + 1 < len(starts) else len(lines)
            return ln, stop
    return None


def credited(text, log, decl, diagnostic):
    """The error that counts as the refusal decl and diagnostic name, or None."""
    span = decl_span(text, decl)
    if span is None:
        return None
    pat = re.compile(diagnostic, re.S)
    for b in error_blocks(log):
        if span[0] <= b.line <= span[1] and pat.search(b.message):
            return b
    return None


def judge(control, text, exit_code, log):
    """The Result of one control from its mutated text, lean's exit code and its log."""
    errs = error_blocks(log)
    hit = credited(text, log, control.decl, control.diagnostic) if control.decl else None
    if exit_code == 0 and not errs:
        outcome = "accepted"
    elif hit is not None and exit_code != 0:
        outcome = "refused"
    else:
        outcome = "not-credited" if exit_code != 0 else "accepted-with-errors"
    return Result(name=control.name, file=control.file, expect=control.expect, why=control.why,
                  decl=control.decl, diagnostic=control.diagnostic, exit=exit_code, errors=len(errs),
                  credited=hit is not None, matched_error=hit.message[:400] if hit else None,
                  first_error=errs[0].message[:400] if errs else None, outcome=outcome,
                  passed=outcome == control.expect)


def run(controls, root, out, lean=("lake", "env", "lean")):
    """Run CONTROLS in ROOT, writing each mutant, its log and summary.json to OUT. Returns the exit
    status: 1 for an empty set or any control without its expected outcome."""
    out = pathlib.Path(out)
    out.mkdir(parents=True, exist_ok=True)
    if not controls:
        (out / "summary.json").write_text(json.dumps({"controls": 0, "passed": 0, "results": []}) + "\n")
        print("controls: error: no controls to run")
        return 1
    names = [c.name for c in controls]
    if len(set(names)) != len(names):
        print("controls: error: two controls share a name")
        return 1
    results = []
    for c in controls:
        text = (pathlib.Path(root) / c.file).read_text()
        if c.old is not None:
            if text.count(c.old) != 1:
                results.append(Result(name=c.name, file=c.file, expect=c.expect, why=c.why, decl=c.decl,
                                      diagnostic=c.diagnostic, exit=None, errors=0, credited=False,
                                      matched_error=None, first_error="mutation site not found exactly once",
                                      outcome="not-run", passed=False))
                print(c.name, "FAIL mutation site not found exactly once")
                continue
            text = text.replace(c.old, c.new)
        src = out / f"{c.name}.lean"
        src.write_text(text)
        p = subprocess.run([*lean, str(src.resolve())], cwd=root, capture_output=True, text=True)
        log = p.stdout + p.stderr
        (out / f"{c.name}.log").write_text(log)
        r = judge(c, text, p.returncode, log)
        results.append(r)
        print(c.name, r.outcome, "PASS" if r.passed else "FAIL",
              (r.matched_error or r.first_error or "").splitlines()[0][:160] if (r.matched_error or r.first_error) else "")
    passed = sum(r.passed for r in results)
    (out / "summary.json").write_text(json.dumps(
        {"controls": len(results), "passed": passed,
         "by_expect": {e: sum(r.expect == e for r in results) for e in OUTCOMES},
         "results": [dataclasses.asdict(r) for r in results]}, indent=1) + "\n")
    print(f"controls: {passed} of {len(results)} have their expected outcome")
    return 0 if passed == len(results) else 1


def main(controls, argv):
    """controls.py ROOT OUT_DIR [--only NAME...]: run the controls (or only those named)."""
    if len(argv) < 2:
        sys.exit("usage: controls.py ROOT OUT_DIR [--only NAME...]")
    root, out, rest = argv[0], argv[1], argv[2:]
    if rest[:1] == ["--only"]:
        controls = [c for c in controls if c.name in set(rest[1:])]
    elif rest:
        sys.exit(f"controls: unknown arguments {rest}")
    sys.exit(run(controls, root, out))
