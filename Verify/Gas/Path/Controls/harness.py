#!/usr/bin/env python3
"""The control harness for Verify/Gas/Path: each control is one textual change to a module (or
none, for a positive control), compiled alone with "lake env lean" against the unmutated
dependencies, each compile bounded by a timeout.

Every control names the exit code its compile must end with (exit_code: 0 for accepted, 1 for
refused and not-credited unless it says otherwise). A compile that times out, crashes, or ends
with any other code fails the control, whatever its log shows. Beyond its exit code:

* accepted: no error.
* refused: some error is in the mutant's own file (the error's path, resolved against the
  directory lean ran in, is the mutant's resolved path: a basename is not enough), lies inside
  the declaration the control names (decl, its lines in the mutated file) and matches the
  control's diagnostic (a regular expression, matched against that error's whole message).
* not-credited: a control of the harness itself. The mutant fails for the unrelated reason the
  control names, and only so: some error in the mutant's own file (inside reason_decl, when it
  names one) matches reason, and no error is credited as the refusal decl and diagnostic name.
  A mutant that fails for another reason (an unknown identifier where a syntax error was
  expected, say) fails the control.

A control may name a sibling: a second mutation of its file, written next to the mutant and
compiled first, as a module the mutant imports would be; the sibling's log comes ahead of the
mutant's, its errors under the sibling's own path. The control has its expected outcome only when
the sibling's compile ends with sibling_exit and shows the refusal decl and diagnostic name in the
sibling's own file, so the error that must not be credited is really in the log.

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
TIMEOUT = 1800  # seconds per compile
_HEAD = re.compile(r"^(?P<file>[^\s:][^:\n]*\.lean):(?P<line>\d+):(?P<col>\d+): (?P<kind>error|warning|info)", re.M)
_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                   r"(?:theorem|lemma|def|abbrev|instance|example|inductive|structure)\s+([^\s:(]+)")


@dataclasses.dataclass(frozen=True)
class Control:
    """One control: its name, the module it changes, the text it replaces and the replacement
    (both None for a positive control), its expected outcome, why it exists, the declaration and
    diagnostic a refusal is judged by, for a not-credited control the unrelated reason its mutant
    must fail for (reason, and reason_decl when the reason lies in a declaration), the exit code
    its compile must end with (None: 0 for accepted, 1 otherwise), and an optional sibling with
    the exit code the sibling's compile must end with."""

    name: str
    file: str
    old: str | None
    new: str | None
    expect: str
    why: str
    decl: str | None = None
    diagnostic: str | None = None
    sibling: tuple[str, str] | None = None
    reason: str | None = None
    reason_decl: str | None = None
    exit_code: int | None = None
    sibling_exit: int = 1

    def __post_init__(self):
        if self.expect not in OUTCOMES:
            raise ValueError(f"{self.name}: expect {self.expect!r} is not one of {OUTCOMES}")
        if (self.old is None) != (self.new is None):
            raise ValueError(f"{self.name}: old and new are both given or both None")
        if self.expect == "accepted" and (self.decl or self.diagnostic or self.reason):
            raise ValueError(f"{self.name}: an accepted control names no refusal")
        if self.expect != "accepted" and not (self.old and self.decl and self.diagnostic):
            raise ValueError(f"{self.name}: a {self.expect} control needs a mutation, decl and diagnostic")
        if (self.expect == "not-credited") != (self.reason is not None):
            raise ValueError(f"{self.name}: a not-credited control, and only one, names its reason")
        if self.reason_decl is not None and self.reason is None:
            raise ValueError(f"{self.name}: reason_decl without a reason")

    @property
    def expected_exit(self):
        if self.exit_code is not None:
            return self.exit_code
        return 0 if self.expect == "accepted" else 1


@dataclasses.dataclass(frozen=True)
class ErrorBlock:
    file: str
    line: int
    message: str


@dataclasses.dataclass(frozen=True)
class Compile:
    """One compile: its exit code (None when it timed out) and its log."""

    exit: int | None
    log: str


@dataclasses.dataclass(frozen=True)
class Result:
    name: str
    file: str
    expect: str
    why: str
    decl: str | None
    diagnostic: str | None
    reason: str | None
    expected_exit: int
    exit: int | None
    errors: int
    credited: bool
    reason_error: str | None
    sibling_exit: int | None
    sibling_error: str | None
    mutant: str | None
    matched_file: str | None
    matched_error: str | None
    first_error: str | None
    outcome: str
    passed: bool


def error_blocks(log):
    """Each error of a lean log: its file as lean printed it, its line and its whole message (to
    the next message header)."""
    heads = list(_HEAD.finditer(log))
    out = []
    for i, m in enumerate(heads):
        if m.group("kind") != "error":
            continue
        end = heads[i + 1].start() if i + 1 < len(heads) else len(log)
        out.append(ErrorBlock(m.group("file"), int(m.group("line")), log[m.start():end]))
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


def resolved(file, cwd):
    """FILE as lean printed it, resolved against CWD, the directory lean ran in."""
    f = pathlib.Path(file)
    return (f if f.is_absolute() else pathlib.Path(cwd) / f).resolve()


def find_error(text, log, decl, pattern, mutant, cwd):
    """The first error in the file MUTANT (by resolved path), inside decl's lines when decl is
    given, whose message matches pattern; None when there is none (or decl is not in text)."""
    span = None
    if decl is not None:
        span = decl_span(text, decl)
        if span is None:
            return None
    own = pathlib.Path(mutant).resolve()
    pat = re.compile(pattern, re.S)
    for b in error_blocks(log):
        if resolved(b.file, cwd) != own:
            continue
        if span is not None and not span[0] <= b.line <= span[1]:
            continue
        if pat.search(b.message):
            return b
    return None


def credited(text, log, decl, diagnostic, mutant, cwd):
    """The error that counts as the refusal decl and diagnostic name, or None."""
    return find_error(text, log, decl, diagnostic, mutant, cwd)


def judge(control, text, compiled, mutant, cwd, sibling=None, sibling_text=None, sibling_path=None):
    """The Result of one control from its mutated text, its Compile, the mutant's path and the
    directory lean ran in (and, for a control with a sibling, the sibling's Compile, text and
    path)."""
    errs = error_blocks(compiled.log)
    hit = credited(text, compiled.log, control.decl, control.diagnostic, mutant, cwd) if control.decl else None
    why = None
    if control.reason is not None:
        why = find_error(text, compiled.log, control.reason_decl, control.reason, mutant, cwd)
    sib_hit = None
    if control.sibling is not None and sibling is not None and sibling.exit == control.sibling_exit:
        sib_hit = credited(sibling_text, sibling.log, control.decl, control.diagnostic, sibling_path, cwd)
    if compiled.exit is None:
        outcome = "timeout"
    elif compiled.exit != control.expected_exit:
        outcome = f"exit-{compiled.exit}"
    elif control.sibling is not None and sib_hit is None:
        outcome = "sibling-did-not-fail"
    elif control.expect == "accepted":
        outcome = "accepted" if not errs else "accepted-with-errors"
    elif control.expect == "refused":
        outcome = "refused" if hit is not None else "unexplained"
    elif hit is not None:
        outcome = "refused"
    else:
        outcome = "not-credited" if why is not None else "unexplained"
    return Result(name=control.name, file=control.file, expect=control.expect, why=control.why,
                  decl=control.decl, diagnostic=control.diagnostic, reason=control.reason,
                  expected_exit=control.expected_exit, exit=compiled.exit, errors=len(errs),
                  credited=hit is not None, reason_error=why.message[:400] if why else None,
                  sibling_exit=sibling.exit if sibling else None,
                  sibling_error=sib_hit.message[:400] if sib_hit else None,
                  mutant=str(pathlib.Path(mutant).resolve()),
                  matched_file=hit.file if hit else None,
                  matched_error=hit.message[:400] if hit else None,
                  first_error=errs[0].message[:400] if errs else None, outcome=outcome,
                  passed=outcome == control.expect)


def compile_one(lean, path, cwd, timeout):
    """lean on PATH in CWD within TIMEOUT seconds: a Compile (exit None on a timeout)."""
    try:
        p = subprocess.run([*lean, str(path.resolve())], cwd=cwd, capture_output=True, text=True,
                           timeout=timeout)
        return Compile(p.returncode, p.stdout + p.stderr)
    except subprocess.TimeoutExpired as e:
        part = (e.stdout or b"") + (e.stderr or b"")
        part = part.decode(errors="replace") if isinstance(part, bytes) else part
        return Compile(None, part + f"\n[harness: no exit within {timeout} s]\n")


def not_run(c, why):
    return Result(name=c.name, file=c.file, expect=c.expect, why=c.why, decl=c.decl,
                  diagnostic=c.diagnostic, reason=c.reason, expected_exit=c.expected_exit, exit=None,
                  errors=0, credited=False, reason_error=None, sibling_exit=None, sibling_error=None,
                  mutant=None, matched_file=None, matched_error=None, first_error=why,
                  outcome="not-run", passed=False)


def run(controls, root, out, lean=("lake", "env", "lean"), timeout=TIMEOUT):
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
        base = (pathlib.Path(root) / c.file).read_text()
        text = base
        if c.old is not None:
            if base.count(c.old) != 1:
                results.append(not_run(c, "mutation site not found exactly once"))
                print(c.name, "FAIL mutation site not found exactly once")
                continue
            text = base.replace(c.old, c.new)
        sib = sib_text = sib_path = None
        if c.sibling is not None:
            if base.count(c.sibling[0]) != 1:
                results.append(not_run(c, "sibling site not found exactly once"))
                print(c.name, "FAIL sibling site not found exactly once")
                continue
            sib_path = out / f"{c.name}.sibling.lean"
            sib_text = base.replace(*c.sibling)
            sib_path.write_text(sib_text)
            sib = compile_one(lean, sib_path, root, timeout)
            (out / f"{c.name}.sibling.log").write_text(sib.log)
        src = out / f"{c.name}.lean"
        src.write_text(text)
        own = compile_one(lean, src, root, timeout)
        log = (sib.log if sib else "") + own.log
        (out / f"{c.name}.log").write_text(log)
        r = judge(c, text, Compile(own.exit, log), src, root, sib, sib_text, sib_path)
        results.append(r)
        shown = r.matched_error or r.reason_error or r.first_error or ""
        print(c.name, r.outcome, "PASS" if r.passed else "FAIL", shown.splitlines()[0][:160] if shown else "")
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
