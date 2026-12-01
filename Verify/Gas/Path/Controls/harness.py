#!/usr/bin/env python3
"""The control harness for Verify/Gas/Path: each control is one textual change to a module (or
none, for a positive control), compiled alone with "lake env lean --json" against the unmutated
dependencies, each compile bounded by a timeout.

Lean's output. With --json lean prints each message as one JSON object per line, with exactly the
fields fileName, pos and endPos ({line, column}; endPos may be null), severity, data (the message
text), caption, kind, isSilent and keepFullRange (Lean 4.35). Each line is parsed into a
LeanMessage, strictly: a line that is not such an object (unparseable JSON, a key given twice, a
missing or unknown field, a field of the wrong type, an unknown severity, a start or an end before
line 1 or at a negative column, a range whose end comes before its start) makes the output malformed, and malformed output fails the control. So does a
message about the mutant's or the sibling's file whose start or end lies outside that file: a line past
its last (the end of the file, its last line plus one at column 0, is a position), or a column past
its line's end (columns count characters, as Lean's do). Output on stderr fails it too. Diagnostics are matched on the parsed
fields (fileName, pos, endPos, severity, data), never on the text layout.

Severities. Only "error" counts. "warning" and "information" (the #print axioms lines among them)
are neither expected nor unexplained.

Every log is explained, error by error. A control names the diagnostics its log must show
(expected) and the others it tolerates (allowed). Each names its file (the mutant's own file or the
sibling's, compared by resolved path: a basename is not enough), its declaration (or None: anywhere
in that file) and its message (a regular expression matched against the error's whole message).
An error is explained when some expected or allowed diagnostic of its log matches it; any other
error, in any file, is unexplained and fails the control. Every expected diagnostic must match at
least one error.

Every control also names the exit code its compile must end with (exit_code: 0 for accepted, 1
otherwise unless it says so). A timeout, a crash or any other code fails the control.

* accepted: no error, unless allowed.
* refused: the refusal (decl and diagnostic, in the mutant's own file) is expected.
* not-credited: a control of the harness itself. The unrelated reason the mutant fails for
  (reason, in the mutant's own file and reason_decl) is expected, and the refusal decl and
  diagnostic name must not be credited, in the mutant's log or the sibling's (which is how an
  imported module's failure would reach a build's output).

A control may name a sibling: a second mutation of its file, written next to the mutant and
compiled first, as a module the mutant imports would be. Its log is checked apart from the
mutant's: it must end with sibling_exit, show the refusal decl and diagnostic name in the
sibling's own file, and nothing unexplained (sibling_allowed lists what it tolerates).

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
SEVERITIES = ("error",)  # the severities that count
ALL_SEVERITIES = ("error", "warning", "information")
WHERE = ("mutant", "sibling")
TIMEOUT = 1800  # seconds per compile
_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                   r"(?:theorem|lemma|def|abbrev|instance|example|inductive|structure)\s+([^\s:(]+)")


@dataclasses.dataclass(frozen=True)
class Diagnostic:
    """An error a control expects or allows: its file (the mutant's own or the sibling's), its
    declaration (None: anywhere in that file), its message (a regular expression) and why."""

    where: str
    decl: str | None
    message: str
    why: str = ""

    def __post_init__(self):
        if self.where not in WHERE:
            raise ValueError(f"diagnostic file {self.where!r} is not one of {WHERE}")
        re.compile(self.message)


@dataclasses.dataclass(frozen=True)
class Control:
    """One control: its name, the module it changes, the text it replaces and the replacement
    (both None for a positive control), its expected outcome, why it exists, the declaration and
    diagnostic of the refusal, for a not-credited control its reason (and reason_decl), the
    errors it allows, the exit code its compile must end with (None: 0 for accepted, 1
    otherwise), and an optional sibling with its exit code and allowed errors."""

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
    allowed: tuple[Diagnostic, ...] = ()
    sibling_allowed: tuple[Diagnostic, ...] = ()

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
        if any(d.where != "mutant" for d in self.allowed):
            raise ValueError(f"{self.name}: allowed names the mutant's own file")
        if any(d.where != "sibling" for d in self.sibling_allowed):
            raise ValueError(f"{self.name}: sibling_allowed names the sibling's file")
        if self.sibling_allowed and self.sibling is None:
            raise ValueError(f"{self.name}: sibling_allowed without a sibling")
        if any(not d.why for d in self.allowed + self.sibling_allowed):
            raise ValueError(f"{self.name}: every allowed error says why")

    @property
    def expected_exit(self):
        if self.exit_code is not None:
            return self.exit_code
        return 0 if self.expect == "accepted" else 1

    @property
    def refusal(self):
        return Diagnostic("mutant", self.decl, self.diagnostic, "the refusal")

    def expected(self):
        """The diagnostics the mutant's log must show."""
        if self.expect == "refused":
            return (self.refusal,)
        if self.expect == "not-credited":
            return (Diagnostic("mutant", self.reason_decl, self.reason, "the reason"),)
        return ()

    def sibling_expected(self):
        return (Diagnostic("sibling", self.decl, self.diagnostic, "the refusal, in the sibling"),)


class Malformed(Exception):
    """A line of lean's output that is not a LeanMessage."""


def _no_repeats(pairs):
    """object_pairs_hook for json.loads: refuse a key given twice in one object."""
    seen = {}
    for k, v in pairs:
        if k in seen:
            raise Malformed(f"key {k!r} given twice")
        seen[k] = v
    return seen


def _field(v, key, t, where):
    if key not in v:
        raise Malformed(f"{where}: missing field {key!r}")
    x = v[key]
    ok = type(x) is t if t in (int, bool) else isinstance(x, t)
    if not ok:
        raise Malformed(f"{where}: field {key!r} has type {type(x).__name__}, not {t.__name__}")
    return x


@dataclasses.dataclass(frozen=True)
class Position:
    line: int
    column: int

    @classmethod
    def parse(cls, v, where):
        if not isinstance(v, dict):
            raise Malformed(f"{where}: expected an object")
        extra = set(v) - {"line", "column"}
        if extra:
            raise Malformed(f"{where}: unknown field {sorted(extra)[0]!r}")
        return cls(_field(v, "line", int, where), _field(v, "column", int, where))


@dataclasses.dataclass(frozen=True)
class LeanMessage:
    """One message of lean --json (Lean 4.35's SerialMessage)."""

    fileName: str
    pos: Position
    endPos: Position | None
    severity: str
    data: str
    caption: str
    kind: str
    isSilent: bool
    keepFullRange: bool

    FIELDS = ("caption", "data", "endPos", "fileName", "isSilent", "keepFullRange", "kind", "pos", "severity")

    @classmethod
    def parse(cls, line, where="lean output"):
        import json as _json
        try:
            v = _json.loads(line, object_pairs_hook=_no_repeats)
        except Malformed as e:
            raise Malformed(f"{where}: {e}") from None
        except ValueError as e:
            raise Malformed(f"{where}: not JSON ({e})") from None
        if not isinstance(v, dict):
            raise Malformed(f"{where}: not a JSON object")
        extra = set(v) - set(cls.FIELDS)
        if extra:
            raise Malformed(f"{where}: unknown field {sorted(extra)[0]!r}")
        sev = _field(v, "severity", str, where)
        if sev not in ALL_SEVERITIES:
            raise Malformed(f"{where}: unknown severity {sev!r}")
        if "endPos" not in v:
            raise Malformed(f"{where}: missing field 'endPos'")
        m = cls(fileName=_field(v, "fileName", str, where), pos=Position.parse(_field(v, "pos", dict, where), f"{where}.pos"),
                   endPos=None if v["endPos"] is None else Position.parse(v["endPos"], f"{where}.endPos"),
                   severity=sev, data=_field(v, "data", str, where), caption=_field(v, "caption", str, where),
                   kind=_field(v, "kind", str, where), isSilent=_field(v, "isSilent", bool, where),
                   keepFullRange=_field(v, "keepFullRange", bool, where))
        for name, q in (("pos", m.pos), ("endPos", m.endPos)):
            if q is not None and (q.line < 1 or q.column < 0):
                raise Malformed(f"{where}: {name} {q.line}:{q.column} is no position")
        if m.endPos is not None and (m.endPos.line, m.endPos.column) < (m.pos.line, m.pos.column):
            raise Malformed(f"{where}: endPos {m.endPos.line}:{m.endPos.column} comes before pos {m.pos.line}:{m.pos.column}")
        return m


@dataclasses.dataclass(frozen=True)
class Compile:
    """One compile: its exit code (None when it timed out), its stdout (lean --json, one message
    per line) and its stderr."""

    exit: int | None
    log: str
    stderr: str = ""


@dataclasses.dataclass(frozen=True)
class Parsed:
    """A compile's output parsed: its messages and the lines that were not messages."""

    messages: tuple[LeanMessage, ...]
    malformed: tuple[str, ...]


def parse_output(stdout):
    """Each non-empty line of stdout as a LeanMessage; the others as malformed."""
    msgs, bad = [], []
    for i, line in enumerate(stdout.splitlines()):
        if not line.strip():
            continue
        try:
            msgs.append(LeanMessage.parse(line, f"line {i + 1}"))
        except Malformed as e:
            bad.append(f"{e}: {line[:200]}")
    return Parsed(tuple(msgs), tuple(bad))


@dataclasses.dataclass(frozen=True)
class Explained:
    """How one log is explained: errors, those no diagnostic explains, and expected diagnostics no
    error matched."""

    errors: int
    unexplained: tuple[str, ...]
    missing: tuple[str, ...]
    matched: tuple[str, ...]

    @property
    def ok(self):
        return not self.unexplained and not self.missing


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
    unexplained: list
    missing: list
    matched: list
    sibling_exit: int | None
    sibling_unexplained: list
    sibling_missing: list
    sibling_matched: list
    malformed: list
    stderr: str
    mutant: str | None
    first_error: str | None
    outcome: str
    passed: bool


def range_problem(m, files, texts, cwd):
    """Why message m's range lies outside the known file it names (the mutant's or the
    sibling's), or None."""
    f = resolved(m.fileName, cwd)
    for where in WHERE:
        if files.get(where) is not None and f == files[where] and texts.get(where) is not None:
            lines = texts[where].split("\n")
            n = len(lines) - 1 if texts[where].endswith("\n") else len(lines)
            for name, q in (("pos", m.pos), ("endPos", m.endPos)):
                if q is None:
                    continue
                if q.line == n + 1 and q.column == 0:
                    continue  # the end of the file
                if q.line > n:
                    return f"{m.fileName}: {name} line {q.line} is past the file's {n} lines"
                if q.column > len(lines[q.line - 1]):
                    return f"{m.fileName}: {name} {q.line}:{q.column} is past the line's {len(lines[q.line - 1])} characters"
    return None


def errors_of(stdout):
    """The messages of a counting severity in lean's --json output (malformed lines skipped:
    parse_output reports them)."""
    return [m for m in parse_output(stdout).messages if m.severity in SEVERITIES]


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


def matches(d, b, files, texts, cwd):
    """Whether diagnostic d explains error b: the same file (by resolved path), inside d's
    declaration when it names one, and the message."""
    if resolved(b.fileName, cwd) != files[d.where]:
        return False
    if d.decl is not None:
        span = decl_span(texts[d.where], d.decl)
        if span is None or not span[0] <= b.pos.line <= span[1]:
            return False
        if b.endPos is not None and not span[0] <= b.endPos.line <= span[1]:
            return False
    return re.search(d.message, b.data, re.S) is not None


def explain(log, expected, allowed, files, texts, cwd):
    """Explained of one log against its expected and allowed diagnostics."""
    errs = errors_of(log)
    unexplained, hit = [], set()
    for b in errs:
        ok = False
        for k, d in enumerate(expected):
            if matches(d, b, files, texts, cwd):
                hit.add(k)
                ok = True
        if not ok and any(matches(d, b, files, texts, cwd) for d in allowed):
            ok = True
        if not ok:
            unexplained.append(f"{b.fileName}:{b.pos.line}:{b.pos.column}: {b.data[:300]}")
    missing = [f"{d.where} {d.decl}: {d.message}" for k, d in enumerate(expected) if k not in hit]
    matched = [f"{d.where} {d.decl}: {d.message}" for k, d in enumerate(expected) if k in hit]
    return Explained(len(errs), tuple(unexplained), tuple(missing), tuple(matched))


def credited_in(log, refusal, files, texts, cwd):
    """Whether the refusal is credited in LOG: an error matching it in the mutant's own file."""
    return any(matches(refusal, b, files, texts, cwd) for b in errors_of(log))


def judge(control, text, compiled, mutant, cwd, sibling=None, sibling_text=None, sibling_path=None):
    """The Result of one control from its mutated text, its Compile, the mutant's path and the
    directory lean ran in (and, for a control with a sibling, the sibling's Compile, text and
    path). The mutant's log and the sibling's are explained separately."""
    files = {"mutant": pathlib.Path(mutant).resolve(),
             "sibling": pathlib.Path(sibling_path).resolve() if sibling_path else None}
    texts = {"mutant": text, "sibling": sibling_text}
    own = explain(compiled.log, control.expected(), control.allowed, files, texts, cwd)
    credited = credited_in(compiled.log, control.refusal, files, texts, cwd) if control.decl else False
    if control.expect == "not-credited" and sibling is not None:
        credited = credited or credited_in(sibling.log, control.refusal, files, texts, cwd)
    own_out = parse_output(compiled.log)
    sib_out = parse_output(sibling.log) if sibling is not None else None
    bad_ranges = [why for out_ in (own_out, sib_out) if out_ is not None for m in out_.messages
                  if (why := range_problem(m, files, texts, cwd))]
    sib = None
    if control.sibling is not None and sibling is not None:
        sib = explain(sibling.log, control.sibling_expected(), control.sibling_allowed, files, texts, cwd)
    if compiled.exit is None:
        outcome = "timeout"
    elif own_out.malformed or compiled.stderr.strip() or bad_ranges:
        outcome = "malformed-output"
    elif sib_out is not None and (sib_out.malformed or sibling.stderr.strip()):
        outcome = "malformed-output"
    elif compiled.exit != control.expected_exit:
        outcome = f"exit-{compiled.exit}"
    elif control.sibling is not None and (sibling is None or sibling.exit != control.sibling_exit
                                          or sib is None or not sib.ok):
        outcome = "sibling-unexplained"
    elif control.expect == "not-credited" and credited:
        outcome = "refused"
    elif not own.ok:
        outcome = "unexplained"
    else:
        outcome = control.expect
    errs = errors_of(compiled.log)
    return Result(name=control.name, file=control.file, expect=control.expect, why=control.why,
                  decl=control.decl, diagnostic=control.diagnostic, reason=control.reason,
                  expected_exit=control.expected_exit, exit=compiled.exit, errors=own.errors,
                  credited=credited, unexplained=list(own.unexplained), missing=list(own.missing),
                  matched=list(own.matched),
                  sibling_exit=sibling.exit if sibling else None,
                  sibling_unexplained=list(sib.unexplained) if sib else [],
                  sibling_missing=list(sib.missing) if sib else [],
                  sibling_matched=list(sib.matched) if sib else [],
                  malformed=list(own_out.malformed) + list(sib_out.malformed if sib_out else ()) + bad_ranges,
                  stderr=(compiled.stderr + (sibling.stderr if sibling else ""))[:400],
                  mutant=str(files["mutant"]), first_error=errs[0].data[:400] if errs else None,
                  outcome=outcome, passed=outcome == control.expect)


def compile_one(lean, path, cwd, timeout):
    """lean on PATH in CWD within TIMEOUT seconds: a Compile (exit None on a timeout)."""
    try:
        p = subprocess.run([*lean, str(path.resolve())], cwd=cwd, capture_output=True, text=True,
                           timeout=timeout)
        return Compile(p.returncode, p.stdout, p.stderr)
    except subprocess.TimeoutExpired as e:
        part = (e.stdout or b"") + (e.stderr or b"")
        part = part.decode(errors="replace") if isinstance(part, bytes) else part
        return Compile(None, part, f"[harness: no exit within {timeout} s]\n")


def not_run(c, why):
    return Result(name=c.name, file=c.file, expect=c.expect, why=c.why, decl=c.decl,
                  diagnostic=c.diagnostic, reason=c.reason, expected_exit=c.expected_exit, exit=None,
                  errors=0, credited=False, unexplained=[], missing=[], matched=[], sibling_exit=None,
                  sibling_unexplained=[], sibling_missing=[], sibling_matched=[], malformed=[], stderr="",
                  mutant=None,
                  first_error=why, outcome="not-run", passed=False)


def run(controls, root, out, lean=("lake", "env", "lean", "--json"), timeout=TIMEOUT):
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
            (out / f"{c.name}.sibling.jsonl").write_text(sib.log)
            (out / f"{c.name}.sibling.stderr").write_text(sib.stderr)
        src = out / f"{c.name}.lean"
        src.write_text(text)
        own = compile_one(lean, src, root, timeout)
        (out / f"{c.name}.jsonl").write_text(own.log)
        (out / f"{c.name}.stderr").write_text(own.stderr)
        r = judge(c, text, own, src, root, sib, sib_text, sib_path)
        results.append(r)
        extra = (r.malformed + r.unexplained + r.sibling_unexplained + r.missing + r.sibling_missing)
        shown = extra[0] if extra and not r.passed else (r.matched[0] if r.matched else "")
        print(c.name, r.outcome, "PASS" if r.passed else "FAIL", shown.splitlines()[0][:160] if shown else "")
    passed = sum(r.passed for r in results)
    (out / "summary.json").write_text(json.dumps(
        {"controls": len(results), "passed": passed, "severities": list(SEVERITIES),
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
