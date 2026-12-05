#!/usr/bin/env python3
"""scripts/yul_ast.py's source_facts.json decode: a document of Certify's form decodes into the
dataclasses, and every value outside it (a version Certify does not read, a string for a boolean, an
unknown or a missing field, an integer of the wrong type, a malformed loop or recursion entry) is
refused. No solc, no Lean.
Run: python3 -I tests/test_yul_ast.py"""

import copy
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import yul_ast  # noqa: E402

SPAN = {"column": 5, "end": 120, "file": "src/A.sol", "line": 7, "start": 100}
EXIT_SPAN = {"column": 9, "end": 118, "file": "src/A.sol", "line": 8, "start": 110}
FEATURE = {"creation_only": False, "detail": "try/catch", "feature": "try", "span": SPAN}
COUNTER = {
    "bits": 256,
    "checked": True,
    "cmp": "lt",
    "init": {"literal": "0"},
    "limit": {"arg": 1},
    "step": "increment",
    "var": "i",
}
LOOP = {
    "body": ["s1", "s2"],
    "counter": COUNTER,
    "creation_only": False,
    "depth": 0,
    "exits": [{"kind": "break", "span": EXIT_SPAN}],
    "function": "f(uint256)",
    "invariants": ["i <= n"],
    "kind": "for",
    "parent": None,
    "span": SPAN,
    "trip_count": "-3",
}
RECURSION = {"decreases": "n", "functions": ["f(uint256)", "g(uint256)"], "span": SPAN}
DOC = {
    "schema": "solar-certify",
    "version": "2.4",
    "kind": "source_facts",
    "body": {"contract": "A", "features": [FEATURE], "loops": [LOOP], "recursion": [RECURSION]},
}


def doc(edit=None):
    """DOC with EDIT applied to a deep copy of it."""
    d = copy.deepcopy(DOC)
    if edit:
        edit(d)
    return d


def feature(d):
    return d["body"]["features"][0]


def loop(d):
    return d["body"]["loops"][0]


def counter(d):
    return loop(d)["counter"]


def recursion(d):
    return d["body"]["recursion"][0]


class SourceFacts(unittest.TestCase):
    def test_decodes(self):
        span = yul_ast.Span(5, 120, "src/A.sol", 7, 100)
        self.assertEqual(
            yul_ast.decode_source_facts(doc()),
            yul_ast.SourceFacts(
                contract="A",
                features=(yul_ast.Feature("try", "try/catch", False, span),),
                loops=(
                    yul_ast.Loop(
                        body=("s1", "s2"),
                        counter=yul_ast.Counter(
                            bits=256,
                            checked=True,
                            cmp="lt",
                            init=yul_ast.Bound("literal", 0),
                            limit=yul_ast.Bound("arg", 1),
                            step="increment",
                            var="i",
                        ),
                        creation_only=False,
                        depth=0,
                        exits=(yul_ast.Exit("break", yul_ast.Span(9, 118, "src/A.sol", 8, 110)),),
                        function="f(uint256)",
                        invariants=("i <= n",),
                        kind="for",
                        parent=None,
                        span=span,
                        trip_count=-3,
                    ),
                ),
                recursion=(yul_ast.Recursion("n", ("f(uint256)", "g(uint256)"), span),),
            ),
        )
        on = doc(lambda d: feature(d).update(creation_only=True))
        self.assertIs(yul_ast.decode_features(on)[0].creation_only, True)
        # Every option at null, every bound constructor and every version Certify reads.
        bare = doc(
            lambda d: (
                loop(d).update(counter=None, parent=3, trip_count=None, exits=[], invariants=[]),
                recursion(d).update(decreases=None),
            )
        )
        facts = yul_ast.decode_source_facts(bare)
        self.assertEqual((facts.loops[0].counter, facts.loops[0].parent, facts.loops[0].trip_count), (None, 3, None))
        self.assertIsNone(facts.recursion[0].decreases)
        for tag, value, decoded in (("literal", "-7", -7), ("arg", 2, 2), ("slot", "12", 12), ("other", "x", "x")):
            got = yul_ast.decode_source_facts(doc(lambda d: counter(d).update(limit={tag: value})))
            self.assertEqual(got.loops[0].counter.limit, yul_ast.Bound(tag, decoded))
        for version in ("2.4", "2.5", "2.6", "2.7"):
            self.assertEqual(yul_ast.decode_source_facts(doc(lambda d: d.update(version=version))).contract, "A")

    def refused(self, edit, message):
        with self.assertRaisesRegex(yul_ast.DecodeError, message):
            yul_ast.decode_source_facts(doc(edit))

    def test_unsupported_version_refused(self):
        # Certify reads a source_facts document at 2.4 to 2.7 only (Certify/Schema/Document.lean:
        # readVersions, parseVersion, which refuses leading zeros).
        for version in ("1.0", "2.0", "2.3", "2.8", "3.0", "02.4", "2.04", "02.7", "2.07", "2.4.0", "2", "", " 2.4", "2.4 "):
            self.refused(lambda d: d.update(version=version), "source_facts: version .* is not readable")
        self.refused(lambda d: d.update(version=2.4), "source_facts: version is not a str")

    def test_boolean_as_string_refused(self):
        self.refused(lambda d: feature(d).update(creation_only="false"), "creation_only is not a boolean")
        self.refused(lambda d: feature(d).update(creation_only="true"), "creation_only is not a boolean")
        self.refused(lambda d: feature(d).update(creation_only=0), "creation_only is not a boolean")

    def test_unknown_field_refused(self):
        self.refused(lambda d: feature(d).update(extra=1), "feature: unknown field extra")
        self.refused(lambda d: feature(d)["span"].update(extra=1), "span: unknown field extra")
        self.refused(lambda d: d["body"].update(extra=1), "source_facts body: unknown field extra")
        self.refused(lambda d: d.update(extra=1), "source_facts: unknown field extra")

    def test_missing_field_refused(self):
        self.refused(lambda d: feature(d).pop("creation_only"), "feature: missing creation_only")
        self.refused(lambda d: feature(d)["span"].pop("line"), "span: missing line")
        self.refused(lambda d: d["body"].pop("features"), "source_facts body: missing features")
        self.refused(lambda d: d["body"].pop("loops"), "source_facts body: missing loops")
        self.refused(lambda d: d.pop("version"), "source_facts: missing version")

    def test_wrong_types_refused(self):
        self.refused(lambda d: feature(d)["span"].update(line=True), "span: line is not an integer")
        self.refused(lambda d: feature(d)["span"].update(line="7"), "span: line is not an integer")
        self.refused(lambda d: feature(d)["span"].update(line=-1), "span: line is not a u32")
        self.refused(lambda d: feature(d).update(detail=None), "feature: detail is not a str")
        self.refused(lambda d: d["body"].update(features={}), "features is not a list")
        self.refused(lambda d: d["body"].update(recursion=None), "recursion is not a list")
        self.refused(lambda d: d.update(kind="interface"), "not a solar-certify source_facts document")

    def test_malformed_loop_refused(self):
        r = self.refused
        r(lambda d: d["body"].update(loops=[1]), "loop: not an object")
        r(lambda d: loop(d).update(extra=1), "loop: unknown field extra")
        # Every field is always written, an absent option as null.
        for key in LOOP:
            r(lambda d: loop(d).pop(key), f"loop: missing {key}")
        r(lambda d: loop(d).update(body="s1"), "loop: body is not a list")
        r(lambda d: loop(d).update(body=[1]), "loop: body entry is not a str")
        r(lambda d: loop(d).update(invariants=[None]), "loop: invariants entry is not a str")
        r(lambda d: loop(d).update(creation_only="false"), "loop: creation_only is not a boolean")
        r(lambda d: loop(d).update(depth=True), "loop: depth is not an integer")
        r(lambda d: loop(d).update(depth="0"), "loop: depth is not an integer")
        r(lambda d: loop(d).update(depth=2**32), "loop: depth is not a u32")
        r(lambda d: loop(d).update(depth=1.0), "loop: depth is not an integer")
        r(lambda d: loop(d).update(parent=-1), "loop: parent is not a u32")
        r(lambda d: loop(d).update(parent="1"), "loop: parent is not an integer")
        r(lambda d: loop(d).update(kind="until"), "loop: kind 'until' is not one of")
        r(lambda d: loop(d).update(kind=None), "loop: kind is not a str")
        r(lambda d: loop(d).update(function=7), "loop: function is not a str")
        r(lambda d: loop(d)["span"].pop("file"), "span: missing file")
        # trip_count is a schema int: a canonical decimal string, never a JSON number.
        r(lambda d: loop(d).update(trip_count=3), "loop: trip_count is not a str")
        for bad in ("03", "+3", "-0", "3.0", " 3", "3_0", "", "x", "\uff13"):
            r(lambda d: loop(d).update(trip_count=bad), "loop: trip_count .* is not a canonical decimal integer")
        r(lambda d: loop(d).update(exits={}), "loop: exits is not a list")
        r(lambda d: loop(d)["exits"][0].update(kind="goto"), "exit: kind 'goto' is not one of")
        r(lambda d: loop(d)["exits"][0].update(extra=1), "exit: unknown field extra")
        r(lambda d: loop(d)["exits"][0].pop("span"), "exit: missing span")
        r(lambda d: loop(d).update(counter=[]), "counter: not an object")
        r(lambda d: counter(d).update(extra=1), "counter: unknown field extra")
        r(lambda d: counter(d).pop("var"), "counter: missing var")
        r(lambda d: counter(d).update(bits=2**16), "counter: bits is not a u16")
        r(lambda d: counter(d).update(bits=False), "counter: bits is not an integer")
        r(lambda d: counter(d).update(checked=1), "counter: checked is not a boolean")
        r(lambda d: counter(d).update(cmp="eq"), "counter: cmp 'eq' is not one of")
        r(lambda d: counter(d).update(step="double"), "counter: step 'double' is not one of")
        # A bound is externally tagged: an object whose only key is its constructor.
        r(lambda d: counter(d).update(init="literal"), "bound: not an object")
        r(lambda d: counter(d).update(init={}), "bound: not one constructor")
        r(lambda d: counter(d).update(init={"literal": "0", "arg": 1}), "bound: not one constructor")
        r(lambda d: counter(d).update(init={"const": "0"}), "bound: unknown constructor const")
        r(lambda d: counter(d).update(init={"literal": 0}), "bound: literal is not a str")
        r(lambda d: counter(d).update(init={"literal": "00"}), "bound: literal .* is not a canonical decimal integer")
        r(lambda d: counter(d).update(init={"slot": True}), "bound: slot is not a str")
        r(lambda d: counter(d).update(init={"arg": "1"}), "bound: arg is not an integer")
        r(lambda d: counter(d).update(init={"arg": -1}), "bound: arg is not a u32")
        r(lambda d: counter(d).update(limit={"other": None}), "bound: other is not a str")

    def test_malformed_recursion_refused(self):
        r = self.refused
        r(lambda d: d["body"].update(recursion=["f"]), "recursion: not an object")
        r(lambda d: recursion(d).update(extra=1), "recursion: unknown field extra")
        for key in RECURSION:
            r(lambda d: recursion(d).pop(key), f"recursion: missing {key}")
        r(lambda d: recursion(d).update(decreases=1), "recursion: decreases is not a str")
        r(lambda d: recursion(d).update(decreases=False), "recursion: decreases is not a str")
        r(lambda d: recursion(d).update(functions="f"), "recursion: functions is not a list")
        r(lambda d: recursion(d).update(functions=[None]), "recursion: functions entry is not a str")
        r(lambda d: recursion(d).update(span=None), "recursion: span is not a dict")
        r(lambda d: recursion(d)["span"].update(start="1"), "span: start is not an integer")


if __name__ == "__main__":
    unittest.main(verbosity=2)
