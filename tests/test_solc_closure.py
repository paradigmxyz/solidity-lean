#!/usr/bin/env python3
"""scripts/solc_ast_to_lean_source.py --closure: a frozen import closure joined into one SourceUnit,
and every case the join refuses. Needs solc 0.8.35 (SOLC, else ~/.cache/solc/solc-0.8.35), no Lean.
Run: python3 tests/test_solc_closure.py"""

import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
FRONTEND = ROOT / "scripts" / "solc_ast_to_lean_source.py"
SOLC = pathlib.Path(os.environ.get("SOLC", pathlib.Path.home() / ".cache/solc/solc-0.8.35"))

HEAD = "// SPDX-License-Identifier: MIT\npragma solidity ^0.8.20;\n"
BASE = HEAD + "contract Base {\n    uint256 internal total;\n    function _add(uint256 v) internal { total += v; }\n}\n"
TOP = HEAD + 'import {Base} from "./lib/Base.sol";\ncontract Top is Base {\n    function add(uint256 v) external { _add(v); }\n}\n'


def frozen(files, entry="Top.sol", sha=None):
    """A closure directory holding FILES ({path: text}); SHA overrides listed digests by path."""
    d = pathlib.Path(tempfile.mkdtemp())
    sources = []
    for path, text in files.items():
        f = d / "closure" / path
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(text)
        sources.append({"path": path, "sha256": (sha or {}).get(path, hashlib.sha256(text.encode()).hexdigest())})
    doc = {"entry": entry, "sources": sources, "remappings": [], "source_closure_sha256": "ab" * 32}
    (d / "closure.json").write_text(json.dumps(doc))
    return d


def frontend(d, contract="Top"):
    p = subprocess.run(
        [sys.executable, "-I", str(FRONTEND), "--closure", str(d), "--contract", contract,
         "--solc", str(SOLC), "--namespace", "Certified.t.Src"],
        capture_output=True, text=True,
    )
    return p.returncode, p.stdout, p.stderr


@unittest.skipUnless(SOLC.exists(), f"no solc at {SOLC}")
class Closure(unittest.TestCase):
    def test_joined_closure(self):
        """Base (imported) and Top are one SourceUnit, Base first, with the closure's identity."""
        code, out, err = frontend(frozen({"lib/Base.sol": BASE, "Top.sol": TOP}))
        self.assertEqual(code, 0, err)
        self.assertIn('def importedSourceName : String := "Top.sol"', out)
        self.assertIn('def importedClosureSha256 : String := "' + "ab" * 32 + '"', out)
        self.assertIn('("lib/Base.sol", "' + hashlib.sha256(BASE.encode()).hexdigest() + '")', out)
        self.assertLess(out.index('name := "Base"'), out.index('name := "Top"'))
        self.assertEqual(out.count('SourceItem.pragma "solidity"'), 1)

    def refused(self, files, why, **kw):
        code, out, err = frontend(frozen(files, **kw))
        self.assertNotEqual(code, 0, out)
        self.assertIn(why, err)

    def test_symbol_alias(self):
        top = TOP.replace("import {Base}", "import {Base as B}").replace("is Base", "is B")
        self.refused({"lib/Base.sol": BASE, "Top.sol": top}, "an aliased name is not joined")

    def test_unit_alias(self):
        top = TOP.replace('import {Base} from "./lib/Base.sol";', 'import "./lib/Base.sol" as X;').replace("is Base", "is X.Base")
        self.refused({"lib/Base.sol": BASE, "Top.sol": top}, "an aliased unit is not joined")

    def test_name_collision(self):
        """A free function f in both files: legal overloads apart, one scope once joined."""
        base = BASE + "function f(uint256 x) pure returns (uint256) { return x; }\n"
        top = TOP + "function f(uint256 x, uint256 y) pure returns (uint256) { return x + y; }\n"
        self.refused({"lib/Base.sol": base, "Top.sol": top}, "two top-level declarations are named 'f'")

    def test_file_level_using(self):
        base = HEAD + "library M { function twice(uint256 x) internal pure returns (uint256) { return 2 * x; } }\n" + BASE.replace(HEAD, "")
        top = TOP.replace("contract Top", "using M for uint256;\ncontract Top").replace('import {Base}', 'import {Base, M}')
        self.refused({"lib/Base.sol": base, "Top.sol": top}, "a file-level using-for that is not global")

    def test_changed_source(self):
        self.refused({"lib/Base.sol": BASE, "Top.sol": TOP}, "lib/Base.sol does not match its SHA-256",
                     sha={"lib/Base.sol": "00" * 32})

    def test_unlisted_import(self):
        """solc gets every source by content: an import of a file the closure does not list fails."""
        self.refused({"Top.sol": TOP}, "not found")

    def test_entry_not_listed(self):
        self.refused({"lib/Base.sol": BASE, "Top.sol": TOP}, "is not a source of the closure", entry="Other.sol")

    def test_source_and_closure(self):
        p = subprocess.run([sys.executable, "-I", str(FRONTEND), "x.sol", "--closure", "d", "--contract", "C",
                            "--solc", str(SOLC)], capture_output=True, text=True)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("exactly one of SOURCE and --closure", p.stderr)

    def test_malformed_closure_json(self):
        """closure.json is parsed into typed records: an extra or missing field, a field of another
        type and a digest that is not a SHA-256 are each refused before solc runs."""
        cases = [
            (lambda doc: doc.update(extra=1), "exactly the fields"),
            (lambda doc: doc.pop("remappings"), "exactly the fields"),
            (lambda doc: doc["sources"][0].update(sha256=7), "must be a string"),
            (lambda doc: doc["sources"][0].update(size="1"), "exactly the fields"),
            (lambda doc: doc.update(source_closure_sha256="xyz"), "is not a lowercase SHA-256"),
            (lambda doc: doc.update(remappings=[{"context": "", "prefix": "a/"}]), "exactly the fields"),
        ]
        for edit, why in cases:
            d = frozen({"lib/Base.sol": BASE, "Top.sol": TOP})
            doc = json.loads((d / "closure.json").read_text())
            edit(doc)
            (d / "closure.json").write_text(json.dumps(doc))
            code, out, err = frontend(d)
            self.assertNotEqual(code, 0, out)
            self.assertIn(why, err)
    def test_file_local_pragma(self):
        """A dependency's pragma abicoder v1 applies to its own file: joined, it would apply to every
        file, so a closure whose units differ in it is refused; alike in every unit it joins."""
        base = BASE.replace("pragma solidity ^0.8.20;\n", "pragma solidity ^0.8.20;\npragma abicoder v1;\n")
        self.refused({"lib/Base.sol": base, "Top.sol": TOP}, "differ in the file-local pragma 'abicoder v1'")
        top = TOP.replace("pragma solidity ^0.8.20;\n", "pragma solidity ^0.8.20;\npragma abicoder v1;\n")
        code, out, err = frontend(frozen({"lib/Base.sol": base, "Top.sol": top}))
        self.assertEqual(code, 0, err)
        self.assertEqual(out.count('SourceItem.pragma "abicoder"'), 1, out)
    def test_dependency_contract_not_selected(self):
        """--contract names a contract the entry declares: a dependency's contract is refused."""
        code, out, err = frontend(frozen({"lib/Base.sol": BASE, "Top.sol": TOP}), contract="Base")
        self.assertNotEqual(code, 0, out)
        self.assertIn("'Base' is not a contract the entry Top.sol declares", err)
    def test_unit_without_nodes(self):
        """A source unit of solc's output without its nodes field is refused, never read as empty."""
        import importlib.util

        spec = importlib.util.spec_from_file_location("solc_closure_t", ROOT / "scripts" / "solc_closure.py")
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
        d = frozen({"lib/Base.sol": BASE, "Top.sol": TOP})

        class Refused(Exception):
            pass

        def fail(message):
            raise Refused(message)

        loaded = mod.load(d, fail)
        for nodes in (None, {}):
            ast = {"nodeType": "SourceUnit", "id": 1, "src": "0:0:0"}
            if nodes is not None:
                ast["nodes"] = nodes
            sources = {"Top.sol": {"id": 0, "ast": ast}, "lib/Base.sol": {"id": 1, "ast": {"id": 2, "nodes": []}}}
            with self.assertRaisesRegex(Refused, "has no list of nodes"):
                mod.join(loaded, sources, fail)

if __name__ == "__main__":
    unittest.main()
