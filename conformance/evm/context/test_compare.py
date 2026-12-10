"""Refusing unit tests of compare.py (standard library only).

    python3 -m unittest conformance/evm/context/test_compare.py

Each defect that would let a row pass without a complete observation has a test that compare.py
refuses it: null and malformed results, storage away from the case's slots, malformed hex,
words of 2^256 or more, and environment-probe outputs that do not hold every word, whether the
gate expects equality or a control requires a word to differ.
"""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import compare  # noqa: E402

SLOTS = ["0x0", "0x1"]


def probe_output(changed: dict[str, int] | None = None) -> str:
    changed = changed or {}
    words = [changed.get(name, i) for i, name in enumerate(compare.ENV_NAMES)]
    return "0x" + "".join(format(w, "064x") for w in words)


def result(output: str, success: bool = True, **fields) -> dict:
    r = {"success": success, "output": output,
         "logs": [{"topics": ["0x2000"], "data": "0x"}],
         "storage": [["0x0", "0x7"], ["0x1", "0x2000"]]}
    r.update(fields)
    return r


def row(id: str, res: dict | None, written: list[str] | None = None) -> dict:
    return {"id": id, "result": res, "written": ["0x1"] if written is None else written}


def run_compare(model: list[dict], reference: list[dict], *args: str) -> tuple[int, dict]:
    with tempfile.TemporaryDirectory() as d:
        p = Path(d)
        cases = [{"id": r["id"], "label": "env/x" if r["id"].startswith("env-") else "f/x",
                  "caller": "0x2000", "gas": "0x0", "slots": SLOTS} for r in model]
        for name, rows in (("cases", cases), ("model", model), ("reference", reference)):
            (p / f"{name}.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
        done = subprocess.run(
            [sys.executable, "-I", str(HERE / "compare.py"), str(p / "cases.jsonl"),
             str(p / "model.jsonl"), str(p / "reference.jsonl"), str(p / "summary.json"),
             *args], capture_output=True, text=True)
        out = p / "summary.json"
        return done.returncode, json.loads(out.read_text()) if out.exists() else {}


def differ(model: list[dict], reference: list[dict], *words: str) -> tuple[int, dict]:
    args = ["--expect", "differ"]
    for w in words:
        args += ["--require", w]
    return run_compare(model, reference, *args)


class Accepts(unittest.TestCase):
    def test_equal_complete_rows(self):
        rows = [row("env-0000", result(probe_output())), row("abc-00000", result("0x"))]
        self.assertEqual(run_compare(rows, rows)[0], 0)

    def test_revert_is_an_observation(self):
        rows = [row("abc-00000", result("0x", success=False, logs=[]), written=[]),
                row("env-0000", result("0x", success=False, logs=[]), written=[])]
        self.assertEqual(run_compare(rows, rows)[0], 0)

    def test_control_with_the_required_word(self):
        model = [row("env-0000", result(probe_output()))]
        ref = [row("env-0000", result(probe_output({"callvalue": 99})))]
        self.assertEqual(differ(model, ref, "callvalue")[0], 0)


class Refuses(unittest.TestCase):
    def test_another_word_than_the_required(self):
        model = [row("env-0000", result(probe_output()))]
        ref = [row("env-0000", result(probe_output({"callvalue": 99})))]
        self.assertEqual(differ(model, ref, "origin")[0], 1)

    def test_differ_without_require(self):
        rows = [row("env-0000", result(probe_output()))]
        self.assertEqual(differ(rows, rows)[0], 2)

    def test_null_rows(self):
        good = [row("abc-00000", result("0x"))]
        null = [{"id": "abc-00000", "result": None, "written": [], "error": "KeyError: x"}]
        self.assertEqual(run_compare(good, null)[0], 1)
        self.assertEqual(run_compare(null, null)[0], 1)

    def test_control_with_a_null_row(self):
        model = [row("env-0000", result(probe_output())), row("abc-00000", None, [])]
        ref = [row("env-0000", result(probe_output({"callvalue": 99}))),
               row("abc-00000", None, [])]
        self.assertEqual(differ(model, ref, "callvalue")[0], 1)

    def test_storage_away_from_the_slots(self):
        rows = [row("abc-00000", result("0x", storage=[["0x0", "0x7"]]))]
        self.assertEqual(run_compare(rows, rows)[0], 1)

    def test_missing_written(self):
        rows = [{"id": "abc-00000", "result": result("0x")}]
        self.assertEqual(run_compare(rows, rows)[0], 1)

    def test_no_cases(self):
        self.assertEqual(run_compare([], [])[0], 1)

    # A successful probe run must return every word.
    def test_control_with_an_empty_probe_output(self):
        model = [row("env-0000", result(probe_output()))]
        ref = [row("env-0000", result("0x"))]
        code, summary = differ(model, ref, "balance-cost:caller", "balance-cost:self")
        self.assertEqual(code, 1)
        self.assertEqual(summary["env_words"], {})

    def test_control_with_a_short_probe_output(self):
        model = [row("env-0000", result(probe_output()))]
        ref = [row("env-0000", result(probe_output()[:-64]))]
        self.assertEqual(differ(model, ref, "gas-left-end")[0], 1)

    def test_matching_short_probe_outputs(self):
        rows = [row("env-0000", result("0x01"))]
        self.assertEqual(run_compare(rows, rows)[0], 1)

    def test_matching_long_probe_outputs(self):
        rows = [row("env-0000", result(probe_output() + "00" * 32))]
        self.assertEqual(run_compare(rows, rows)[0], 1)

    # Hex must be strict, and words below 2^256.
    def test_hex_helper(self):
        for value in ("0x+f", "0x f", "0x_f", "0x-1", "0xf", "0X00", "00", "0x0g", 0, None):
            self.assertFalse(compare._hex(value), value)
        for value in ("0x", "0x00", "0xAbCd"):
            self.assertTrue(compare._hex(value), value)
        for value in ("0x", "0x+1", "0x 1", "0x1_0", hex(2**256), -1):
            self.assertFalse(compare._hex(value, word=True), value)
        for value in ("0x0", "0x1", hex(2**256 - 1), "0x00" + "f" * 64):
            self.assertTrue(compare._hex(value, word=True), value)

    def test_malformed_output(self):
        for output in ("0x+f", "0x f", "0x0"):
            rows = [row("abc-00000", result(output))]
            self.assertEqual(run_compare(rows, rows)[0], 1, output)

    def test_257_bit_storage_value(self):
        rows = [row("abc-00000", result("0x", storage=[["0x0", hex(2**256)], ["0x1", "0x0"]]))]
        self.assertEqual(run_compare(rows, rows)[0], 1)

    def test_257_bit_storage_key(self):
        rows = [row("abc-00000", result("0x", storage=[["0x0", "0x7"], [hex(2**256), "0x0"]]))]
        self.assertEqual(run_compare(rows, rows)[0], 1)

    def test_257_bit_topic(self):
        rows = [row("abc-00000", result("0x", logs=[{"topics": [hex(2**256)], "data": "0x"}]))]
        self.assertEqual(run_compare(rows, rows)[0], 1)

    def test_malformed_log_data_and_written(self):
        rows = [row("abc-00000", result("0x", logs=[{"topics": [], "data": "0x f"}]))]
        self.assertEqual(run_compare(rows, rows)[0], 1)
        rows = [row("abc-00000", result("0x"), written=[hex(2**256)])]
        self.assertEqual(run_compare(rows, rows)[0], 1)


if __name__ == "__main__":
    unittest.main()
