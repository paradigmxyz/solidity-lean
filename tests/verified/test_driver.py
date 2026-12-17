"""Run after building VerifiedCompiler. No network or external compiler is needed."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
DRIVER = ROOT / "scripts" / "verified-compiler.py"
SOURCE = ROOT / "examples" / "verified" / "Scale.sol"


def digest(record):
    return hashlib.sha256(record).hexdigest()


def literal(data):
    return f"LiteralData.read {len(data)} 0x{int.from_bytes(data, 'little'):x}"


def prove_rejections(root, source, cases):
    # Do not count a failed tactic, a resource limit or a particular
    # diagnostic as a proof that these four checks evaluate to false.
    outputs = []
    for row in cases:
        init = literal(bytes.fromhex(row["creation"]))
        code = literal(bytes.fromhex(row["runtime"]))
        outputs.append(f"⟨⟨{init}, {code}⟩, ⟨{int(row['gas'])}, {int(row['steps'])}⟩⟩")
    file = root / "Controls.lean"
    file.write_text(
        f"""import VerifiedCompiler.Compiler
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
def src : Harvest.Bytes := {literal(source)}
def outputs : List Harvest.Driver.Proposal := [{", ".join(outputs)}]
example : outputs.all (fun y => !(VerifiedCompiler.check .word src 0 0 [] y)) = true := by
  decide +kernel
""",
        encoding="utf-8",
    )
    subprocess.run(
        ["lake", "env", "lean", "-j1", "-M6150", "-s65536", file],
        cwd=ROOT,
        check=True,
        timeout=1200,
    )


def invoke(*args, ok=True):
    run = subprocess.run([sys.executable, "-I", DRIVER, *args], cwd=ROOT, capture_output=True, text=True)
    if ok and run.returncode:
        raise AssertionError(run.stderr)
    if not ok and (run.returncode != 1 or "not certified:" not in run.stderr):
        raise AssertionError((run.returncode, run.stdout, run.stderr))
    return run


class Driver(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_emit_and_replay(self):
        folder = self.root / "example"
        pin = invoke("emit", "word", SOURCE, folder).stdout.strip()
        raw = (folder / "manifest.json").read_bytes()
        self.assertEqual(pin, digest(raw))
        data = json.loads(raw)
        self.assertEqual(data["source_sha256"], digest(SOURCE.read_bytes()))
        self.assertEqual(data["mode"], "emit")
        self.assertEqual(pin, invoke("replay", "word", SOURCE, folder, "--pin", pin).stdout.strip())

        changed = self.root / "Edited.sol"
        changed.write_bytes(SOURCE.read_bytes() + b"\n")
        for profile, path in [("word", changed), ("arithmetic", SOURCE)]:
            error = invoke("replay", profile, path, folder, "--pin", pin, ok=False)
            self.assertIn("source, profile or statement mismatch", error.stderr)

        # Even a replacement issuer can supply a new manifest digest. Rebuild
        # the literal proof text as well, so only the kernel can reject it.
        proof = (folder / "Result.lean").read_text("utf-8")
        cases = []
        for field in ("creation", "runtime", "gas", "steps"):
            with self.subTest(field=field):
                swapped = self.root / field
                swapped.mkdir()
                forged = data.copy()
                if field in ("creation", "runtime"):
                    raw_bytes = bytes.fromhex(data[field])
                    changed = bytes([raw_bytes[0] ^ 1]) + raw_bytes[1:]
                    forged[field] = changed.hex()
                    old = literal(raw_bytes)
                    new = literal(changed)
                else:
                    forged[field] += 1
                    old = f"⟨{data['gas']}, {data['steps']}⟩"
                    new = f"⟨{forged['gas']}, {forged['steps']}⟩"
                self.assertEqual(proof.count(old), 1)
                text = proof.replace(old, new).encode()
                (swapped / "Result.lean").write_bytes(text)
                forged["proof_sha256"] = digest(text)
                altered = (json.dumps(forged, sort_keys=True, separators=(",", ":")) + "\n").encode()
                (swapped / "manifest.json").write_bytes(altered)
                bad = invoke("replay", "word", SOURCE, swapped, "--pin", digest(altered), ok=False)
                self.assertIn("Lean did not accept", bad.stderr)
                cases.append(forged)
        self.assertEqual(len(cases), 4)
        prove_rejections(self.root, SOURCE.read_bytes(), cases)

        with (folder / "Result.lean").open("ab") as proof:
            proof.write(b"\n")
        error = invoke("replay", "word", SOURCE, folder, "--pin", pin, ok=False)
        self.assertIn("proof text mismatch", error.stderr)

        # A command to check these bytes must not succeed by silently
        # switching to the verified compiler's different fallback bytes.
        init = self.root / "init.hex"
        code = self.root / "code.hex"
        init.write_text("00")
        code.write_text("00")
        out = self.root / "different"
        bad = invoke("check", "word", SOURCE, out, "--creation", init, "--runtime", code,
                     "--gas", "1000000", "--steps", "8000", ok=False)
        self.assertIn("Lean did not accept", bad.stderr)
        self.assertFalse(out.exists())

    def test_replay_checks_untrusted_tree(self):
        # Exact byte pair built for Probe.sol with solar ae1e2218, Osaka,
        # optimizer enabled, 200 runs. No compiler is needed in the test.
        src = self.root / "Probe.sol"
        src.write_bytes(b"""contract Credit {
    uint256 public amount;
    function record(uint256 value) external { amount = value; }
}
""")
        code = self.root / "code.hex"
        init = self.root / "init.hex"
        runtime = (
            "346025575f3560e01c80632c16cd8a146029578063aa8c217c036025575f545f5260205f"
            "f35b5f5ffd5b602436106025576004355f5500fea2646970667358221220f3044b34a326"
            "f029df83ff67d538a395b7d80ce13b897106207b18c46f18318265736f6c61727819302e"
            "332e312d6465762b636f6d6d69742e6165316532323138004b"
        )
        code.write_text(runtime)
        init.write_text("34600d5760858060115f395ff35b5f5ffd" + runtime)
        folder = self.root / "result"
        created = invoke("check", "scalar", src, folder, "--creation", init, "--runtime", code,
                         "--gas", "1000000", "--steps", "8000")
        pin = created.stdout.strip()
        self.assertEqual(invoke("replay", "scalar", src, folder, "--pin", pin).stdout.strip(), pin)

        manifest = folder / "manifest.json"
        record = json.loads(manifest.read_bytes())
        self.assertTrue(record["guide"][0].startswith("Q "))
        # Replace the source dispatch tree by an unconditional failure,
        # including in the proof text. Authenticate the changed manifest.
        record["guide"][0] = "R"
        proof = folder / "Result.lean"
        lines = proof.read_text("utf-8").splitlines(keepends=True)
        for i, line in enumerate(lines):
            if line.startswith("def x : Tree :="):
                lines[i] = "def x : Tree := (.halt .refuse)\n"
                break
        else:
            self.fail("expected the source tree")
        text = "".join(lines).encode()
        proof.write_bytes(text)
        record["proof_sha256"] = digest(text)
        raw = (json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n").encode()
        manifest.write_bytes(raw)
        bad = invoke("replay", "scalar", src, folder, "--pin", digest(raw), ok=False)
        self.assertIn("Lean did not accept", bad.stderr)

        # A node token cannot provide Lean syntax.
        record["guide"][0] = "P ufoo) n1"
        raw = (json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n").encode()
        manifest.write_bytes(raw)
        bad = invoke("replay", "scalar", src, folder, "--pin", digest(raw), ok=False)
        self.assertIn("bad operator", bad.stderr)

    def test_source_outside_profile(self):
        src = self.root / "Other.sol"
        src.write_text("contract Other { fallback() external payable {} }\n")
        out = self.root / "blocked"
        refused = invoke("emit", "word", src, out, ok=False)
        self.assertIn("outside the selected profile", refused.stderr)
        self.assertFalse(out.exists())


if __name__ == "__main__":
    unittest.main()
