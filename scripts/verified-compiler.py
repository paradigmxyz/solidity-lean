#!/usr/bin/env python3
"""Emit, build or check an exact creation/runtime pair using a verified source profile."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
PROFILES = ("word", "scalar", "arithmetic", "packed", "product", "indexed", "keyed", "nested", "vector")
VERSION = "verified-compiler-v1"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(record):
    return (json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n").encode()


def decode(value, limit):
    require(isinstance(value, str) and len(value) <= 2 * limit, "object too large")
    require(re.fullmatch(r"(?:[0-9a-f]{2})+", value), "expected even-length lowercase hex")
    return bytes.fromhex(value)


def budget(value):
    require(type(value) is int and 0 <= value < 2**64, "expected a 64-bit unsigned budget")
    return value


def lean(args):
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT")}
    env["LEAN_NUM_THREADS"] = "1"
    cmd = ["lake", "env", "lean", "-j1", "-M6150", "-s65536", *args]
    child = subprocess.run(cmd, cwd=ROOT, capture_output=True, env=env, timeout=1200)
    if child.returncode:
        sys.stderr.buffer.write(child.stdout[:4096] + child.stderr[:4096])
        raise ValueError("Lean did not accept this run")
    return child.stdout.decode("utf-8")


def literal(data: bytes) -> str:
    """Lean's framed little-endian byte list. Length keeps trailing zeroes."""
    return f"LiteralData.read {len(data)} 0x{int.from_bytes(data, 'little'):x}"


PAIRS = {
    "scalar": "(generator scalarFile) (fast scalarFile) guesses",
    "arithmetic": "(Width.Path.target (Width.Path.allWidths false)) " * 2 + "(fun v => guesses v.core)",
    "packed": "(Packing.optimize (Width.Path.allWidths false)) " * 2 + "(fun v => guesses v.toWidth.core)",
    "product": "Product.compiler Product.compiler (fun v => VerifiedCompiler.Alternatives.hints (v.methods.map (·.args)))",
}


# Only these names can cross from the manifest into an operator position.
OPERATORS = {
    "u": {"inv", "isZero", "clz"},
    "b": set("add mul sub div sdiv mod smod signextend lt gt slt sgt eq band bor bxor byte shl shr sar".split()),
    "t": {"addmod", "mulmod"},
}


def tree_text(raw, effect):
    """Decode a prefix tree as closed constructors, not arbitrary Lean syntax."""
    require(isinstance(raw, str) and 0 < len(raw) <= 1048576, "bad guide size")
    tokens = iter(raw.split(" "))

    def take():
        atom = next(tokens, None)
        require(atom, "short guide")
        return atom

    def number(s, bound):
        require(re.fullmatch("[0-9]{1,78}", s), "bad numeric guide field")
        value = int(s)
        require(value < bound and str(value) == s, "out-of-range guide field")
        return value

    def register(s):
        return f"⟨{number(s, 65536)},by decide⟩"

    def signal():
        token = take()
        kind, value = token[0], token[1:]
        if kind == "a":
            return f"(.arg {register(value)})"
        if kind == "n":
            return f"(.literal {number(value, 2**256)})"
        # Only an unqualified operator constructor is allowed.
        require(kind in "ubt" and value in OPERATORS.get(kind, ()), "bad operator")
        name, count = {"u": ("unary", 1), "b": ("binary", 2), "t": ("triple", 3)}[kind]
        operands = " ".join(signal() for _ in range(count))
        return f"(.{name} .{value} {operands})"

    def signals(s):
        return "[" + ",".join(signal() for _ in range(number(s, 65537))) + "]"

    def branch():
        token = take()
        if token == "Q":
            tag = "branch" if effect else "ask"
            return f"(.{tag} {signal()} {branch()} {branch()})"
        if effect and token in ("Ltrue", "Lfalse"):
            return f"(.read {token[1:]} {signal()} {register(take())} {branch()})"
        if effect and token in ("Strue", "Sfalse"):
            return f"(.write {token[1:]} {signal()} {signal()} {branch()})"
        if effect and token.startswith("D"):
            return f"(.digest {signals(token[1:])} {register(take())} {branch()})"
        tag = "finish" if effect else "halt"
        if token == "R":
            return f"(.{tag} .refuse)"
        if token == "P":
            return f"(.{tag} (.panic {signal()}))"
        require(token.startswith("G"), "bad guide node")
        return f"(.{tag} (.give {signals(token[1:])}))"

    text = branch()
    require(next(tokens, None) is None, "extra guide nodes")
    return text


def guide(profile, stage, source, init, code, gas, steps):
    files = []
    for name, data in (("Source.sol", source), ("Creation.bin", init), ("Runtime.bin", code)):
        path = stage / name
        path.write_bytes(data)
        files.append(str(path))
    values = lean(["--run", "VerifiedCompiler/Guide.lean", profile, *files, str(gas), str(steps)])
    return values.splitlines()


def guided(profile, rows):
    require(isinstance(rows, list) and len(rows) == (1 if profile == "indexed" else 2), "guide arity")
    effect = profile == "vector"
    decls = ["open LedgerVM LedgerVM.Language Harvest"]
    for name, data in zip("xy", rows):
        ty = "EffectTree.Plan" if effect else "Tree"
        decls.append(f"def {name} : {ty} := {tree_text(data, effect)}")
    if profile in PAIRS:
        rule = f"paired {PAIRS[profile]} rfl x y"
        goals = 5
    else:
        rule, goals = {
            "indexed": ("indexed x", 2),
            "keyed": ("keyed x y", 2),
            "nested": ("nestedKeys x y", 2),
            "vector": ("array x y", 6),
        }[profile]
    proof = "VerifiedCompiler.Steps." + rule + "\n    " + " ".join(["(by decide +kernel)"] * goals)
    return "\n".join(decls) + "\n\n", proof


def proof_source(profile, source, mode, init, code, gas, steps, cuts=None) -> bytes:
    # Byte strings and optional intermediate trees are data. Only the fixed
    # driver templates may produce declarations, proof terms and commands.
    search = "800 200 [output]" if mode == "check" else "0 0 []"
    decls = ""
    term = "VerifiedCompiler.certify (by decide +kernel)"
    if cuts:
        require(mode == "check" and profile != "word", "unexpected guide")
        decls, term = guided(profile, cuts)
    return f"""import VerifiedCompiler.Compiler

set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
namespace Example

def source : Harvest.Bytes := {literal(source)}
def output : Harvest.Driver.Proposal :=
  ⟨⟨{literal(init)}, {literal(code)}⟩, ⟨{gas}, {steps}⟩⟩

{decls}theorem checked : VerifiedCompiler.Claim .{profile} source {search} output :=
  {term}

#print axioms checked
end Example
""".encode()


def unique_fields(fields):
    obj = {}
    for key, value in fields:
        require(key not in obj, "duplicate compiler output field")
        obj[key] = value
    return obj


def optimized(source, args, stage):
    # Keep the same snapshot for both compilers. A submitted certificate
    # cannot select an executable, a file to read or compiler options.
    require(args.solar.is_absolute(), "expected an absolute path to solar")
    request = {
        "language": "Solidity",
        "sources": {"Probe.sol": {"content": source.decode("utf-8")}},
        "settings": {
            "evmVersion": "osaka",
            "optimizer": {"enabled": True, "runs": 200},
            "outputSelection": {"*": {"*": [
                "evm.bytecode.object", "evm.deployedBytecode.object", "evm.methodIdentifiers", "abi",
            ]}},
        },
    }
    run = subprocess.run(
        [args.solar, "-j1", "-Zvalidate-ir=true", "--no-import-callback", "--standard-json"],
        cwd=stage, input=canonical(request), capture_output=True, timeout=120,
    )
    require(run.returncode == 0, "solar exited unsuccessfully")
    reply = json.loads(run.stdout, object_pairs_hook=unique_fields)
    require(isinstance(reply, dict), "expected a standard JSON response")
    errors = reply.get("errors", [])
    require(isinstance(errors, list) and all(
        isinstance(e, dict) and e.get("severity") in ("warning", "info") for e in errors
    ), "solar reported an error")
    contracts = reply.get("contracts")
    require(isinstance(contracts, dict) and set(contracts) == {"Probe.sol"}
            and isinstance(contracts["Probe.sol"], dict)
            and set(contracts["Probe.sol"]) == {args.contract}, "expected the selected contract alone")
    evm = contracts["Probe.sol"][args.contract]["evm"]
    return evm["bytecode"]["object"], evm["deployedBytecode"]["object"]


def artifact(source, args, stage):
    if args.mode == "build":
        init, code = optimized(source, args, stage)
        # Same format, theorem and replay path as a supplied pair.
        return "check", init, code, args.gas, args.steps, []
    if args.mode == "emit":
        # The emitter reads the same snapshot as the kernel, even if the
        # caller changes the input file concurrently.
        src = stage / "Source.sol"
        src.write_bytes(source)
        data = lean(["--run", "VerifiedCompiler/Emit.lean", args.profile, str(src)])
        init, code, gas, steps = data.splitlines()
        return args.mode, init, code, int(gas), int(steps), []
    if args.mode == "check":
        return (
            args.mode,
            args.creation.read_text("ascii").strip(),
            args.runtime.read_text("ascii").strip(),
            args.gas,
            args.steps,
            [],
        )
    raw = (args.directory / "manifest.json").read_bytes()
    require(sha(raw) == args.pin, "manifest differs from the independent pin")
    record = json.loads(raw)
    require(type(record) is dict and record.get("mode") in ("emit", "check"), "bad manifest")
    return (
        record["mode"], record["creation"], record["runtime"], record["gas"], record["steps"],
        record.get("guide", []),
    )


def verify(args):
    source = args.source.read_bytes()
    with tempfile.TemporaryDirectory(prefix="verified-") as root:
        stage = Path(root)
        mode, init, code, gas, steps, cuts = artifact(source, args, stage)
        replay = args.mode == "replay"
        creation, runtime = decode(init, 49152), decode(code, 24576)
        budget(gas)
        budget(steps)
        if not replay and mode == "check" and args.profile != "word":
            cuts = guide(args.profile, stage, source, creation, runtime, gas, steps)
        proof = proof_source(args.profile, source, mode, creation, runtime, gas, steps, cuts)
        manifest = canonical(
            {
                "version": VERSION,
                "profile": args.profile,
                "mode": mode,
                "source_sha256": sha(source),
                "proof_sha256": sha(proof),
                **({"guide": cuts} if cuts else {}),
                "creation": init,
                "runtime": code,
                "gas": gas,
                "steps": steps,
            }
        )
        if replay:
            require(sha(manifest) == args.pin, "source, profile or statement mismatch")
            require((args.directory / "Result.lean").read_bytes() == proof, "proof text mismatch")
        else:
            require(not args.directory.exists(), "use a new output directory")

        # Compile only a locally reconstructed file. Do not import a supplied
        # module or execute the Result.lean in a submitted certificate.
        path = stage / "Result.lean"
        path.write_bytes(proof)
        log = lean([str(path)])
        found = re.fullmatch(r"'Example\.checked' depends on axioms: \[([^\]]+)\]", log.strip())
        require(found and set(found[1].split(", ")) <= AXIOMS, "unexpected axiom report")
        if not replay:
            args.directory.mkdir()
            (args.directory / "Result.lean").write_bytes(proof)
            (args.directory / "manifest.json").write_bytes(manifest)
        print(sha(manifest))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    for mode in ("emit", "build", "check", "replay"):
        sub = commands.add_parser(mode)
        sub.add_argument("profile", choices=PROFILES)
        sub.add_argument("source", type=Path)
        sub.add_argument("directory", type=Path, help="output directory, or input directory for replay")
        if mode == "check":
            sub.add_argument("--creation", type=Path, required=True, help="lowercase hex file, no 0x")
            sub.add_argument("--runtime", type=Path, required=True, help="lowercase hex file, no 0x")
        if mode == "build":
            sub.add_argument("--solar", type=Path, required=True, help="trusted absolute compiler path")
            sub.add_argument("--contract", required=True, help="single contract to compile")
        if mode in ("build", "check"):
            sub.add_argument("--gas", type=int, required=True)
            sub.add_argument("--steps", type=int, required=True)
        if mode == "replay":
            sub.add_argument("--pin", required=True, help="independently recorded manifest SHA-256")
    try:
        verify(parser.parse_args())
    except (OSError, ValueError, KeyError, TypeError, RecursionError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"not certified: {error}\n")


if __name__ == "__main__":
    main()
