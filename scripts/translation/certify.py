#!/usr/bin/env -S python3 -I
"""Record one translation, then replay its pinned inputs in a new Lean process."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
SHA = r"[0-9a-f]{64}"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON field")
    return result


def compact(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                      allow_nan=False).encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    sha = hashlib.sha256()
    with path.open("rb") as f:
        while block := f.read(1024 * 1024):
            sha.update(block)
    return sha.hexdigest()


def positive(n):
    return type(n) is int and n > 0


def validate_witness(witness, creation):
    """A negative receipt must describe the complete, canonically encoded input and observation."""
    def uint(n, bits):
        return type(n) is int and 0 <= n < 1 << bits

    def word(s, bits=256):
        return isinstance(s, str) and re.fullmatch(r"0|[1-9][0-9]{0,77}", s) and uint(int(s), bits)

    def slots(xs):
        require(isinstance(xs, list), "invalid storage")
        keys = set()
        for pair in xs:
            require(isinstance(pair, list) and len(pair) == 2 and all(map(word, pair))
                    and pair[0] not in keys, "invalid or duplicate slot")
            keys.add(pair[0])

    def data(xs):
        return isinstance(xs, list) and all(uint(x, 8) for x in xs)

    require(isinstance(witness, dict), "missing violation")
    if set(witness) == {"creation"}:
        item = witness["creation"]
        require(creation and isinstance(item, dict) and set(item) == {"clause", "storage"}
                and item["clause"] in ("invariant", "postcondition"), "invalid constructor violation")
        slots(item["storage"])
        return
    require(set(witness) == {"index", "input", "result"} and uint(witness["index"], 32),
            "invalid violation")
    inp, out = witness["input"], witness["result"]
    require(isinstance(inp, dict) and set(inp) == {"sender", "selector", "value", "args", "storage"}
            and word(inp["sender"], 160) and uint(inp["selector"], 32) and word(inp["value"])
            and isinstance(inp["args"], list) and all(map(word, inp["args"])), "invalid call witness")
    require(isinstance(out, dict) and set(out) == {"blocks", "reserve", "success", "output", "logs", "slots"}
            and uint(out["blocks"], 32) and word(out["reserve"]) and type(out["success"]) is bool
            and data(out["output"]) and isinstance(out["logs"], list), "invalid result witness")
    slots(inp["storage"])
    slots(out["slots"])
    for log in out["logs"]:
        require(isinstance(log, list) and len(log) == 2 and isinstance(log[0], list)
                and len(log[0]) <= 4 and all(map(word, log[0])) and data(log[1]), "invalid log")


def check_report(r, code, *, verifying, compile_bytes=False):
    """Require the single-shard replay AND companion, not just a success marker."""
    refuted = code == 3
    require(code in (0, 3) and r["ok"] is (not refuted)
            and r["result"] == ("policy_refuted" if refuted else "translation_replayed")
            and "error" not in r, "unexpected checker exit or verdict")
    require(r["lean"] == "4.35.0", "unexpected Lean version")
    store = r["store"]
    require(store["verified_store"] is verifying, "wrong store mode")
    for k in ("inputs_sha256", "manifest_sha256", "final_olean_sha256", "proof_sha256"):
        require(re.fullmatch(SHA, store[k]), f"invalid {k}")
    body = r["binding"]["body"]
    require(digest(compact(body)) == r["binding"]["sha256"], "binding digest mismatch")
    require(body["axioms"] == AXIOMS and type(body["trusted_theorem_skips"]) is int
            and body["trusted_theorem_skips"] == 0, "unexpected axioms or trusted skips")
    c, p = r["constants"], r["proofs"]
    require(positive(c) and positive(p) and p <= c and positive(body["proofs"])
            and positive(body["constants"]) and (c, p) == (body["constants"], body["proofs"]),
            "invalid replay counts")
    require(re.fullmatch(
        rf"STATEMENT_SHA256 {SHA}\n"
        r"COMPANION Translation\.Batch\.satisfiable : Translation\.Batch\.Satisfiable\n"
        rf"CLOSURE {c} constants, [1-9][0-9]* groups\n"
        r"AXIOMS \[Classical\.choice, Quot\.sound, propext\]\n"
        rf"SHARD 0 1 {p} theorem proofs to check\n"
        rf"REPLAYED {c} constants, {p} theorem proofs, of the closure of "
        r"Translation\.Batch\.final \(shard 0 of 1\)\n", r["replay"]), "incomplete replay")

    request, = r["requests"]
    leaf, = body["leaves"]
    subject = leaf["subject"]
    reported = {k: v for k, v in request.items() if k not in ("kernel_ms", "search_ms", "runtime_hex")}
    require(compact(reported) == compact(subject), "request differs from bound claim")
    for k in ("request", "statement", "source", "source_closure", "runtime", "compiler_binary"):
        require(re.fullmatch(SHA, subject[k]), f"invalid subject {k}")
    require(leaf["final"] == f"Translation.r{subject['request']}.final"
            and len(leaf["stages"]) == subject["rows"] and positive(subject["rows"])
            and subject["tree_clean"] is True and re.fullmatch("[a-f0-9]{40}", subject["compiler_commit"]),
            "unexpected theorem, stages or compiler provenance")
    linked = subject.get("route") == "linked"
    require(("linking" in subject) == linked, "inconsistent linking mode")
    if linked:
        require(subject.get("creation") and positive(subject["gas_bound"])
                and re.fullmatch(SHA, subject["linking"]["template_sha256"])
                and subject["linking"]["bindings"] and not refuted, "incomplete linked deployment")
    require(("counterexample" in subject) == refuted, "counterexample/verdict mismatch")
    if refuted:
        witness = subject["counterexample"]
        require(subject.get("policy"), "refutation without a policy")
        validate_witness(witness, subject["creation"])

    # Rebuild the canonical single-request pin. Do not take it from the received store.
    sha = subject["request"]
    ref = {"file": f"objects/{sha}/certify_request.json", "sha256": sha}
    if "source_reader" in subject:
        require(subject["source_reader"] in ("G0", "G1"), "unknown source reader")
        ref["sourceText"] = True
    if "inference" in subject:
        ref["hints"] = subject["inference"]
    if refuted:
        ref["violation"] = witness
    require(digest(compact([ref]) + b"\n") == store["inputs_sha256"], "inconsistent input pin")

    require(("runtime_hex" in request) == (compile_bytes and not refuted), "wrong bytecode mode")
    if "runtime_hex" in request:
        runtime = bytes.fromhex(request["runtime_hex"])
        require(positive(subject["gas_bound"]) and runtime.hex() == request["runtime_hex"]
                and positive(subject["bytes"]) and len(runtime) == subject["bytes"]
                and digest(runtime) == subject["runtime"],
                "missing gas bound or incorrect runtime")
        return runtime
    return None


def absolute_tool(name):
    value = os.environ.get(name, "")
    require(os.path.isabs(value) and Path(value).is_file() and os.access(value, os.X_OK),
            f"set {name} to an absolute executable path")
    return value


def checker(store):
    if "TRANSLATION_CHECKER" in os.environ or "TRANSLATION_CHECKER_SHA256" in os.environ:
        root = Path(os.environ.get("TRANSLATION_CHECKER", ""))
        pin = os.environ.get("TRANSLATION_CHECKER_SHA256", "")
        require(root.is_absolute() and re.fullmatch(SHA, pin), "need absolute checker and external checker pin")
        directory = root.resolve(strict=True)
        require(not store.is_relative_to(directory) and not directory.is_relative_to(store),
                "overlapping checker and proof store")
        # This launcher is part of the trusted checkout. The capsule loader checks
        # the actual binaries and import graph before either child can run.
        return [sys.executable, "-I", str(Path(__file__).resolve().with_name("checker_lock.py")),
                "run", str(directory), pin]
    if "LEAN" in os.environ:
        cmd = [absolute_tool("LEAN")]
        require(not Path(cmd[0]).resolve().is_relative_to(store), "refuse checker executable from store")
        for item in os.environ.get("LEAN_PATH", "").split(os.pathsep):
            path = Path(item).resolve()
            require(os.path.isabs(item) and not path.is_relative_to(store)
                    and not store.is_relative_to(path), "need trusted absolute LEAN_PATH outside store")
    else:
        require("LEAN_PATH" not in os.environ, "unset LEAN_PATH for Lake or supply LEAN explicitly")
        cmd = ["lake", "env", "lean"]
    memory = os.environ.get("LEAN_MEMORY_MB", "13600")
    require(re.fullmatch("[1-9][0-9]*", memory), "invalid LEAN_MEMORY_MB")
    return cmd + ["-j1", "-s65536", "-M" + memory, "-Dbackward.do.legacy=true",
                  "--run", "Certify/Translation/Main.lean"]


def run(cmd, *args):
    # Only invoke trusted checker code from this checkout, never code from the store.
    env = dict(os.environ, LEAN_NUM_THREADS="1", CERTIFY_SKIP_BUILD="1")
    if cmd[0] == env.get("LEAN"):
        # findSysroot otherwise shells out to "lean" on PATH even with an
        # explicit executable. Never silently substitute a different sysroot.
        env["LEAN_SYSROOT"] = str(Path(cmd[0]).resolve().parent.parent)
    proc = subprocess.run([*cmd, *args], cwd=ROOT, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, env=env)
    try:
        report = json.loads(proc.stdout.decode(), object_pairs_hook=unique)
    except ValueError as e:
        raise ValueError(f"{args[0]} exited {proc.returncode}, invalid checker JSON: {e}") from e
    if proc.returncode not in (0, 3):
        raise ValueError(f"{args[0]} exited {proc.returncode}: {report.get('error', 'no verdict')}")
    return report, proc.returncode


def verify(cmd, store, pin):
    require(re.fullmatch(SHA, pin), "expected an external lowercase inputs SHA-256")
    report, code = run(cmd, "verify", str(store), pin)
    check_report(report, code, verifying=True)
    require(report["store"]["inputs_sha256"] == pin, "verified different inputs")
    return report


def receipt(report, mode):
    subject = report["requests"][0]
    body = report["binding"]["body"]
    keys = ("contract", "request", "source", "source_closure", "statement", "runtime",
            "bytes", "gas_bound", "rows", "selectors", "optimization", "evm_version",
            "creation", "compiler_commit")
    summary = {k: subject[k] for k in keys}
    summary["compiler_binary"] = subject["compiler_binary"]
    summary["arguments"] = body["leaves"][0]["arguments"]
    summary["proof_sha256"] = report["store"]["proof_sha256"]
    summary.update({k: subject[k] for k in ("source_reader", "policy", "counterexample", "linking") if k in subject})
    if subject.get("tracked_invariants"):
        summary["invariant_domain"] = "histories whose successes match a policy method and meet its requirements"
    if "TRANSLATION_CHECKER_SHA256" in os.environ:
        summary["checker_sha256"] = os.environ["TRANSLATION_CHECKER_SHA256"]
    return dict(summary, mode=mode, ok=report["ok"], result=report["result"],
                final_olean_sha256=report["store"]["final_olean_sha256"],
                inputs_sha256=report["store"]["inputs_sha256"], verified_store=True,
                manifest_sha256=report["store"]["manifest_sha256"], scope=report["scope"],
                binding_sha256=report["binding"]["sha256"],
                proofs=body["proofs"], axioms=body["axioms"], trusted_theorem_skips=body["trusted_theorem_skips"])


def record(args, options):
    for key in ("CERTIFY_ALLOW_UNPINNED", "CERTIFY_ALLOW_FOREIGN_SOLAR", "CERTIFY_WRAP",
                "CERTIFY_EXAMPLES", "CERTIFY_PIN_BASE"):
        require(key not in os.environ, f"unset {key} for translation")
    if "SOLIDITY_LEAN_DIR" in os.environ:
        workspace = Path(os.environ["SOLIDITY_LEAN_DIR"])
        require(workspace.is_absolute() and workspace.is_dir() and workspace.resolve() != ROOT,
                "expected an absolute, separate pinned exporter workspace")
    driver = absolute_tool("SOLAR_CERTIFY")
    compiler = file_digest(Path(absolute_tool("SOLAR")))
    absolute_tool("SOLC")
    source = args.source.resolve(strict=True)
    require(source.is_file() or source.is_dir(), "expected a Solidity file or closure")
    single = source.is_file()
    origin = file_digest(source) if single else json.loads(
        (source / "closure.json").read_bytes(), object_pairs_hook=unique)["source_closure_sha256"]
    out = args.out.absolute()
    store = out.resolve() / "store"
    cmd = checker(store)
    words_arg = args.creation if args.emit_deployed is None else args.emit_deployed
    mode = "translate" if args.translate else "compile"
    if words_arg is not None:
        require(words_arg, "use - to check creation with no arguments")
        mode = "check-creation" if args.emit_deployed is None else "compile-creation"
    selection = [mode, driver, str(source)]
    if words_arg is not None:
        selection.append(words_arg)
    if args.contract:
        selection.extend(["--contract", args.contract])
    text = bool(args.from_source or args.source_policy)
    require(not text or single, "source text requires a single file")
    doc = args.policy or args.source_policy
    if doc:
        policy = file_digest(doc)
        selection.extend(["--source-policy" if text else "--policy", str(doc.resolve())])
    elif text:
        selection.append("--from-source")
    if options:
        selection.extend(["--", *options])

    out.mkdir(mode=0o700)
    result, code = run(cmd, "record", str(store), *selection)
    runtime = check_report(result, code, verifying=False, compile_bytes=mode in ("compile", "compile-creation"))
    subject = result["requests"][0]
    require(subject["compiler_binary"] == compiler
            and subject["source" if single else "source_closure"] == origin
            and (not args.contract or subject["contract"] == args.contract), "wrong compiler, source or contract")
    require(("source_reader" in subject) == text, "wrong source mode")
    if doc:
        require(subject.get("policy", {}).get("sha256") == policy, "missing or wrong policy")
    elif "policy" in subject:
        require(text and subject["policy"]["source_sha256"] == origin, "unrequested policy")
    if words_arg is not None:
        words = [] if words_arg == "-" else words_arg.split(",")
        require(subject["creation"]["arguments"] == words, "wrong creation arguments")
    else:
        require(subject["creation"] is None, "unexpected creation claim")

    # Keep the recorder's pin in memory. Never obtain the expected digest from disk.
    replay = verify(cmd, store, result["store"]["inputs_sha256"])
    require(compact(dict(result["store"], verified_store=True)) == compact(replay["store"])
            and result["result"] == replay["result"] and result["replay"] == replay["replay"]
            and result["binding"] == replay["binding"] and result["scope"] == replay["scope"],
            "independent replay differs from record")
    summary = receipt(replay, mode)
    for name, data in [("record", result), ("verify", replay), ("receipt", summary)]:
        with (out / f"{name}.json").open("xb") as f:
            f.write(compact(data) + b"\n")
    if runtime is not None:
        # Never expose a partial runtime or replace an existing artifact.
        temp = out / ".runtime"
        with temp.open("xb") as f:
            f.write(runtime)
        os.link(temp, out / "runtime.bin")
        temp.unlink()
    return summary


class Once(argparse.Action):
    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, self.dest) is not None:
            parser.error(f"duplicate {option_string}")
        if values == "":
            parser.error(f"empty {option_string}")
        setattr(namespace, self.dest, True if self.nargs == 0 else values)


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    if argv[:1] == ["verify"]:
        parser.prog += " verify"
        parser.add_argument("store", type=Path)
        parser.add_argument("inputs_sha256")
        args = parser.parse_args(argv[1:])
        store = args.store.resolve(strict=True)
        return receipt(verify(checker(store), store, args.inputs_sha256), "verify")
    parser.epilog = "Append -- OPTIONS... for solar. For standalone replay: %(prog)s verify STORE INPUTS_SHA256"
    parser.add_argument("source", type=Path)
    parser.add_argument("--out", action=Once, type=Path, required=True, help="new output directory")
    parser.add_argument("--contract", action=Once)
    claim = parser.add_mutually_exclusive_group()
    claim.add_argument("--from-source", action=Once, nargs=0, help="check the literal file and annotations")
    claim.add_argument("--policy", action=Once, type=Path, metavar="JSON")
    claim.add_argument("--source-policy", action=Once, type=Path, metavar="JSON")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--creation", action=Once, metavar="WORDS", help="check creation with 3,8 or - for none")
    mode.add_argument("--emit-deployed", action=Once, metavar="WORDS",
                      help="check creation and write the returned runtime after bounded replay")
    mode.add_argument("--translate", action=Once, nargs=0, help="proof only, no runtime output")
    split = argv.index("--") if "--" in argv else len(argv)
    return record(parser.parse_args(argv[:split]), argv[split + 1:])


if __name__ == "__main__":
    try:
        answer = main(sys.argv[1:])
    except (OSError, ValueError, LookupError, TypeError, AttributeError, RecursionError) as exc:
        print(json.dumps({"ok": False, "result": "blocked", "error": str(exc)}))
        sys.exit(1)
    print(json.dumps(answer, sort_keys=True))
    sys.exit(0 if answer["ok"] else 3)
