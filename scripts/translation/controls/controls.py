#!/usr/bin/env python3
"""Prepare independent translation-replay-v1 controls. Only 'run' starts a checker."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

from tape import compact, mutate


FILES = {"inputs.json": "inputs_sha256", "Proof.json": "proof_sha256",
         "Final.olean": "final_olean_sha256"}
CASES = {
    "clean": (0, "translation_replayed"),
    "refutation": (3, "policy_refuted"),
    "pin": (1, "input digest only"),
    "runtime": (1, "assembly"),
    "stage": (1, "interior pass mismatch"),
    "storage": (1, "literal witness binding"),
    "statement": (1, "literal proposition binding"),
    "proof": (1, "kernel rejection of Batch.final"),
    "olean": (1, "post-replay byte comparison"),
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def digest(file):
    return sha(file.read_bytes())


def read(file):
    return json.loads(file.read_bytes())


def write(file, obj):
    file.write_bytes(compact(obj) + b"\n")


def regular_tree(root):
    require(root.is_dir() and not root.is_symlink(), f"not a store directory: {root}")
    for path in root.rglob("*"):
        require(not path.is_symlink() and (path.is_file() or path.is_dir()),
                f"symlink or special file: {path}")


def checked(root, rel, pin):
    path = Path(rel)
    require(not path.is_absolute() and ".." not in path.parts, f"unsafe path: {rel}")
    require(digest(root / path) == pin, f"wrong digest: {rel}")
    return root / path


def copy(src, dst):
    regular_tree(src)
    # No hard links back to the clean store, including for large binary files.
    shutil.copytree(src, dst, symlinks=True, copy_function=shutil.copyfile)
    regular_tree(dst)
    # copytree preserves directory modes, even from read-only baselines.
    dst.chmod(0o700)
    for directory in dst.rglob("*"):
        if directory.is_dir():
            directory.chmod(0o700)


class Store:
    def __init__(self, root):
        self.root = root
        self.manifest = read(root / "manifest.json")
        self.binding = self.manifest["binding"]
        self.leaves = self.binding["body"]["leaves"]
        self.inputs = read(root / "inputs.json")

    def check(self, pin):
        m = self.manifest
        require(m["format"] == "translation-replay-v1" and m["inputs_sha256"] == pin,
                "unexpected store format or caller pin")
        require(len(self.leaves) == len(self.inputs) > 0, "missing or extra leaves")
        for file, field in FILES.items():
            checked(self.root, file, m[field])
        for file, value in [("inputs.json", self.inputs), ("manifest.json", m)]:
            require((self.root / file).read_bytes() == compact(value) + b"\n",
                    f"noncanonical {file}")
        require(sha(compact(self.binding["body"])) == self.binding["sha256"], "binding digest")
        for item, leaf in zip(self.inputs, self.leaves):
            req = item["sha256"]
            require(re.fullmatch("[0-9a-f]{64}", req) and
                    item["file"] == f"objects/{req}/certify_request.json", "request path")
            file = checked(self.root, item["file"], req)
            src = file.parent
            body = read(file)["body"]
            sub = leaf["subject"]
            require(sub["request"] == req and leaf["final"] == f"Translation.r{req}.final"
                    and leaf["documents"] == body["documents"] and
                    sub.get("counterexample") == item.get("violation"), "request inventory")
            checked(src, body["source"]["path"], body["source"]["sha256"])
            docs = {d["kind"]: checked(src, d["path"], d["sha256"]) for d in leaf["documents"]}
            stages = read(docs["stage_manifest"])["body"]
            rows = stages["stages"]
            require(len(rows) == len(leaf["stages"]) > 0, "stage count")
            for row, record in zip(rows, leaf["stages"]):
                checked(docs["stage_manifest"].parent, row["file"], row["sha256"])
                require(record == {k: row[k] for k in record}, "stage inventory")
            runtime = stages["bytecode"]
            asm = read(docs["asm_cert"])["body"]
            require(sha(bytes.fromhex(runtime["hex"])) == runtime["sha256"] ==
                    asm["bytecode_sha256"] == sub["runtime"] and
                    asm["stage_sha256"] == rows[-1]["sha256"], "assembly pins")
            if "creation_code" in docs:
                creation = read(docs["creation_code"])["body"]
                init = bytes.fromhex(creation["init_hex"])
                args = bytes.fromhex(creation["args_hex"])
                require(sha(init) == creation["init_sha256"] == sub["creation"]["init_sha256"]
                        and sha(init + args) == sub["creation"]["frame_sha256"], "creation pins")
            if "spec_export" in docs:
                policy = read(docs["spec_export"])["body"]["manifest"]
                require(policy["bytecodeSha256"] in ("", sub["runtime"])
                        and digest(docs["spec_export"]) == sub["policy"]["sha256"], "policy pins")

    def save(self):
        write(self.root / "inputs.json", self.inputs)
        self.binding["sha256"] = sha(compact(self.binding["body"]))
        for file, field in FILES.items():
            self.manifest[field] = digest(self.root / file)
        write(self.root / "manifest.json", self.manifest)

    def change_program(self, case):
        indices = sorted(range(len(self.inputs)),
                         key=lambda i: self.leaves[i]["subject"]["route"] != "symbolic")
        for i in indices:
            item, leaf = self.inputs[i], self.leaves[i]
            request = self.root / item["file"]
            doc = read(request)
            docs = {r["kind"]: request.parent / r["path"] for r in doc["body"]["documents"]}
            stages = read(docs["stage_manifest"])
            if case == "runtime":
                detail = change_runtime(stages["body"], docs, leaf["subject"])
            else:
                detail = change_stage(stages["body"], docs, leaf)
            if detail is not None:
                break
        else:
            raise ValueError(f"no suitable {case} mutation; not counting a skipped control")

        write(docs["stage_manifest"], stages)
        for ref in doc["body"]["documents"]:
            ref["sha256"] = digest(docs[ref["kind"]])
        leaf["documents"] = doc["body"]["documents"]
        write(request, doc)
        new = digest(request)
        dest = request.parent.with_name(new)
        require(not dest.exists(), "duplicate mutated request")
        request.parent.rename(dest)
        detail.update(leaf=i, old_request=item["sha256"], new_request=new)
        item.update(file=f"objects/{new}/certify_request.json", sha256=new)
        leaf["subject"]["request"] = new
        leaf["final"] = f"Translation.r{new}.final"
        return detail

    def change_storage(self):
        candidates = []
        for i, item in enumerate(self.inputs):
            if "violation" in item:
                v = item["violation"]
                key = "creation" if "creation" in v else "input"
                candidates.append((i, key, v[key]["storage"]))
        require(candidates, "need a checked refutation with raw storage")
        i, key, slots = min(candidates, key=lambda row: (not row[2], row[1] != "input"))
        before = slots[0][1] if slots else None
        if slots:
            slots[0][1] = str(int(before) ^ 1)
        else:
            slots.append(["0", "1"])
        self.leaves[i]["subject"]["counterexample"] = self.inputs[i]["violation"]
        return {"leaf": i, "path": f"violation.{key}.storage", "slot": slots[0][0],
                "old_value": before, "new_value": slots[0][1],
                "declaration": self.leaves[i]["final"].removesuffix(".final") + ".Statement"}


def change_runtime(stages, docs, subject):
    code = stages["bytecode"]
    old = bytes.fromhex(code["hex"])
    # Prefer a real arithmetic/comparison opcode. Never patch PUSH immediate data.
    pairs = {0x01: 0x03, 0x03: 0x01, 0x10: 0x11, 0x11: 0x10, 0x14: 0x10}
    pc = 0
    sites = []
    while pc < len(old):
        op = old[pc]
        if op in pairs:
            sites.append(pc)
        pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
    pos = next((p for p in sites if old[p] in (1, 3)), sites[0] if sites else 0)
    opcode = pairs.get(old[pos], 0xfe if old[pos] != 0xfe else 0x00)
    new = old[:pos] + bytes([opcode]) + old[pos + 1:]
    if "creation_code" in docs:
        creation = read(docs["creation_code"])
        body = creation["body"]
        init = bytes.fromhex(body["init_hex"])
        if not init.endswith(old):
            return None
        init = init[:-len(old)] + new
        body.update(init_hex=init.hex(), init_sha256=sha(init))
        subject["creation"].update(init_sha256=sha(init),
                                   frame_sha256=sha(init + bytes.fromhex(body["args_hex"])))
        write(docs["creation_code"], creation)
    code.update(hex=new.hex(), sha256=sha(new))
    subject["runtime"] = sha(new)
    asm = read(docs["asm_cert"])
    asm["body"]["bytecode_sha256"] = sha(new)
    write(docs["asm_cert"], asm)
    if "spec_export" in docs:
        policy = read(docs["spec_export"])
        if policy["body"]["manifest"]["bytecodeSha256"]:
            policy["body"]["manifest"]["bytecodeSha256"] = sha(new)
            write(docs["spec_export"], policy)
            subject["policy"]["sha256"] = digest(docs["spec_export"])
    return {"pc": pos, "old_opcode": old[pos], "new_opcode": opcode,
            "old_runtime": sha(old), "new_runtime": sha(new)}


def objects(data):
    if isinstance(data, dict):
        yield data
        for value in data.values():
            yield from objects(value)
    elif isinstance(data, list):
        for value in data:
            yield from objects(value)


def change_stage(stages, docs, leaf):
    # Corrupt the dispatch selector of one strictly interior executable program.
    # If there is no literal selector, change one same-arity operation instead.
    selectors = {f["selector"] for f in read(docs["interface"])["body"]["functions"]}
    interior = list(enumerate(stages["stages"]))[1:-1]
    swaps = {"shr": "shl", "add": "sub", "sub": "add", "lt": "gt", "gt": "lt"}
    for i, row in sorted(interior, key=lambda pair: pair[1]["kind"] == "sched"):
        path = docs["stage_manifest"].parent / row["file"]
        stage = read(path)
        program = stage["body"]["program"][row["kind"]]
        if row["kind"] == "mir":
            program = program["functions"][program["entry"]]
        alternative = None
        for node in objects(program):
            op = node.get("op")
            if not alternative and isinstance(op, str) and op in swaps:
                alternative = (node, "op", swaps[op])
            literal, key = ((node.get("const"), "word") if row["kind"] == "mir"
                            else (node.get("push"), "value"))
            if not isinstance(literal, dict) or key not in literal:
                continue
            value = int(literal[key], 0)
            if value in selectors:
                other = value ^ 1
                while other in selectors:
                    other = (other + 1) % (1 << 32)
                alternative = (literal, key, hex(other))
                break
        if not alternative:
            continue
        obj, key, new = alternative
        old = obj[key]
        obj[key] = new
        write(path, stage)
        previous = row["sha256"]
        row["sha256"] = leaf["stages"][i]["sha256"] = digest(path)
        return {"row": i, "file": row["file"], "old": old, "new": new,
                "old_stage": previous, "new_stage": row["sha256"],
                "unchanged_runtime": stages["bytecode"]["sha256"]}
    return None


def change(store, case):
    if case in ("runtime", "stage"):
        return store.change_program(case)
    if case == "storage":
        return store.change_storage()
    if case in ("statement", "proof"):
        return mutate(store.root / "Proof.json", store.leaves[0], case)
    if case == "olean":
        path = store.root / "Final.olean"
        buf = bytearray(path.read_bytes())
        pos = len(buf) // 2
        buf[pos] ^= 1
        path.write_bytes(buf)
        return {"offset": pos, "xor": 1, "unchanged_length": len(buf)}
    raise ValueError(f"unknown control: {case}")


def case_record(case, store, pin, detail):
    m = store.manifest
    return {"id": case, "store": str(store.root), "inputs_sha256": pin,
            "argv": ["verify", str(store.root), pin],
            "expected_exit": CASES[case][0], "expected": CASES[case][1],
            "manifest_sha256": digest(store.root / "manifest.json"),
            "binding_sha256": store.binding["sha256"], "actual_inputs_sha256": m["inputs_sha256"],
            "proof_sha256": m["proof_sha256"], "final_olean_sha256": m["final_olean_sha256"],
            "change": detail}


def prepare(args):
    out = args.out.resolve()
    sources = {"clean": (args.store, args.pin),
               "refutation": (args.refutation, args.refutation_pin)}
    for src, _ in sources.values():
        require(not out.is_relative_to(src.resolve()), "output inside source store")
    out.mkdir(mode=0o700)
    cases = {}
    for case, (src, pin) in sources.items():
        copy(src, out / case)
        store = Store(out / case)
        store.check(pin)
        require(any("violation" in i for i in store.inputs) == (case == "refutation"),
                f"wrong baseline verdict: {case}")
        cases[case] = case_record(case, store, pin, {})

    for case in ("runtime", "stage", "storage", "statement", "proof", "olean"):
        baseline = "refutation" if case == "storage" else "clean"
        copy(out / baseline, out / case)
        store = Store(out / case)
        detail = change(store, case)
        store.save()
        # Reload bytes, including readdressed object paths, rather than checking
        # just the in-memory copy. A pin-only refusal is a separate invocation.
        store = Store(out / case)
        pin = store.manifest["inputs_sha256"]
        store.check(pin)
        record = case_record(case, store, pin, detail)
        original = cases[baseline]
        for field, changed in (
                ("inputs_sha256", case in ("runtime", "stage", "storage")),
                ("binding_sha256", case in ("runtime", "stage", "storage", "statement")),
                ("proof_sha256", case in ("statement", "proof")),
                ("final_olean_sha256", case == "olean"), ("manifest_sha256", True)):
            require((record[field] != original[field]) == changed, f"{case}: unexpected {field}")
        cases[case] = record
        if case == "storage":
            cases["pin"] = case_record("pin", store, args.refutation_pin, detail)
    plan = {"format": "translation-negative-v1", "cases": [cases[k] for k in CASES]}
    write(out / "plan.json", plan)
    print(out / "plan.json")


def expected_refusal(case, detail, error):
    if case == "pin":
        return error == "input list SHA-256 mismatch"
    if case == "runtime":
        return error == "assembly" or error.endswith("interface, transaction environment or assembly")
    if case == "stage":
        return error.startswith("pass mismatch " + detail["file"] + " ") and (
            "equivalence not established" in error)
    if case in ("statement", "storage"):
        return error == "submitted claims: wrong replayed statement: " + detail["declaration"]
    if case == "proof":
        return ("replay: the kernel rejects the closure of Translation.Batch.final:" in error
                and "while replaying declaration 'Translation.Batch.final'" in error
                and "(kernel)" in error)
    if case == "olean":
        return error == "proof store: Final.olean differs from the replay"
    return False


def judge(row, status, result):
    case = row["id"]
    if status != CASES[case][0] or result.get("ok") is not (case == "clean"):
        return False
    if status == 1:
        return (result.get("command") == "translation" and "result" not in result and
                expected_refusal(case, row["change"], result.get("error", "")))
    verified = result.get("store", {})
    return (result.get("result") == CASES[case][1] and verified.get("verified_store") is True
            and verified["inputs_sha256"] == row["inputs_sha256"]
            and verified["manifest_sha256"] == row["manifest_sha256"]
            and verified["final_olean_sha256"] == row["final_olean_sha256"]
            and result["binding"]["sha256"] == row["binding_sha256"]
            and result["binding"]["body"]["trusted_theorem_skips"] == 0
            and result["proofs"] > 0)


def run(args):
    # The checker is an operator-selected trusted wrapper. Nothing in a store
    # or in plan.json can select executable code, flags, cwd or environment.
    base = args.plan.resolve().parent
    if args.capsule is not None:
        require(re.fullmatch("[0-9a-f]{64}", args.capsule_sha256 or ""), "need an external checker pin")
        checker = Path(__file__).resolve().parents[1] / "checker_lock.py"
        capsule = args.capsule.resolve(strict=True)
        require(not capsule.is_relative_to(base), "do not use a worker-supplied checker")
        command = [sys.executable, "-I", str(checker), "run", str(capsule), args.capsule_sha256]
    else:
        require(args.capsule_sha256 is None, "a wrapper digest is not a capsule pin")
        checker = args.checker.resolve(strict=True)
        command = [str(checker)]
    require(not checker.is_relative_to(base), "do not execute code from a proof store")
    wrapper = digest(checker)
    plan = read(args.plan)
    require(plan["format"] == "translation-negative-v1" and
            [r["id"] for r in plan["cases"]] == list(CASES), "incomplete plan")
    logs = args.logs.resolve()
    require(not logs.is_relative_to(base), "put logs outside the store directory")
    logs.mkdir(mode=0o700)
    records = []
    for row in plan["cases"]:
        case = row["id"]
        directory = base / ("storage" if case == "pin" else case)
        regular_tree(directory)
        store = Store(directory)
        store.check(row["actual_inputs_sha256"])
        pin = row["inputs_sha256"]
        require(row == case_record(case, store, pin, row["change"]) and
                (pin == row["actual_inputs_sha256"]) == (case != "pin") and
                (case != "pin" or pin == plan["cases"][1]["inputs_sha256"]), "plan drift")
        stdout, stderr = logs / f"{case}.stdout", logs / f"{case}.stderr"
        with stdout.open("xb") as out, stderr.open("xb") as err:
            process = subprocess.run([*command, "verify", str(directory), pin],
                                     stdin=subprocess.DEVNULL, stdout=out, stderr=err, check=False)
        try:
            report = read(stdout)
            matched = judge(row, process.returncode, report)
            message = report.get("error", report.get("result"))
        except (ValueError, TypeError, AttributeError, KeyError):
            matched, message = False, "malformed or missing checker response"
        records.append({"id": case, "exit": process.returncode, "matched": matched,
                        "report": message, "stdout_sha256": digest(stdout), "stderr_sha256": digest(stderr)})
        print(case, process.returncode, "matched" if matched else "FAILED", flush=True)
        if not matched and case in ("clean", "refutation"):
            break
    require(digest(checker) == wrapper, "wrapper changed during control run")
    ok = len(records) == len(CASES) and all(r["matched"] for r in records)
    write(logs / "results.json", {"matched": ok, "plan_sha256": digest(args.plan),
                                 "wrapper_sha256": wrapper, "checker_sha256": args.capsule_sha256,
                                 "cases": records})
    return 0 if ok else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    create = commands.add_parser("prepare", help="copy and mutate; no subprocess")
    for key in ["store", "refutation", "out"]:
        create.add_argument("--" + key, type=Path, required=True)
    for key in ["pin", "refutation-pin"]:
        create.add_argument("--" + key, required=True)
    execute = commands.add_parser("run", help="verify copies sequentially; writes separate logs")
    execute.add_argument("plan", type=Path)
    launch = execute.add_mutually_exclusive_group(required=True)
    launch.add_argument("--checker", type=Path, help="trusted executable wrapper")
    launch.add_argument("--capsule", type=Path, help="independently reviewed frozen checker")
    execute.add_argument("--capsule-sha256", help="external capsule inventory SHA-256")
    execute.add_argument("--logs", type=Path, required=True)
    args = parser.parse_args()
    try:
        return prepare(args) if args.command == "prepare" else run(args)
    except (OSError, ValueError, KeyError, IndexError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    sys.exit(main())
