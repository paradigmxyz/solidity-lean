"""Generate the context cases: calls of `runAt` from many callers, from a fixed seed.

    python3 -I generate.py RUNTIMES.json CONFIG.toml OUT.jsonl [--written REFERENCE.jsonl]

Each case is one call of `SolidCore.Verify.Generic.runAt ctx gas code call`: a caller (`ctx.caller`),
the execution gas the message starts with, the code at 0x1000, and the call's calldata, value and
storage. Probe.lean and run_reference.py read the same file.

Two sets of cases:

* the differential's: for every runtime of ../differential/runtimes.json, the differential's own
  calls and storages (calls_of and storage_of of ../differential/generate.py, imported, not
  copied, from this file's seed), each call on each storage. The caller of each run cycles
  through CALLERS, and the first SWEEP calls of each runtime run from every caller on every
  storage. A low-gas call of the differential (intrinsic gas plus 0, 100 or 2300) starts the
  message with that 0, 100 or 2300 gas; every other call starts it with GAS.
* the environment probe's: ENV_PROBE, a runtime that returns what the environment gives (the
  opcodes below) and the gas BALANCE and SLOAD cost on first and second use at each address an
  environment may warm, from every caller, with each value of VALUES and each gas of ENV_GAS
  (the low ones run out of gas within the gas probes, at a boundary a warm set would move).

CALLERS are the default caller 0x2000, the differential's sender, 0x0 (the block's coinbase), 0x1
(a precompile), 0x0fff and 0x1001 (next to the code at 0x1000), and 2^160-1. Each is a caller
`Context.Ok` admits: below 2^160 and not 0x1000.

A case asks for the storage of 0x1000 at slots 0 to 15, at its seeded slots, and at the entries a
mapping at slots 0 to 7 keeps for the caller. --written adds each slot a run (model or reference)
reports it wrote, so that a second pass observes every write either side made.
"""

import argparse
import json
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIFF = HERE.parent / "differential"
sys.path.insert(0, str(DIFF))
sys.path.insert(0, str(HERE.parent))

from conformance_schema import load_json, load_toml  # noqa: E402

import txcodec  # noqa: E402
from diff_schema import Config, RuntimeSet  # noqa: E402
from generate import SENDER_WORD, STORAGES, calls_of, check_runtime, storage_of  # noqa: E402

SELF = 0x1000
CALLERS = [0x2000, SENDER_WORD, 0x0, 0x1, 0x0FFF, 0x1001, 2**160 - 1]
GAS = 1_000_000
SWEEP = 4
VALUES = [0, 1, 10**18]
ENV_GAS = [10_000_000, GAS, 3_000, 2_700, 100, 0]
FIXED_SLOTS = range(16)


def push(n: int) -> bytes:
    if n == 0:
        return b"\x5f"
    width = (n.bit_length() + 7) // 8
    return bytes([0x5F + width]) + n.to_bytes(width, "big")


# Each entry leaves one word on the stack. Gas probes come first, so that the first BALANCE or
# SLOAD of an address or slot sees the warm set the message starts with; the second of each sees
# it warmed.
_GAS_COST = bytes([0x5A])  # GAS, then the access, POP, GAS SWAP1 SUB: the gas the access took.


def _cost(access: bytes) -> bytes:
    return _GAS_COST + access + bytes([0x50, 0x5A, 0x90, 0x03])


ENV_WORDS = [
    ("gas-left", bytes([0x5A])),
    ("balance-cost:caller", _cost(bytes([0x33, 0x31]))),
    ("balance-cost:caller-again", _cost(bytes([0x33, 0x31]))),
    ("balance-cost:origin", _cost(bytes([0x32, 0x31]))),
    ("balance-cost:self", _cost(bytes([0x30, 0x31]))),
    ("balance-cost:coinbase", _cost(bytes([0x41, 0x31]))),
    ("balance-cost:0x1", _cost(push(1) + bytes([0x31]))),
    ("balance-cost:0x100", _cost(push(0x100) + bytes([0x31]))),
    ("balance-cost:0x2001", _cost(push(0x2001) + bytes([0x31]))),
    ("sload-cost:0", _cost(push(0) + bytes([0x54]))),
    ("sload-cost:0-again", _cost(push(0) + bytes([0x54]))),
    ("address", bytes([0x30])),
    ("origin", bytes([0x32])),
    ("caller", bytes([0x33])),
    ("callvalue", bytes([0x34])),
    ("calldatasize", bytes([0x36])),
    ("codesize", bytes([0x38])),
    ("gasprice", bytes([0x3A])),
    ("coinbase", bytes([0x41])),
    ("timestamp", bytes([0x42])),
    ("number", bytes([0x43])),
    ("prevrandao", bytes([0x44])),
    ("gaslimit", bytes([0x45])),
    ("chainid", bytes([0x46])),
    ("selfbalance", bytes([0x47])),
    ("basefee", bytes([0x48])),
    ("blobhash:0", push(0) + bytes([0x49])),
    ("blobbasefee", bytes([0x4A])),
    ("blockhash:0", push(0) + bytes([0x40])),
    ("blockhash:1", push(1) + bytes([0x40])),
    ("balance:caller", bytes([0x33, 0x31])),
    ("balance:self", bytes([0x30, 0x31])),
    ("balance:origin", bytes([0x32, 0x31])),
    ("extcodehash:caller", bytes([0x33, 0x3F])),
    ("extcodesize:caller", bytes([0x33, 0x3B])),
    ("extcodehash:self", bytes([0x30, 0x3F])),
    ("extcodehash:0x2001", push(0x2001) + bytes([0x3F])),
    ("gas-left-end", bytes([0x5A])),
]


def env_probe() -> bytes:
    """Store each word of ENV_WORDS at its offset, write the caller to slot 1, log it with the
    caller as topic, and return every word."""
    code = b""
    for i, (_, word) in enumerate(ENV_WORDS):
        code += word + push(32 * i) + bytes([0x52])  # MSTORE
    size = 32 * len(ENV_WORDS)
    code += bytes([0x33]) + push(1) + bytes([0x55])  # CALLER PUSH1 1 SSTORE
    code += bytes([0x33]) + push(32) + push(0) + bytes([0xA1])  # LOG1 of word 0, topic CALLER
    code += push(size) + push(0) + bytes([0xF3])  # RETURN
    return code


ENV_PROBE = env_probe()


def word(n: int) -> bytes:
    return n.to_bytes(32, "big")


def slots_of(caller: int, seeded: list[int]) -> list[int]:
    if caller not in _OWNED:
        _OWNED[caller] = [int.from_bytes(txcodec.keccak256(word(caller) + word(k)), "big")
                          for k in range(8)]
    return sorted(set(FIXED_SLOTS) | set(seeded) | set(_OWNED[caller]))


_OWNED: dict[int, list[int]] = {}


def case(id: str, label: str, caller: int, gas: int, code: bytes, data: bytes, value: int,
         storage: list[tuple[int, int]]) -> dict:
    return {"id": id, "label": label, "caller": hex(caller), "gas": hex(gas),
            "code": "0x" + code.hex(), "calldata": "0x" + data.hex(), "callvalue": hex(value),
            "storage": [[hex(k), hex(v)] for k, v in storage],
            "slots": [hex(k) for k in slots_of(caller, [k for k, _ in storage])]}


def generate(runtimes: RuntimeSet, config: Config) -> list[dict]:
    cases = []
    for r in runtimes.runtimes:
        code = check_runtime(r)
        rng = random.Random(f"{config.run.seed}:context:{r.sha256}")
        storages = {kind: [(int(s.key, 16), int(s.value, 16)) for s in slots]
                    for kind, slots in storage_of(rng).items()}
        calls = calls_of(code, rng, config.run.target_calls)
        index = 0
        for n, (label, data, value, low) in enumerate(calls):
            gas = GAS if low is None else low
            for kind in STORAGES:
                callers = CALLERS if n < SWEEP else [CALLERS[index % len(CALLERS)]]
                for caller in callers:
                    cases.append(case(f"{r.sha256[:16]}-{index:05d}", f"{label}/{kind}", caller,
                                      gas, code, data, value, storages[kind]))
                    index += 1
    index = 0
    for caller in CALLERS:
        for value in VALUES:
            for gas in ENV_GAS:
                for data in (b"", b"\xff" * 5):
                    cases.append(case(f"env-{index:04d}", f"env/value={value}/gas={gas}", caller,
                                      gas, ENV_PROBE, data, value, [(0, 7), (1, 0)]))
                    index += 1
    return cases


def widen(cases: list[dict], written_paths: list[str]) -> int:
    by_id = {c["id"]: c for c in cases}
    added = 0
    for path in written_paths:
        for line in Path(path).read_text().splitlines():
            row = json.loads(line)
            c = by_id[row["id"]]
            have = {int(k, 16) for k in c["slots"]}
            new = {int(k, 16) for k in row.get("written", [])} - have
            if new:
                c["slots"] = [hex(k) for k in sorted(have | new)]
                added += len(new)
    return added


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("runtimes")
    parser.add_argument("config")
    parser.add_argument("out")
    parser.add_argument("--written", action="append", default=[])
    args = parser.parse_args()
    cases = generate(load_json(RuntimeSet, args.runtimes), load_toml(Config, args.config))
    added = widen(cases, args.written)
    Path(args.out).write_text("".join(json.dumps(c, separators=(",", ":")) + "\n" for c in cases))
    env = sum(c["id"].startswith("env-") for c in cases)
    print(f"generate: {len(cases)} cases ({env} of the environment probe), "
          f"{len(CALLERS)} callers, {added} written slots added")
    return 0


if __name__ == "__main__":
    sys.exit(main())
