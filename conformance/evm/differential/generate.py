"""Generate the calls the differential runs, from a fixed seed.

    python3 generate.py RUNTIMES.json CONFIG.toml OUT.jsonl

For every runtime of RUNTIMES.json and every fork of CONFIG.toml, each case is one signed legacy
transaction from one account to the runtime, deployed at a fixed address in a fresh pre-state.
The calls of a runtime are the same at every fork (only a low gas limit, which follows the fork's
intrinsic gas, differs):

* for each 4-byte selector the bytes push (every PUSH4 immediate, and a PUSH1 to PUSH3 immediate
  between DUP1 and EQ, the dispatcher's test of a selector with leading zero bytes; read as code,
  so push data is never taken for an opcode): the selector with 0 to 5 random argument words;
  with 1 to 5 random addresses (words with their upper 96 bits zero); with 1 to 3 words below
  256 (arguments of small types); with an ABI-encoded dynamic array of 0, 1, 2 and 5 words; with one word of each of
  0, 1, 2, 2^255, 2^256-1, the sender's address and the two callees' addresses; with the pairs (2^256-1, 1),
  (2^256-1, 2^256-1), (2^255, 2^255) and (1, 2^256-1); with 1 and with 31 bytes of a word (a
  short argument); with a nonzero value; and with gas limits of the intrinsic gas plus 0, 100
  and 2300;
* empty call data, with and without a value; 3 bytes of call data (the first selector's first
  three bytes, and three random bytes); an unknown selector with one word; and empty call data at
  exactly the intrinsic gas;
* then random calls (a pushed selector, or for a runtime that pushes none a random 4-byte
  prefix, with 0 to 3 random words) up to target_calls.

Each call runs four times, once on each of four storages of the runtime's account: a few seeded
slots (one to four of slots 0 to 7, holding random words, and one slot at a random key), no
storage, slots 0 to 7 holding 2^256-1 minus the slot's number, and "owned" (slots 0 to 7 holding
the sender's address, and the sender's entry of a mapping at each of slots 0 to 7 holding 10^30).
So a write reaches both a slot that is set and one that is zero, an increment of a stored counter
overflows, and an owner check or a balance of the sender can pass. Two more
accounts hold code a runtime may call: one that reverts and one that returns the word 2^256-1
(their code uses only opcodes of the certified runtimes); their addresses are among the boundary
words. Random words are uniform 256-bit words, small numbers, words near 2^256, powers of two,
random addresses or the sender's address. The generator uses the standard library only.
"""

import hashlib
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

from conformance_schema import SchemaError, dump_jsonl, load_json, load_toml  # noqa: E402

import txcodec  # noqa: E402
from diff_schema import Block, Case, Config, PreAccount, RuntimeCode, RuntimeSet, Slot  # noqa: E402

# The well-known private key of the execution-spec-tests sender, and its address.
PRIVATE_KEY = 0x45A915E4D060149EB4365960E6A7A45F334393093061116B197E3240065FF2D8
SENDER = bytes.fromhex("a94f5374fce5edbc8e2a8697c15331677e6ebf0b")
CONTRACT = bytes.fromhex("000000000000000000000000000000000000c0de")
# Callees: PUSH0 PUSH0 REVERT, and PUSH0 NOT PUSH0 MSTORE PUSH1 32 PUSH0 RETURN.
REVERTER = bytes.fromhex("000000000000000000000000000000000000c0e0")
RETURNER = bytes.fromhex("000000000000000000000000000000000000c0e1")
CALLEES = [(REVERTER, bytes.fromhex("5f5ffd")), (RETURNER, bytes.fromhex("5f195f5260205ff3"))]
SENDER_BALANCE = 10**24
GAS = 1_000_000
GAS_PRICE = 10
BLOCK = Block(chain_id=1, coinbase="0x2adc25665018aa1fe0e6bc666dac8fc2697ff9ba",
              gas_limit=30_000_000, number=1, timestamp=1000, base_fee=7,
              prev_randao="0x" + hashlib.sha256(b"prev_randao").hexdigest(), excess_blob_gas=0)
MAX = 2**256 - 1
SENDER_WORD = int.from_bytes(SENDER, "big")
BOUNDARY = [("0", 0), ("1", 1), ("2", 2), ("2^255", 2**255), ("max", MAX), ("sender", SENDER_WORD),
            ("reverter", int.from_bytes(REVERTER, "big")),
            ("returner", int.from_bytes(RETURNER, "big"))]
PAIRS = [("max,1", MAX, 1), ("max,max", MAX, MAX), ("2^255,2^255", 2**255, 2**255),
         ("1,max", 1, MAX)]
LOW_GAS = [0, 100, 2300]
FORKS = ("Osaka", "Cancun")


def selectors(code: bytes) -> list[bytes]:
    """The selectors code pushes, read as code, in order and without repeats: every PUSH4
    immediate, and a shorter immediate pushed between DUP1 and EQ, padded to 4 bytes."""
    found: list[bytes] = []
    i = 0
    while i < len(code):
        op = code[i]
        width = op - 0x5F if 0x60 <= op <= 0x7F else 0
        end = i + 1 + width
        dispatch = 0 < i and code[i - 1] == 0x80 and end < len(code) and code[end] == 0x14
        if end <= len(code) and (width == 4 or (width < 4 and dispatch and width)):
            sel = code[i + 1:end].rjust(4, b"\0")
            if sel not in found:
                found.append(sel)
        i = end
    return found


def address(rng: random.Random) -> int:
    return rng.getrandbits(160)


def word(rng: random.Random) -> int:
    kind = rng.randrange(9)
    if kind == 8:
        return address(rng)
    if kind < 3:
        return rng.getrandbits(256)
    if kind < 5:
        return rng.randrange(256)
    if kind == 5:
        return MAX - rng.randrange(256)
    if kind == 6:
        return 1 << rng.randrange(256)
    return SENDER_WORD


def words(*values: int) -> bytes:
    return b"".join(v.to_bytes(32, "big") for v in values)


# A call: (label, data, value, low gas: None for GAS, else the gas above the intrinsic gas).
Call = tuple[str, bytes, int, int | None]


def calls_of(code: bytes, rng: random.Random, target: int) -> list[Call]:
    sels = selectors(code)
    calls: list[Call] = []
    for s in sels:
        tag = f"sel:{s.hex()}"
        for k in range(6):
            calls.append((f"{tag}/w{k}", s + words(*(word(rng) for _ in range(k))), 0, None))
        for k in range(1, 6):
            calls.append((f"{tag}/a{k}", s + words(*(address(rng) for _ in range(k))), 0, None))
        for k in range(1, 4):
            calls.append((f"{tag}/s{k}", s + words(*(rng.randrange(256) for _ in range(k))), 0,
                          None))
        for n in (0, 1, 2, 5):
            calls.append((f"{tag}/dyn{n}", s + words(0x20, n, *(word(rng) for _ in range(n))), 0,
                          None))
        for name, v in BOUNDARY:
            calls.append((f"{tag}/b:{name}", s + words(v), 0, None))
        for name, a, b in PAIRS:
            calls.append((f"{tag}/p:{name}", s + words(a, b), 0, None))
        calls.append((f"{tag}/short1", s + bytes([rng.randrange(1, 256)]), 0, None))
        calls.append((f"{tag}/short31", s + words(word(rng))[:31], 0, None))
        calls.append((f"{tag}/value", s + words(word(rng)), rng.randrange(1, 10**18), None))
        for extra in LOW_GAS:
            calls.append((f"{tag}/lowgas+{extra}", s + words(word(rng)), 0, extra))
    calls.append(("empty", b"", 0, None))
    calls.append(("empty/value", b"", rng.randrange(1, 10**18), None))
    calls.append(("empty/lowgas+0", b"", 0, 0))
    if sels:
        calls.append(("short3:selector", sels[0][:3], 0, None))
    calls.append(("short3:random", rng.randbytes(3), 0, None))
    unknown = rng.randbytes(4)
    while unknown in sels:
        unknown = rng.randbytes(4)
    calls.append((f"unknown:{unknown.hex()}", unknown + words(word(rng)), 0, None))
    while len(calls) < target:
        # A runtime that pushes no selector still gets its calls, with random 4-byte prefixes.
        s = rng.choice(sels) if sels else rng.randbytes(4)
        tag = f"sel:{s.hex()}" if sels else f"noselector:{s.hex()}"
        calls.append((f"{tag}/random", s + words(*(word(rng) for _ in range(rng.randrange(4)))),
                      0, None))
    return calls


STORAGES = ("random", "empty", "high", "owned")


def storage_of(rng: random.Random) -> dict[str, list[Slot]]:
    keys = sorted(rng.sample(range(8), rng.randint(1, 4))) + [rng.getrandbits(256)]
    # A mapping at slot k keeps the sender's entry at keccak256(sender . k).
    owned = [(int.from_bytes(txcodec.keccak256(words(SENDER_WORD, k)), "big"), 10**30)
             for k in range(8)] + [(k, SENDER_WORD) for k in range(8)]
    return {"random": [Slot(f"0x{k:064x}", f"0x{word(rng) or 1:x}") for k in keys],
            "empty": [],
            "high": [Slot(f"0x{k:064x}", f"0x{MAX - k:x}") for k in range(8)],
            "owned": [Slot(f"0x{k:064x}", f"0x{v:x}") for k, v in sorted(owned)]}


def hexs(b: bytes) -> str:
    return "0x" + b.hex()


def check_runtime(r: RuntimeCode) -> bytes:
    code = bytes.fromhex(r.hex)
    if hashlib.sha256(code).hexdigest() != r.sha256 or len(code) != r.bytes or not code:
        raise SchemaError(f"runtime {r.sha256}: its hex is not {r.bytes} bytes of that digest")
    if not r.sources:
        raise SchemaError(f"runtime {r.sha256}: no source (inventory.py binds each entry)")
    return code


def generate(runtimes: RuntimeSet, config: Config) -> list[Case]:
    run = config.run
    if not runtimes.runtimes:
        raise SchemaError("no runtimes: the differential would test nothing")
    if not run.forks or any(f not in FORKS for f in run.forks) or len(set(run.forks)) != len(run.forks):
        raise SchemaError(f"forks must be distinct and among {FORKS}, got {run.forks}")
    if run.min_calls < 1 or run.target_calls < run.min_calls:
        raise SchemaError("min_calls must be at least 1 and target_calls at least min_calls")
    if len({r.sha256 for r in runtimes.runtimes}) != len(runtimes.runtimes):
        raise SchemaError("a runtime is listed twice")
    signed: dict[tuple[int, bytes, int], str] = {}
    cases = []
    for r in runtimes.runtimes:
        code = check_runtime(r)
        rng = random.Random(f"{run.seed}:{r.sha256}")
        storage = storage_of(rng)
        calls = calls_of(code, rng, run.target_calls)
        if len(calls) * len(STORAGES) < run.min_calls:
            raise SchemaError(f"runtime {r.sha256}: {len(calls)} calls < {run.min_calls}")
        for fork in run.forks:
            runs = [(call, kind) for call in calls for kind in STORAGES]
            for index, ((label, data, value, low), kind) in enumerate(runs):
                gas = GAS if low is None else txcodec.intrinsic_gas(fork, data) + low
                key = (gas, data, value)
                if key not in signed:
                    signed[key] = hexs(txcodec.legacy_tx(PRIVATE_KEY, BLOCK.chain_id, 0, GAS_PRICE,
                                                         gas, CONTRACT, value, data))
                pre = [PreAccount(hexs(SENDER), 0, f"0x{SENDER_BALANCE:x}", "0x", []),
                       PreAccount(hexs(CONTRACT), 1, "0x0", hexs(code),
                                  storage[kind])]
                pre += [PreAccount(hexs(a), 1, "0x0", hexs(c), []) for a, c in CALLEES]
                cases.append(Case(id=f"{r.sha256[:16]}-{fork}-{index:04d}", runtime=r.sha256,
                                  fork=fork, index=index, label=label, storage=kind, pre=pre,
                                  block=BLOCK, sender=hexs(SENDER), to=hexs(CONTRACT),
                                  value=f"0x{value:x}", gas=gas, data=hexs(data), tx=signed[key]))
    return cases


def main() -> int:
    runtimes = load_json(RuntimeSet, sys.argv[1])
    config = load_toml(Config, sys.argv[2])
    cases = generate(runtimes, config)
    Path(sys.argv[3]).write_text(dump_jsonl(cases))
    print(f"generate: {len(cases)} calls of {len(runtimes.runtimes)} runtimes at "
          f"{', '.join(config.run.forks)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
