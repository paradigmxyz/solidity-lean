"""Build opcodes.json from the runtimeHex literals of certified statements.

    python3 harvest.py ROOT... > opcodes.json

Reads every Statement.lean and Final.lean under the ROOTs (the generated trees of certified runs)
for `def runtimeHex : String := "..."`, and writes the OpcodeTable of the distinct runtimes.
"""

import hashlib
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from conformance_schema import Opcode, OpcodeTable, Runtime, dump_json  # noqa: E402

ABOUT = ("The opcodes of the certified runtime bytecode the conformance tier 'certified' is built "
         "from: 43 distinct runtimes of the certified corpus (Statement.lean runtimeHex of each "
         "CERTIFIED entry) and Entry's 53 bytes (solar-tv/examples/solidity/abi-bytecode/"
         "Entry.sol). Regenerate with harvest.py.")
NAMES = {0x00: "STOP", 0x01: "ADD", 0x02: "MUL", 0x03: "SUB", 0x04: "DIV", 0x05: "SDIV",
         0x06: "MOD", 0x07: "SMOD", 0x08: "ADDMOD", 0x09: "MULMOD", 0x0A: "EXP",
         0x0B: "SIGNEXTEND", 0x10: "LT", 0x11: "GT", 0x12: "SLT", 0x13: "SGT", 0x14: "EQ",
         0x15: "ISZERO", 0x16: "AND", 0x17: "OR", 0x18: "XOR", 0x19: "NOT", 0x1A: "BYTE",
         0x1B: "SHL", 0x1C: "SHR", 0x1D: "SAR", 0x1E: "CLZ", 0x20: "KECCAK256", 0x30: "ADDRESS",
         0x31: "BALANCE", 0x32: "ORIGIN", 0x33: "CALLER", 0x34: "CALLVALUE",
         0x35: "CALLDATALOAD", 0x36: "CALLDATASIZE", 0x37: "CALLDATACOPY", 0x38: "CODESIZE",
         0x39: "CODECOPY", 0x3A: "GASPRICE", 0x3B: "EXTCODESIZE", 0x3C: "EXTCODECOPY",
         0x3D: "RETURNDATASIZE", 0x3E: "RETURNDATACOPY", 0x3F: "EXTCODEHASH", 0x40: "BLOCKHASH",
         0x41: "COINBASE", 0x42: "TIMESTAMP", 0x43: "NUMBER", 0x44: "PREVRANDAO",
         0x45: "GASLIMIT", 0x46: "CHAINID", 0x47: "SELFBALANCE", 0x48: "BASEFEE",
         0x49: "BLOBHASH", 0x4A: "BLOBBASEFEE", 0x50: "POP", 0x51: "MLOAD", 0x52: "MSTORE",
         0x53: "MSTORE8", 0x54: "SLOAD", 0x55: "SSTORE", 0x56: "JUMP", 0x57: "JUMPI", 0x58: "PC",
         0x59: "MSIZE", 0x5A: "GAS", 0x5B: "JUMPDEST", 0x5C: "TLOAD", 0x5D: "TSTORE",
         0x5E: "MCOPY", 0x5F: "PUSH0", 0xA0: "LOG0", 0xA1: "LOG1", 0xA2: "LOG2", 0xA3: "LOG3",
         0xA4: "LOG4", 0xF0: "CREATE", 0xF1: "CALL", 0xF2: "CALLCODE", 0xF3: "RETURN",
         0xF4: "DELEGATECALL", 0xF5: "CREATE2", 0xFA: "STATICCALL", 0xFD: "REVERT",
         0xFE: "INVALID", 0xFF: "SELFDESTRUCT",
         **{0x60 + i: f"PUSH{i + 1}" for i in range(32)},
         **{0x80 + i: f"DUP{i + 1}" for i in range(16)},
         **{0x90 + i: f"SWAP{i + 1}" for i in range(16)}}
LITERAL = re.compile(r'def runtimeHex\s*:\s*String\s*:=\s*"([0-9a-fA-F]*)"')


def opcodes_of(code: bytes) -> set[int]:
    ops, i = set(), 0
    while i < len(code):
        ops.add(code[i])
        i += 1 + (code[i] - 0x5F if 0x60 <= code[i] <= 0x7F else 0)
    return ops


def main() -> int:
    runtimes: set[bytes] = set()
    for root in sys.argv[1:]:
        for name in ("Statement.lean", "Final.lean"):
            for path in Path(root).rglob(name):
                text = path.read_text(errors="replace")
                runtimes |= {bytes.fromhex(m.group(1)) for m in LITERAL.finditer(text)}
    if not runtimes:
        print("harvest: no runtimeHex literal under the roots", file=sys.stderr)
        return 1
    per: dict[int, int] = {}
    for code in runtimes:
        for op in opcodes_of(code):
            per[op] = per.get(op, 0) + 1
    table = OpcodeTable(
        ABOUT,
        sorted((Runtime(hashlib.sha256(c).hexdigest()[:16], len(c)) for c in runtimes),
               key=lambda r: r.sha256_prefix),
        {NAMES.get(op, hex(op)): Opcode(hex(op), per[op]) for op in sorted(per)})
    sys.stdout.write(dump_json(table))
    return 0


if __name__ == "__main__":
    sys.exit(main())
