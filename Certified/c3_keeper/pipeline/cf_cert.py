#!/usr/bin/env python3
"""A certificate for AssembleCut.checkCF (the checker of code with calls and creations), inferred.

The driver's asm_cert.py infers certificates for checkL and checkC only (no CALL, no RETURNDATASIZE or
RETURNDATACOPY). This wraps its inference with the three instructions blockOkC adds under
`calls && creates`: CALL with seven operands (pushes the flag), RETURNDATASIZE in its effect form (pushes
a word) and RETURNDATACOPY (three operands), each memory at any offset (top 2 ^ 140), on the program
`AssembleCtxCall.norm evm7` (RETURNDATASIZE as the effect). Untrusted: the kernel's evaluation of checkCF
re-derives every claim.

    cf_cert.py LAST_EVM_STAGE.lean BYTECODE_HEX
"""

import os
import pathlib
import sys

# SOLAR_DIR: a solar checkout, whose tools/certify holds asm_cert.py.
sys.path.insert(0, os.path.join(os.environ["SOLAR_DIR"], "tools", "certify"))
import asm_cert  # noqa: E402

_orig = asm_cert._run_block


def _run_block(blocks, turned, rets, b, h, ty, dyn, bail, kn):
    # Rewrite the call instructions into a form the original step handles: each is run here as
    # the original runs an effect with the same stack shape, then the memory bound is set.
    sub = []
    for i in blocks[b]:
        if i == ("effect", "callcall", 7):
            # Seven operands, one result, memory at any offset: as KECCAK256 (two in, one out) after
            # five pops.
            sub += [("stack", "pop")] * 5 + [("effect", "keccak256", 2)]
        elif i == ("effect", "returndatasize", 0):
            sub.append(("effect", "calldatasize", 0))
        elif i == ("effect", "returndatacopy", 3):
            sub.append(("effect", "calldatacopy", 3))
        else:
            sub.append(i)
    if sub == blocks[b]:
        return _orig(blocks, turned, rets, b, h, ty, dyn, bail, kn)
    # The substituted block runs more items (the pops); recount items on the original block.
    blocks2 = list(blocks)
    blocks2[b] = sub
    edges, items, top = _orig(blocks2, turned, rets, b, h, ty, dyn, bail, kn)
    extra = sum(5 for i in blocks[b] if i == ("effect", "callcall", 7))
    return edges, items - extra, asm_cert.DYN_TOP


asm_cert._run_block = _run_block


def main():
    text = pathlib.Path(sys.argv[1]).read_text()
    text = text.replace(".op (.stack .returndatasize)", ".effect .returndatasize 0")
    text = text.replace(".effect (.call .call) 7", ".effect .callcall 7")
    code = bytes.fromhex(pathlib.Path(sys.argv[2]).read_text().strip())
    c = asm_cert.infer(text, code, dyn=True)
    cert, maxs = asm_cert.lean_cert(c)
    cert = cert.rstrip(" }") + ",\n    calls := true, creates := true }"
    print(cert)
    print("MAXS", maxs)


if __name__ == "__main__":
    main()
