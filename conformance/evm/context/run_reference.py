"""Run the context cases through the reference: ethereum/execution-specs' Osaka process_message.

    EXECUTION_SPECS/.venv/bin/python -I run_reference.py CASES.jsonl OUT.jsonl [--warmth W]
        [--mutate M]

Runs in the virtual environment of an execution-specs checkout at the commit
../differential/differential.toml pins. For each case it builds, in the specification's own types,
the call `SolidCore.Verify.Generic.runAt` states: the message `messageFromWith` builds (the caller
to the code at 0x1000, depth 0, value transferred, precompiles enabled) in the block environment
`Statement.blockEnv` gives, from the pre-state `preStateFrom` gives (the code at 0x1000 with nonce 1
and the call's storage; the caller with nonce 0, empty code and exactly the call value), and runs
the fork's process_message on it. Nothing here imports the model: these are the values README.md
lists, written again from the statement's definitions.

It writes what `Observable` holds: success (no error), the output, the logs (on success only, as
process_message_call keeps them), and the storage of 0x1000 at the case's slots, read from the
state after the call (process_message restores the state on an error), and the slots of 0x1000 a
successful call wrote (generate.py --written adds them to a second pass). An EVM error (a revert,
running out of gas, an invalid opcode) is a result with success false. A Python exception is a
harness error, not a result: its row has a null result and the exception in "error", and the run
exits 1 after writing every row, so that no comparison reads an incomplete observation.

--warmth names the accessed sets the message starts with:
  stated       empty, as runWithFrom's `Substate.empty`: the gate, which must match the model.
  transaction  the accessed addresses a transaction to 0x1000 from the caller starts with
               (prepare_message): the origin, the precompiles, the coinbase (EIP-3651) and the
               target. Only the warm set changes: the sender's nonce is not bumped (the
               caller-nonce control measures that). compare.py reports where it differs from the
               model as a measured divergence.

--mutate changes one input on the reference side only; compare.py must refuse every such run:
  value-zero   the message carries no value (the caller keeps its balance).
  origin       the transaction's origin is not the caller.
  balance      the caller holds one wei more than the call value.
  no-transfer  the message does not transfer its value.
  chain-id     the block's chain id is 2.
  block-hash   block 0's hash is not zero.
  caller-nonce the caller has nonce 1, as a transaction's sender has once process_transaction
               bumps it; EXTCODEHASH of a caller with no balance tells the two apart.
"""

import argparse
import json
import sys

from ethereum.crypto.hash import Hash32, keccak256
from ethereum.forks.osaka import state_tracker as tracker
from ethereum.forks.osaka import vm
from ethereum.forks.osaka.vm.interpreter import process_message
from ethereum.forks.osaka.vm.precompiled_contracts.mapping import PRE_COMPILED_CONTRACTS
from ethereum.state import Account
from ethereum.state_mpt import State, set_account, set_storage, store_code
from ethereum_types.bytes import Bytes, Bytes20, Bytes32
from ethereum_types.numeric import U64, U256, Uint

SELF = 0x1000
WARMTHS = ("stated", "transaction")
MUTATIONS = ("value-zero", "origin", "balance", "no-transfer", "chain-id", "block-hash",
             "caller-nonce")


def num(value: str) -> int:
    if not value.startswith("0x"):
        raise ValueError(f"no 0x prefix: {value}")
    return int(value, 16)


def raw(value: str) -> bytes:
    if not value.startswith("0x"):
        raise ValueError(f"no 0x prefix: {value}")
    return bytes.fromhex(value[2:])


def address(n: int) -> Bytes20:
    return Bytes20(n.to_bytes(20, "big"))


def word(n: int) -> Bytes32:
    return Bytes32(n.to_bytes(32, "big"))


def run(case: dict, warmth: str, mutate: str | None) -> tuple[dict, list[str]]:
    caller = num(case["caller"])
    gas = num(case["gas"])
    code = raw(case["code"])
    value = num(case["callvalue"])
    me, them = address(SELF), address(caller)

    state = State()
    set_account(state, me, Account(nonce=Uint(1), balance=U256(0),
                                   code_hash=store_code(state, Bytes(code))))
    for k, v in case["storage"]:
        set_storage(state, me, word(num(k)), U256(num(v)))
    balance = value + 1 if mutate == "balance" else value
    nonce = 1 if mutate == "caller-nonce" else 0
    set_account(state, them, Account(nonce=Uint(nonce), balance=U256(balance),
                                      code_hash=store_code(state, Bytes(b""))))

    block_state = tracker.BlockState(pre_state=state)
    # Statement.blockEnv. It is block 1 and lists no hashes. A chain at block 1 knows block 0's
    # hash, which the specification indexes (block_hashes[-1]) where the model reads 0 for a
    # missing hash, so block 0's hash is the zero word the model reads.
    block_env = vm.BlockEnvironment(
        chain_id=U64(2 if mutate == "chain-id" else 1),
        state=block_state,
        block_gas_limit=Uint(30_000_000),
        block_hashes=[Hash32(keccak256(b"0") if mutate == "block-hash" else bytes(32))],
        coinbase=address(0),
        number=Uint(1),
        base_fee_per_gas=Uint(0),
        time=U256(1),
        prev_randao=Bytes32(bytes(32)),
        excess_blob_gas=U64(0),
        parent_beacon_block_root=Hash32(bytes(32)),
    )
    origin = address((caller + 1) % 2**160) if mutate == "origin" else them
    tx_env = vm.TransactionEnvironment(
        origin=origin,
        gas_price=Uint(0),
        gas=Uint(gas),
        access_list_addresses=set(),
        access_list_storage_keys=set(),
        state=tracker.TransactionState(parent=block_state),
        blob_versioned_hashes=(),
        authorizations=(),
        index_in_block=Uint(0),
        tx_hash=None,
    )
    warm = set()
    if warmth == "transaction":
        warm = {origin, block_env.coinbase, me, *PRE_COMPILED_CONTRACTS.keys()}
    message = vm.Message(
        block_env=block_env,
        tx_env=tx_env,
        caller=them,
        target=me,
        current_target=me,
        gas=Uint(gas),
        value=U256(0 if mutate == "value-zero" else value),
        data=Bytes(raw(case["calldata"])),
        code_address=me,
        code=Bytes(code),
        depth=Uint(0),
        should_transfer_value=mutate != "no-transfer",
        is_static=False,
        accessed_addresses=warm,
        accessed_storage_keys=set(),
        disable_precompiles=False,
        parent_evm=None,
    )
    evm = process_message(message)
    success = evm.error is None
    logs = [{"topics": [hex(int.from_bytes(t, "big")) for t in log.topics],
             "data": "0x" + bytes(log.data).hex()} for log in evm.logs] if success else []
    storage = [[hex(num(k)), hex(int(tracker.get_storage(tx_env.state, me, word(num(k)))))]
               for k in case["slots"]]
    written = sorted(int.from_bytes(k, "big")
                     for k in tx_env.state.storage_writes.get(me, {})) if success else []
    return {"success": success, "output": "0x" + bytes(evm.output).hex(), "logs": logs,
            "storage": storage}, [hex(k) for k in written]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("cases")
    parser.add_argument("out")
    parser.add_argument("--warmth", choices=WARMTHS, default="stated")
    parser.add_argument("--mutate", choices=MUTATIONS)
    args = parser.parse_args()
    rows, raised = [], 0
    with open(args.cases) as f:
        for line in f:
            if not line.strip():
                continue
            case = json.loads(line)
            row = {"id": case["id"]}
            try:
                result, written = run(case, args.warmth, args.mutate)
                row.update(result=result, written=written)
            except Exception as e:  # noqa: BLE001 - a harness error; the run fails below.
                row.update(result=None, written=[], error=f"{type(e).__name__}: {e}")
                raised += 1
            rows.append(json.dumps(row, separators=(",", ":")))
    with open(args.out, "w") as f:
        f.write("".join(r + "\n" for r in rows))
    print(f"run_reference: {len(rows)} cases, {raised} raised "
          f"(warmth {args.warmth}, mutate {args.mutate or 'none'})")
    if not rows:
        print("run_reference: no cases", file=sys.stderr)
    return 1 if raised or not rows else 0


if __name__ == "__main__":
    sys.exit(main())
