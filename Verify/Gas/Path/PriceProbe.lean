import EthLib.Execution.Evm.Interpreter
import EthLib.Execution.Evm.Call.MessageCall
import SolidCore.Refinement.Statement

/-! # Price probes: the gas EthLib's own step charges for one opcode

probe code stack runs EthLib's step at Fusaka once, on the frame that starts code (pc 0) with
the given stack (top first) and gasStart gas, in the world of world: the contract's account at
selfAddress with balance 7, its slot 0 holding slot, warm when warm is set. It is the gas the
step charged, or none when the step fails. Verify/Gas/Path/PriceCheck.lean (written by solar's
tools/certify/gas_path.py from its price table) states one probe per entry of that table, each
checked by the kernel's evaluation of EthLib's step. -/

namespace Verify.Gas.Path.PriceProbe
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State
open SolidCore.Refinement

set_option autoImplicit false

/-- The gas a probe starts with. -/
def gasStart : Nat := 100000

/-- The contract's address. -/
abbrev self : Address := Target.address selfAddress

/-- The state: the contract's account (balance 7) and its slot 0 holding slot. -/
def world (slot : U256) : TransactionState :=
  TransactionState.ofBlock
    { preState :=
        { accounts := (∅ : Std.ExtTreeMap Address Account).insert self
            { nonce := 1, balance := 7, codeHash := default },
          storage := (∅ : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256)).insert self
            ((∅ : Std.ExtTreeMap Bytes32 U256).insert (U256.toBeBytes 0) slot),
          code := ∅ },
      accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }

/-- The substate: slot 0 of the contract accessed when warm. -/
def touched (warm : Bool) : Substate :=
  if warm then
    { Substate.empty with
      accessedStorageKeys := (Substate.empty.accessedStorageKeys).insert self
        ((∅ : Std.ExtTreeSet Bytes32).insert (U256.toBeBytes 0)) }
  else Substate.empty

/-- The message: Target.message's, with code. -/
def msg (code : ByteArray) : Message .fusaka :=
  Target.message code { calldata := ByteArray.empty, callvalue := 0, storage := [] }

/-- The gas EthLib's step charges at pc 0 of code, from stack (top first), or none when it
fails. -/
def probeAt (code : List UInt8) (stack : List U256) (slot : U256) (warm : Bool) (gas : Nat) :
    Option Nat :=
  if h : stack.length ≤ STACK_LIMIT then
    let f0 := startFrame (msg ⟨code.toArray⟩) (world slot) (touched warm) gas
    match step .fusaka {f0 with stack := ⟨stack, h⟩} with
    | .ok (.next f) => some (gas - f.gas)
    | _ => none
  else none

/-- probeAt with gasStart gas, slot 0 holding 0, cold. -/
def probe (code : List UInt8) (stack : List U256) : Option Nat := probeAt code stack 0 false gasStart


end Verify.Gas.Path.PriceProbe
