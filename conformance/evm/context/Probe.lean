import Lean.Data.Json
import Verify.Generic.Expected

/-!
# The context probe: `runAt` on given calls

    lake env lean --run conformance/evm/context/Probe.lean CASES.jsonl OUT.jsonl

Evaluates `SolidCore.Verify.Generic.runAt`, the function the generic statements are made of
(`Final.Target.runWithFrom ctx.caller gas code call`: EthLib's `processMessage` on
`messageFromWith` from `preStateFrom`), on each line of `CASES.jsonl`, and writes the
`Observable` it returns. Nothing here restates a definition: the probe imports the statement's own
module and calls `runAt` on the values it reads.

A case is one JSON object per line, every number a `0x` hex string:

    {"id": ..., "caller": "0x..", "gas": "0x..", "code": "0x..", "calldata": "0x..",
     "callvalue": "0x..", "storage": [["0xslot", "0xvalue"], ...], "slots": ["0xslot", ...]}

The result is `{"id": ..., "result": null}` when `runAt` is `none` (the model gave no observation:
the probe writes every row and then exits 1), and otherwise
`{"id": ..., "result": {"success": .., "output": "0x..", "logs": [{"topics": ["0x..", ..],
"data": "0x.."}, ..], "storage": [["0xslot", "0xvalue"], ..]}}`, with the observation's storage
at each slot of `slots` (the observation is a function of every slot; the comparison asks it at
the slots either side may have touched).
-/

open Lean SolarTV SolidCore.Verify.Generic

namespace ContextProbe

def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
  else throw s!"not a hex digit: {c}"

def digits (s : String) : Except String (List Char) :=
  if s.startsWith "0x" then pure (s.toList.drop 2) else throw s!"no 0x prefix: {s}"

def natOfHex (s : String) : Except String Nat := do
  let cs ← digits s
  if cs.isEmpty then throw "an empty number"
  cs.foldlM (fun acc c => return acc * 16 + (← hexDigit c)) 0

def bytesOfHex (s : String) : Except String ByteArray := do
  let cs ← digits s
  if cs.length % 2 ≠ 0 then throw s!"odd hex length: {s}"
  let mut out : ByteArray := .empty
  let mut rest := cs
  while true do
    match rest with
    | a :: b :: tail =>
      out := out.push ((← hexDigit a) * 16 + (← hexDigit b)).toUInt8
      rest := tail
    | _ => break
  return out

def hexOfNat (n : Nat) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 n)

def hexOfBytes (bs : List Nat) : String :=
  "0x" ++ String.join (bs.map fun b =>
    let d := Nat.toDigits 16 b
    String.ofList (if d.length < 2 then '0' :: d else d))

def str (j : Json) (key : String) : Except String String := j.getObjValAs? String key

def natField (j : Json) (key : String) : Except String Nat := do natOfHex (← str j key)

def observe (slots : List Nat) : Option Observable → Json
  | none => Json.null
  | some o => Json.mkObj
      [("success", Json.bool o.success), ("output", Json.str (hexOfBytes o.output)),
       ("logs", Json.arr (o.logs.map fun (topics, data) => Json.mkObj
          [("topics", Json.arr (topics.map (Json.str ∘ hexOfNat)).toArray),
           ("data", Json.str (hexOfBytes data))]).toArray),
       ("storage", Json.arr (slots.map fun k =>
          Json.arr #[Json.str (hexOfNat k), Json.str (hexOfNat (o.storage k))]).toArray)]

open EthLib.Base EthLib.Execution EthLib.Execution.Evm in
/-- The slots of 0x1000 the call wrote, read from the state `processMessage` ends in on the very
message and pre-state `runWithFrom` gives it (`messageFromWith`, `preStateFrom`): a successful
call's storage writes, none for a failed one. The comparison asks both sides at these slots, so a
write only the model made is observed too. -/
def written (caller gas : Nat) (code : ByteArray) (call : Call) : List Nat :=
  match processMessage (Meter := Nat) .fusaka
      (SolidCore.Refinement.Target.messageFromWith caller gas code call)
      (SolidCore.Refinement.Target.preStateFrom caller code call) Substate.empty with
  | .ok ⟨evm, _⟩ =>
    if evm.error.isNone then
      match evm.state.storageWrites[SolidCore.Refinement.Target.address
          SolidCore.Refinement.selfAddress]? with
      | some slots => slots.keys.map fun k => k.toList.foldl (fun acc b => acc * 256 + b.toNat) 0
      | none => []
    else []
  | .error _ => []

def runLine (line : String) : Except String Json := do
  let j ← Json.parse line
  let id ← j.getObjVal? "id"
  let caller ← natField j "caller"
  let gas ← natField j "gas"
  let code ← bytesOfHex (← str j "code")
  let calldata ← bytesOfHex (← str j "calldata")
  let callvalue ← natField j "callvalue"
  let storage ← (← j.getObjValAs? (Array (Array String)) "storage").toList.mapM fun kv =>
    match kv.toList with
    | [k, v] => return ((← natOfHex k), (← natOfHex v))
    | _ => throw "a storage entry is not a pair"
  let slots ← (← j.getObjValAs? (Array String) "slots").toList.mapM natOfHex
  let call : Call := { calldata, callvalue, storage }
  return Json.mkObj [("id", id), ("result", observe slots (runAt ⟨caller⟩ gas code call)),
    ("written", Json.arr ((written caller gas code call).map (Json.str ∘ hexOfNat)).toArray)]

end ContextProbe

def main (args : List String) : IO UInt32 := do
  let [input, output] := args | do
    IO.eprintln "usage: Probe.lean CASES.jsonl OUT.jsonl"
    return 2
  let lines := (← IO.FS.lines input).filter (· ≠ "")
  let mut out := ""
  let mut n := 0
  let mut none := 0
  for line in lines do
    match ContextProbe.runLine line with
    | .ok j =>
      out := out ++ j.compress ++ "\n"
      n := n + 1
      if j.getObjValD "result" == Json.null then none := none + 1
    | .error e =>
      IO.eprintln s!"probe: line {n + 1}: {e}"
      return 1
  IO.FS.writeFile output out
  IO.println s!"probe: {n} cases, {none} without an observation"
  return if none = 0 ∧ n > 0 then 0 else 1
