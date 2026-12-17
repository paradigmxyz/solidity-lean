import Certify.Schema.Document
import Certify.Translation.InitialFailure

/-!
# Portable counterexamples

A client using IEEE doubles must also be able to read the *exact* offending
transaction. Use the interchange's canonical decimal strings for words and
gas, and plain JSON integers only for ordinals, selectors, counts and bytes.
-/

namespace Certify.Translation
open Lean Certify.Schema

namespace ReceiptJson

private structure Input where
  sender : BigInt
  selector : Nat
  value : BigInt
  args : List BigInt
  storage : List (BigInt × BigInt)
  deriving ToJson, FromJson

private structure Result where
  blocks : Nat
  reserve : BigInt
  success : Bool
  output : List Nat
  logs : List (List BigInt × List Nat)
  slots : List (BigInt × BigInt)
  deriving ToJson, FromJson

private structure Record where
  index : Nat
  input : Input
  result : Result
  deriving ToJson, FromJson

private def word (n : Nat) : BigInt := ⟨n⟩
private def words (xs : List (Nat × Nat)) := xs.map fun (a, b) => (word a, word b)
private def nat (w : BigInt) := w.val.toNat
private def nats (xs : List (BigInt × BigInt)) := xs.map fun (a, b) => (nat a, nat b)

private def encode (c : Counterexample) : Json :=
  let i := c.input
  let r := c.result
  toJson ({ index := c.index
            input := ⟨word i.sender, i.selector, word i.value, i.args.map word, words i.storage⟩
            result := ⟨r.blocks, word r.reserve, r.success, r.output,
              r.logs.map (fun (ts, bs) => (ts.map word, bs)), words r.slots⟩ } : Record)

-- Reject map aliases and out-of-range words even if the numerical
-- semantics would silently reduce or ignore one of the entries.
private def canonicalSlots (xs : List (Nat × Nat)) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  for (k, v) in xs do
    if k ≥ 2^256 || v ≥ 2^256 || seen.contains k then return false
    seen := seen.insert k
  return true

private def decode (j : Json) : Except String Counterexample := do
  let v : Record ← fromJson? j
  let i := v.input
  let r := v.result
  unless v.index < 2^32 && i.selector < 2^32 && r.blocks < 2^32 &&
      r.output.all (· < 256) && r.logs.all (fun x => x.2.all (· < 256)) do
    throw "out-of-range counterexample field"
  let c : Counterexample := ⟨v.index,
    ⟨nat i.sender, i.selector, nat i.value, i.args.map nat, nats i.storage⟩,
    ⟨r.blocks, nat r.reserve, r.success, r.output,
      r.logs.map (fun (ts, bs) => (ts.map nat, bs)), nats r.slots⟩⟩
  -- In particular, an Int.toNat conversion may never discard a sign.
  unless encode c == j && c.input.sender < 2^160 && c.input.value < 2^256 &&
      c.input.args.all (· < 2^256) && canonicalSlots c.input.storage &&
      canonicalSlots c.result.slots &&
      c.result.logs.all (fun (ts, _) => ts.length ≤ 4 && ts.all (· < 2^256)) do
    throw "noncanonical counterexample"
  return c

instance : ToJson Counterexample := ⟨encode⟩
instance : FromJson Counterexample := ⟨decode⟩

/-- The legacy wire format denotes a call. A constructor failure has its
own tag and an exact post-deployment state, not a fictitious calldata. -/
private structure Failure where
  clause : InitialClause
  storage : List (BigInt × BigInt)
  deriving FromJson, ToJson

private def describe : Violation → Json
  | .call v => encode v
  | .creation v => Json.mkObj [("creation", toJson (Failure.mk v.clause (words v.storage)))]

private def violation (j : Json) : Except String Violation := do
  let .ok obj := j.getObjVal? "creation" | return .call (← decode j)
  let f : Failure ← fromJson? obj
  let v : InitialFailure := ⟨f.clause, nats f.storage⟩
  unless describe (.creation v) == j && canonicalSlots v.storage do
    throw "noncanonical deployment counterexample"
  return .creation v

instance : ToJson Violation := ⟨describe⟩
instance : FromJson Violation := ⟨violation⟩

end ReceiptJson
end Certify.Translation
