import Certify.Loop.AnyCaller
import Certify.Tests.Loop.AnyCaller.Spec

/-! The route's checks before any declaration, on Counter's export: the plan, and refusals with
their reasons. -/

open Certify.Loop.AnyCaller SolidCore.Spec

namespace Certify.Tests.Loop.AnyCallerPlan

def hex : String := "34603b575f3560e01c806306661abd1460515780636d5433e61460b5578063a4d66daf14605a578063b20eb4c4146072578063d09de08a146064575b5f5ffd5b6011602052634e487b715f526024601cfd5b5f545f5260205ff35b6001545f5260205ff35b5f546001018015603f575f55005b60243610603b576004355f54818101818110603f576001541060d757905f035f60a7565b50906001018015603f579060010160015b816096571560b357505f555b005b60443610603b5760043560243580821060d057505f5260205ff35b5f5260205ff35b636f76657260e01b6004602080526040526060526308c379a05f526064601cfd"
def src : String := "f1c87a334b8db31fc8f80541febeaf8617318d20b685634f44e26c74146ad326"
def m : Manifest := Verify.Phase2.CounterCaller.Spec.manifest
def b : Bundle := Verify.Phase2.CounterCaller.Spec.Counter

def reason : Except Refusal Plan → String
  | .error r => r.reason
  | .ok _ => "planned"

#guard match plan counter m b hex src with
  | .ok p => p.route == "no-sender-reference" && p.idx == 1 && p.notes.isEmpty && p.value.isSome &&
      p.bytesSha == "509845d3b18cf635ec7ee9b1a9d225cfeec995099a9f5e0d55f27ae6559f411d"
  | .error _ => false

#guard reason (plan { counter with specName := "Counter.nope" } m b hex src) ==
  "Counter.nope: no single function spec of that name"

#guard reason (plan counter m b "zz" src) == "the run's runtime bytecode is not hex"

#guard reason (plan counter m b hex ("0".pushn '0' 63)) ==
  "the export's manifest is of a source with SHA-256 " ++ src ++ ", not the run's (" ++
    "0".pushn '0' 63 ++ ")"

/-- bump's ensures replaced by `msg.sender == 0x2000`. -/
def senderBundle : Bundle :=
  { b with spec := { b.spec with specs := b.spec.specs.map fun s =>
      if s.name == "Counter.bump" then
        { s with ensures := [.bin .eq (.env .sender) (.lit 8192)] } else s } }

#guard match plan counter m senderBundle hex src with
  | .ok p => p.route == "sender-reference" && p.notes.length == 1
  | .error _ => false

end Certify.Tests.Loop.AnyCallerPlan
