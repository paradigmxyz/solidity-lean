import Certify.SpecConnect.SpecExport
import Certify.Translation.Specification
import Certify.Translation.PolicyScope

/-!
# Selecting a user property

The document is an independently pinned policy, not evidence of how a
front end interpreted comments. Prove every runtime clause of the selected
contract. Do not erase constructor specifications, ghost updates, an
unresolved import graph or an assumption list to make a run succeed.
-/

namespace Certify.Translation.Policy
open Lean SolidCore.Spec

structure Selection where
  /-- Digest of the external document, or of the file for an inline policy. -/
  digest : String
  bundle : Bundle
  inlineSource : Bool := false

/-- The digest covers every path, file and ordered remapping, but not
the choice of entry. Check the latter separately, even when two entries
have identical contents. The decoder has recomputed the document digest. -/
def select (body : Json) (contract source runtime : String)
    (imports : Option (String × String) := none) : Except String Bundle := do
  let d ← SpecConnect.decodeSpecExport body
  unless d.manifest.sourceSha256 == source do throw "policy: expected the selected source"
  match d.closure, imports with
  | none, none => pure ()
  | some c, some (entry, digest) =>
    unless c.source_closure_sha256 == digest && "closure/" ++ d.manifest.source == entry &&
        c.sources.any (fun f => f.path == d.manifest.source && f.sha256 == source) do
      throw "policy: import closure or entry mismatch"
  | _, _ => throw "policy: import closure or entry mismatch"
  unless d.manifest.bytecodeSha256.isEmpty || d.manifest.bytecodeSha256 == runtime do
    throw "policy: runtime mismatch"
  unless d.trusted.isEmpty do throw "policy: trusted assumptions are not supported"
  let c ← d.contract contract
  let b := c.bundle
  unless c.name == contract && b.spec.name == contract && !b.spec.specs.isEmpty do
    throw "policy: expected the selected contract and at least one runtime clause"
  let [wire] := d.contracts.filter (·.name == contract) | throw "policy: ambiguous contract"
  unless wire.ctor_refused.isNone && b.spec.ctor.isNone &&
      !wire.ctor_ghost_sets_declared && wire.ctor_ghost_sets.isEmpty do
    throw "policy: ambiguous, refused or stateful constructor specification"
  -- The exporter keeps constructor clauses beside the runtime bundle.
  -- Interpret them there only when they need no private function table.
  let b ← match wire.ctor_export with
    | none => pure b
    | some k => do
      unless k.fns.isEmpty && k.fuel == 0 && k.succeeds_if.isEmpty && !k.ensures.isEmpty &&
          Term.ClosedList [] 0 k.requires && Term.ClosedList [] 0 k.ensures do
        throw "policy: expected closed constructor requires and nonempty ensures"
      let cs : CtorSpec := ⟨k.params, k.requires, k.ensures⟩
      pure { b with spec := { b.spec with ctor := some cs } }
  unless wire.ghost_sets.isEmpty && wire.ghost_refused.isEmpty && supported b do
    throw "policy: expected closed nonpayable specifications without ghosts or opaque calls"
  unless scopeOK b do throw "policy: invalid argument, return, state or variable scope"
  return b

def Selection.summary (x : Selection) : Json :=
  let key := if x.inlineSource then "source_sha256" else "sha256"
  let report := Json.mkObj [(key, toJson x.digest),
    ("invariants", toJson x.bundle.spec.invariants.length),
    ("functions", toJson (x.bundle.spec.specs.map fun f => Json.mkObj [
      ("name", toJson f.name), ("selector", toJson f.selector),
      ("requires", toJson f.requires.length), ("ensures", toJson f.ensures.length),
      ("succeeds_if", toJson f.succeedsIf.length)]))]

  match x.bundle.spec.ctor with
  | none => report
  | some cs => report.setObjVal! "constructor" (Json.mkObj [
      ("arguments", toJson cs.params.length), ("requires", toJson cs.requires.length),
      ("ensures", toJson cs.ensures.length)])

end Certify.Translation.Policy
