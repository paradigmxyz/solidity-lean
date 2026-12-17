import Certify.Tests.Footprint.Tok
import Certify.Tests.Footprint.Specs
import Certify.Statement.Command
import Certify.SpecConnect.Under
import Verify.ShapeSpecExport
import Verify.ShapeBundle
import Verify.ShapeGeneric
import Verify.Spec.GhostStep

/-! # The statement under each call's footprint premise

`certify_statement` (statement expected) on the Lean-built `Tok` (Certify/Tests/Footprint/Tok.lean)
with each spec of Certify/Tests/Footprint/Specs.lean as the run's export:

* `TokFlat` (`transfer`, a mapping) and `TokNested` (`approve`, a mapping of mappings): the statement
  is `Certify.Generic.ExpectedUnder P src spec runtimeBytes` with `P` the footprint premise of the
  spec's functions, `CallFootprintSep 8192 [(selector, address positions, slots, nested slots)]`,
  which the statement part recomputes from the contract and the export and checks against the
  configuration's `premise`;
* `TokPing` (`ping`, no mapping): no premise, `Generic.Expected` as before (its digest is pinned
  in Certify/Tests/Footprint/Companion.lean);
* `TokGlobal`: `ping`'s spec with the refuted global premise `NestedSlotsSeparated [] [1]` as an
  assumption, which the companion refuses (Companion.lean).

Refused: a statement that leaves the premise out of a spec over mappings, one whose premise is not
the spec's, one that names a premise a spec over no mapping does not need, and the global premise
in place of the footprint one.

`TokWide` is no run: its values are written by hand, as the generator writes them except that
`runtimeBytes` is the list literal `[256]`, an entry that is not a byte, for check-final's
fresh-byte gate (Certify/Tests/Footprint/FreshByte.lean), which refuses it as malformed rather than
stale. `TokOdd` is written the same way with `runtimeBytes` the numeral `0` under an inline
`OfNat Nat 0` instance that evaluates to `1`, which the gate refuses as not a canonical literal. -/

namespace Certify.Tests.Footprint.Export
/-- The runtime bytes of these runs (statement controls only; no final is built from them). -/
def bytecode : List Nat := [0]
end Certify.Tests.Footprint.Export

namespace Certified.TokFlat.gen.Tok.Spec
abbrev Tok := Certify.Tests.Footprint.flatB
end Certified.TokFlat.gen.Tok.Spec
namespace Certified.TokNested.gen.Tok.Spec
abbrev Tok := Certify.Tests.Footprint.nestedB
end Certified.TokNested.gen.Tok.Spec
namespace Certified.TokPing.gen.Tok.Spec
abbrev Tok := Certify.Tests.Footprint.pingB
end Certified.TokPing.gen.Tok.Spec
namespace Certified.TokGlobal.gen.Tok.Spec
abbrev Tok := Certify.Tests.Footprint.pingB
end Certified.TokGlobal.gen.Tok.Spec
namespace Certified.TokPing2.gen.Tok.Spec
abbrev Tok := Certify.Tests.Footprint.pingB
end Certified.TokPing2.gen.Tok.Spec
namespace Certified.TokBad.gen.Tok.Spec
abbrev Tok := Certify.Tests.Footprint.flatB
end Certified.TokBad.gen.Tok.Spec

namespace Certify.Tests.Footprint
/-- The configurations, for the final proof's control (Companion.lean). -/
def flatCfg : String := r#"{"name":"TokFlat","contract":"Tok","hex":"00","shape":{"kind":"certified","contract":"Certify.Tests.Footprint.Tok.contract?","fuel":"Certify.Tests.Footprint.Tok.fuel","valid":"SolidCore.Refinement.Shapes.genericValid (Certify.Tests.Footprint.Tok.fns) (Certify.Tests.Footprint.Tok.storageLit)","gas":"fun _ => 100","env":[],"spec_modules":["Certify.SpecConnect.Under"],"proof_module":"TokFlat.Shape","proof":"hpub","allowed_export":true,"spec_export":{"ctx":"SolidCore.Refinement.Shapes.ctxOfCall","step":"SolidCore.Refinement.Shapes.exportStep Certified.TokFlat.gen.Tok.Spec.Tok"},"nonvacuous":"hnv","statement":"expected","source_unit":"Certify.Tests.Footprint.Tok.importedSourceUnit","source_contract":"Tok","storage":"Certify.Tests.Footprint.Tok.storageLit","entries":[{"signature":"transfer(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnT","sel":2835717307,"arity":2},{"signature":"approve(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnA","sel":157198259,"arity":2},{"signature":"ping()","fn":"Certify.Tests.Footprint.Tok.fnP","sel":1547088262,"arity":0}],"premise":"SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])]","export_ns":"Certify.Tests.Footprint.Export"}}"#
def nestedCfg : String := r#"{"name":"TokNested","contract":"Tok","hex":"00","shape":{"kind":"certified","contract":"Certify.Tests.Footprint.Tok.contract?","fuel":"Certify.Tests.Footprint.Tok.fuel","valid":"SolidCore.Refinement.Shapes.genericValid (Certify.Tests.Footprint.Tok.fns) (Certify.Tests.Footprint.Tok.storageLit)","gas":"fun _ => 100","env":[],"spec_modules":["Certify.SpecConnect.Under"],"proof_module":"TokNested.Shape","proof":"hpub","allowed_export":true,"spec_export":{"ctx":"SolidCore.Refinement.Shapes.ctxOfCall","step":"SolidCore.Refinement.Shapes.exportStep Certified.TokNested.gen.Tok.Spec.Tok"},"nonvacuous":"hnv","statement":"expected","source_unit":"Certify.Tests.Footprint.Tok.importedSourceUnit","source_contract":"Tok","storage":"Certify.Tests.Footprint.Tok.storageLit","entries":[{"signature":"transfer(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnT","sel":2835717307,"arity":2},{"signature":"approve(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnA","sel":157198259,"arity":2},{"signature":"ping()","fn":"Certify.Tests.Footprint.Tok.fnP","sel":1547088262,"arity":0}],"premise":"SolidCore.Spec.CallFootprintSep 8192 [(157198259, [0], [], [1])]","export_ns":"Certify.Tests.Footprint.Export"}}"#
end Certify.Tests.Footprint

set_option maxHeartbeats 4000000 in
certify_statement r#"{"name":"TokFlat","contract":"Tok","hex":"00","shape":{"kind":"certified","contract":"Certify.Tests.Footprint.Tok.contract?","fuel":"Certify.Tests.Footprint.Tok.fuel","valid":"SolidCore.Refinement.Shapes.genericValid (Certify.Tests.Footprint.Tok.fns) (Certify.Tests.Footprint.Tok.storageLit)","gas":"fun _ => 100","env":[],"spec_modules":["Certify.SpecConnect.Under"],"proof_module":"TokFlat.Shape","proof":"hpub","allowed_export":true,"spec_export":{"ctx":"SolidCore.Refinement.Shapes.ctxOfCall","step":"SolidCore.Refinement.Shapes.exportStep Certified.TokFlat.gen.Tok.Spec.Tok"},"nonvacuous":"hnv","statement":"expected","source_unit":"Certify.Tests.Footprint.Tok.importedSourceUnit","source_contract":"Tok","storage":"Certify.Tests.Footprint.Tok.storageLit","entries":[{"signature":"transfer(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnT","sel":2835717307,"arity":2},{"signature":"approve(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnA","sel":157198259,"arity":2},{"signature":"ping()","fn":"Certify.Tests.Footprint.Tok.fnP","sel":1547088262,"arity":0}],"premise":"SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])]","export_ns":"Certify.Tests.Footprint.Export"}}"#

set_option maxHeartbeats 4000000 in
certify_statement r#"{"name":"TokNested","contract":"Tok","hex":"00","shape":{"kind":"certified","contract":"Certify.Tests.Footprint.Tok.contract?","fuel":"Certify.Tests.Footprint.Tok.fuel","valid":"SolidCore.Refinement.Shapes.genericValid (Certify.Tests.Footprint.Tok.fns) (Certify.Tests.Footprint.Tok.storageLit)","gas":"fun _ => 100","env":[],"spec_modules":["Certify.SpecConnect.Under"],"proof_module":"TokNested.Shape","proof":"hpub","allowed_export":true,"spec_export":{"ctx":"SolidCore.Refinement.Shapes.ctxOfCall","step":"SolidCore.Refinement.Shapes.exportStep Certified.TokNested.gen.Tok.Spec.Tok"},"nonvacuous":"hnv","statement":"expected","source_unit":"Certify.Tests.Footprint.Tok.importedSourceUnit","source_contract":"Tok","storage":"Certify.Tests.Footprint.Tok.storageLit","entries":[{"signature":"transfer(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnT","sel":2835717307,"arity":2},{"signature":"approve(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnA","sel":157198259,"arity":2},{"signature":"ping()","fn":"Certify.Tests.Footprint.Tok.fnP","sel":1547088262,"arity":0}],"premise":"SolidCore.Spec.CallFootprintSep 8192 [(157198259, [0], [], [1])]","export_ns":"Certify.Tests.Footprint.Export"}}"#

set_option maxHeartbeats 4000000 in
certify_statement r#"{"name":"TokPing","contract":"Tok","hex":"00","shape":{"kind":"certified","contract":"Certify.Tests.Footprint.Tok.contract?","fuel":"Certify.Tests.Footprint.Tok.fuel","valid":"SolidCore.Refinement.Shapes.genericValid (Certify.Tests.Footprint.Tok.fns) (Certify.Tests.Footprint.Tok.storageLit)","gas":"fun _ => 100","env":[],"spec_modules":["Certify.SpecConnect.Under"],"proof_module":"TokPing.Shape","proof":"hpub","allowed_export":true,"spec_export":{"ctx":"SolidCore.Refinement.Shapes.ctxOfCall","step":"SolidCore.Refinement.Shapes.exportStep Certified.TokPing.gen.Tok.Spec.Tok"},"nonvacuous":"hnv","statement":"expected","source_unit":"Certify.Tests.Footprint.Tok.importedSourceUnit","source_contract":"Tok","storage":"Certify.Tests.Footprint.Tok.storageLit","entries":[{"signature":"transfer(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnT","sel":2835717307,"arity":2},{"signature":"approve(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnA","sel":157198259,"arity":2},{"signature":"ping()","fn":"Certify.Tests.Footprint.Tok.fnP","sel":1547088262,"arity":0}],"export_ns":"Certify.Tests.Footprint.Export"}}"#

set_option maxHeartbeats 4000000 in
certify_statement r#"{"name":"TokGlobal","contract":"Tok","hex":"00","shape":{"kind":"certified","contract":"Certify.Tests.Footprint.Tok.contract?","fuel":"Certify.Tests.Footprint.Tok.fuel","valid":"SolidCore.Refinement.Shapes.genericValid (Certify.Tests.Footprint.Tok.fns) (Certify.Tests.Footprint.Tok.storageLit)","gas":"fun _ => 100","env":["SolidCore.Spec.NestedSlotsSeparated [] [1]"],"spec_modules":["Certify.SpecConnect.Under"],"proof_module":"TokGlobal.Shape","proof":"hpub","allowed_export":true,"spec_export":{"ctx":"SolidCore.Refinement.Shapes.ctxOfCall","step":"SolidCore.Refinement.Shapes.exportStep Certified.TokGlobal.gen.Tok.Spec.Tok"},"nonvacuous":"hnv","statement":"expected","source_unit":"Certify.Tests.Footprint.Tok.importedSourceUnit","source_contract":"Tok","storage":"Certify.Tests.Footprint.Tok.storageLit","entries":[{"signature":"transfer(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnT","sel":2835717307,"arity":2},{"signature":"approve(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnA","sel":157198259,"arity":2},{"signature":"ping()","fn":"Certify.Tests.Footprint.Tok.fnP","sel":1547088262,"arity":0}],"export_ns":"Certify.Tests.Footprint.Export"}}"#

/-- info: def Certified.TokFlat.Final.Statement : Prop :=
List.map (fun x => x.toNat) Certified.TokFlat.Final.code.data.toList = Certified.TokFlat.Final.runtimeBytes ∧
  Certify.Generic.ExpectedUnder (SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])])
    Certified.TokFlat.Final.src Certified.TokFlat.Final.spec Certified.TokFlat.Final.runtimeBytes -/
#guard_msgs (whitespace := lax) in
#print Certified.TokFlat.Final.Statement

-- Refused: a spec over mappings stated without its premise.
/-- error: {"message":"shape.json: the spec's functions read mappings, so the statement needs each call's footprint premise (premise: SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])])","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"TokBad","contract":"Tok","hex":"00","shape":{"kind":"certified","contract":"Certify.Tests.Footprint.Tok.contract?","fuel":"Certify.Tests.Footprint.Tok.fuel","valid":"SolidCore.Refinement.Shapes.genericValid (Certify.Tests.Footprint.Tok.fns) (Certify.Tests.Footprint.Tok.storageLit)","gas":"fun _ => 100","env":[],"spec_modules":["Certify.SpecConnect.Under"],"proof_module":"TokBad.Shape","proof":"hpub","allowed_export":true,"spec_export":{"ctx":"SolidCore.Refinement.Shapes.ctxOfCall","step":"SolidCore.Refinement.Shapes.exportStep Certified.TokBad.gen.Tok.Spec.Tok"},"nonvacuous":"hnv","statement":"expected","source_unit":"Certify.Tests.Footprint.Tok.importedSourceUnit","source_contract":"Tok","storage":"Certify.Tests.Footprint.Tok.storageLit","entries":[{"signature":"transfer(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnT","sel":2835717307,"arity":2},{"signature":"approve(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnA","sel":157198259,"arity":2},{"signature":"ping()","fn":"Certify.Tests.Footprint.Tok.fnP","sel":1547088262,"arity":0}],"export_ns":"Certify.Tests.Footprint.Export"}}"#

-- Refused: a premise that is not the spec's.
/-- error: {"message":"shape.json: premise \"SolidCore.Spec.CallFootprintSep 8192 [(157198259, [0], [], [1])]\" is not the spec's footprint premise SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])]","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"TokBad","contract":"Tok","hex":"00","shape":{"kind":"certified","contract":"Certify.Tests.Footprint.Tok.contract?","fuel":"Certify.Tests.Footprint.Tok.fuel","valid":"SolidCore.Refinement.Shapes.genericValid (Certify.Tests.Footprint.Tok.fns) (Certify.Tests.Footprint.Tok.storageLit)","gas":"fun _ => 100","env":[],"spec_modules":["Certify.SpecConnect.Under"],"proof_module":"TokBad.Shape","proof":"hpub","allowed_export":true,"spec_export":{"ctx":"SolidCore.Refinement.Shapes.ctxOfCall","step":"SolidCore.Refinement.Shapes.exportStep Certified.TokBad.gen.Tok.Spec.Tok"},"nonvacuous":"hnv","statement":"expected","source_unit":"Certify.Tests.Footprint.Tok.importedSourceUnit","source_contract":"Tok","storage":"Certify.Tests.Footprint.Tok.storageLit","entries":[{"signature":"transfer(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnT","sel":2835717307,"arity":2},{"signature":"approve(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnA","sel":157198259,"arity":2},{"signature":"ping()","fn":"Certify.Tests.Footprint.Tok.fnP","sel":1547088262,"arity":0}],"premise":"SolidCore.Spec.CallFootprintSep 8192 [(157198259, [0], [], [1])]","export_ns":"Certify.Tests.Footprint.Export"}}"#

-- Refused: the global premise in place of the footprint one.
/-- error: {"message":"shape.json: the spec's functions read mappings, so the statement needs each call's footprint premise (premise: SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])])","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"TokBad","contract":"Tok","hex":"00","shape":{"kind":"certified","contract":"Certify.Tests.Footprint.Tok.contract?","fuel":"Certify.Tests.Footprint.Tok.fuel","valid":"SolidCore.Refinement.Shapes.genericValid (Certify.Tests.Footprint.Tok.fns) (Certify.Tests.Footprint.Tok.storageLit)","gas":"fun _ => 100","env":["SolidCore.Spec.MapSlotsSeparated [0]"],"spec_modules":["Certify.SpecConnect.Under"],"proof_module":"TokBad.Shape","proof":"hpub","allowed_export":true,"spec_export":{"ctx":"SolidCore.Refinement.Shapes.ctxOfCall","step":"SolidCore.Refinement.Shapes.exportStep Certified.TokBad.gen.Tok.Spec.Tok"},"nonvacuous":"hnv","statement":"expected","source_unit":"Certify.Tests.Footprint.Tok.importedSourceUnit","source_contract":"Tok","storage":"Certify.Tests.Footprint.Tok.storageLit","entries":[{"signature":"transfer(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnT","sel":2835717307,"arity":2},{"signature":"approve(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnA","sel":157198259,"arity":2},{"signature":"ping()","fn":"Certify.Tests.Footprint.Tok.fnP","sel":1547088262,"arity":0}],"export_ns":"Certify.Tests.Footprint.Export"}}"#

-- Refused: a premise for a spec that reads no mapping.
/-- error: {"message":"shape.json: premise \"SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])]\": the spec's functions read no mapping, so the statement has no premise","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"TokPing2","contract":"Tok","hex":"00","shape":{"kind":"certified","contract":"Certify.Tests.Footprint.Tok.contract?","fuel":"Certify.Tests.Footprint.Tok.fuel","valid":"SolidCore.Refinement.Shapes.genericValid (Certify.Tests.Footprint.Tok.fns) (Certify.Tests.Footprint.Tok.storageLit)","gas":"fun _ => 100","env":[],"spec_modules":["Certify.SpecConnect.Under"],"proof_module":"TokPing2.Shape","proof":"hpub","allowed_export":true,"spec_export":{"ctx":"SolidCore.Refinement.Shapes.ctxOfCall","step":"SolidCore.Refinement.Shapes.exportStep Certified.TokPing2.gen.Tok.Spec.Tok"},"nonvacuous":"hnv","statement":"expected","source_unit":"Certify.Tests.Footprint.Tok.importedSourceUnit","source_contract":"Tok","storage":"Certify.Tests.Footprint.Tok.storageLit","entries":[{"signature":"transfer(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnT","sel":2835717307,"arity":2},{"signature":"approve(address,uint256)","fn":"Certify.Tests.Footprint.Tok.fnA","sel":157198259,"arity":2},{"signature":"ping()","fn":"Certify.Tests.Footprint.Tok.fnP","sel":1547088262,"arity":0}],"premise":"SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])]","export_ns":"Certify.Tests.Footprint.Export"}}"#

-- Not a byte list: `runtimeBytes` is `[256]`, the claim `TokFlat`'s over it.
namespace Certified.TokWide.Final
def runtimeBytes : List Nat := [256]
def code : ByteArray := ⟨(runtimeBytes.map UInt8.ofNat).toArray⟩
def Statement : Prop :=
  code.data.toList.map (·.toNat) = runtimeBytes ∧
    Certify.Generic.ExpectedUnder (SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])])
      Certified.TokFlat.Final.src Certified.TokFlat.Final.spec runtimeBytes
end Certified.TokWide.Final

-- Not a canonical literal: the numeral `0` under an inline `OfNat Nat 0` instance that makes it
-- `1` (no global instance, so nothing else elaborates through it).
namespace Certified.TokOdd.Final
def runtimeBytes : List Nat := [@OfNat.ofNat Nat (nat_lit 0) ⟨1⟩]
def code : ByteArray := ⟨(runtimeBytes.map UInt8.ofNat).toArray⟩
def Statement : Prop :=
  code.data.toList.map (·.toNat) = runtimeBytes ∧
    Certify.Generic.ExpectedUnder (SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])])
      Certified.TokFlat.Final.src Certified.TokFlat.Final.spec runtimeBytes
/-- The kernel's byte is `1`, not the `0` the numeral spells. -/
theorem runtimeBytes_eq : runtimeBytes = [1] := rfl
end Certified.TokOdd.Final
