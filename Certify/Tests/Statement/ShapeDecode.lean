import Certify.Statement.Command

/-! # The shape manifest, decoded once

`Config.shape` is read once, by the derived readers of `Certify.Statement.Shape` and its records,
when the config is read; the modes read typed fields, never a key of the JSON. These tests check
the typed fields of a config with every kind of record, the keys each object keeps for the exact
key-set checks (a key no record names among them), the round trip of the config the statement
part writes, and the refusals of values of the wrong type when the config is read: also in keys a
mode reads only through a fallback (an `export_ns` that is no string, or a `generic` that is no
object, which a lookup by key skipped, stating the statement under the default export or the
fixed caller) and in keys only the record repeats (`excluded`). -/

namespace Certify.Tests.Statement.ShapeDecode

open Lean Certify.Statement

def text : String := r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"certified","contract":"X.contract","fuel":"1","valid":"v","gas":"g","env":[],"spec_modules":["M"],"proof_module":"t.Shape","proof":"p","allowed_export":true,"spec_export":{"ctx":"c","step":"s"},"nonvacuous":"nv","statement":"expected","source_unit":"u","source_contract":"C","storage":"st","entries":[{"signature":"f()","fn":"f","sel":1,"arity":0}],"succeeds_witness":{"function":"f","sel":1,"arity":0,"args":[],"storage":[]},"generic":{"caller":"any","check_sym":"check_sym_stage0","check_value_sym":"checkValueSym_stage0","ctor":{"args":["A0"],"widths":[8],"branches":false}},"any_caller":{"module":"t.AnyCaller","proof":"q","gas":"h"},"parts":[{"function":"f","call":{"selector":1,"arity":1,"limit":["arg",0],"per_iteration_gas":3,"exit_gas":4,"M":null}}],"excluded":["x"],"spec":"why","extra":1}}"#

def decoded : Except String Config := Json.parse text >>= fromJson?
#guard decoded.toBool
def cfg : Config := decoded.toOption.getD default
def sh : Shape := cfg.shape.val

-- The typed fields of each record.
#guard sh.kind == some "certified" && sh.allowed_export == some true && sh.env == some #[]
#guard sh.spec_export.map (·.val) == some { ctx := some "c", step := some "s" }
#guard (sh.entries.getD #[]).map (fun e => (e.val.fn, e.val.sel, e.val.arity)) == #[(some "f", some 1, some 0)]
#guard sh.succeeds_witness.bind (·.val.«function») == some "f"
#guard ((sh.generic.bind (·.val.ctor)).bind (·.val.widths)) == some #[8]
#guard sh.generic.bind (·.val.caller) == some "any"
#guard sh.any_caller.bind (·.val.«module») == some "t.AnyCaller"
#guard ((sh.parts.getD #[]).map fun p => (p.val.call.map (·.val.limit), p.val.call.bind (·.val.M))) ==
  #[(some (some ("arg", 0)), none)]
#guard sh.excluded == some #["x"] && sh.spec == some "why"

-- Each object keeps its keys: the top level's, with the key no record names, and a nested one's
-- (a null value included).
#guard sortKeys cfg.shape.keys == sortKeys ["kind", "contract", "fuel", "valid", "gas", "env", "spec_modules",
  "proof_module", "proof", "allowed_export", "spec_export", "nonvacuous", "statement", "source_unit",
  "source_contract", "storage", "entries", "succeeds_witness", "generic", "any_caller", "parts", "excluded",
  "spec", "extra"]
#guard (sh.any_caller.map (sameKeys · ["module", "proof", "gas"])) == some true
#guard ((sh.parts.getD #[]).map fun p => (p.val.call.map (sameKeys · ["selector", "arity", "limit",
  "per_iteration_gas", "exit_gas", "M"])).getD false) == #[true]

-- The config the statement part writes (its probe, which the negative controls read back) reads
-- back to the same records.
#guard match (fromJson? (toJson cfg) : Except String Config) with
  | .ok c => toJson c == toJson cfg && c.shape.val.kind == some "certified"
  | .error _ => false

-- A value of the wrong type is refused when the config is read, before any mode runs.
/-- error: {"message":"the run's config does not read: Certify.Statement.Config.shape: Certify.Statement.Shape.export_ns: String expected","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"export_ns":5}}"#

/-- error: {"message":"the run's config does not read: Certify.Statement.Config.shape: Certify.Statement.Shape.generic: expected an object, not \"any\"","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"generic":"any"}}"#

/-- error: {"message":"the run's config does not read: Certify.Statement.Config.shape: Certify.Statement.Shape.excluded: expected JSON array, got '5'","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"excluded":5}}"#

/-- error: {"message":"the run's config does not read: Certify.Statement.Config.shape: Certify.Statement.Shape.parts: Certify.Statement.PartShape.call: Certify.Statement.CallShape.limit: expected pair, got '[\"arg\"]'","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"certified","spec_modules":[],"proof_module":"t.Shape","statement":"expected","parts":[{"function":"f","call":{"selector":1,"arity":1,"limit":["arg"],"per_iteration_gas":3,"exit_gas":4,"M":null}}]}}"#

end Certify.Tests.Statement.ShapeDecode
