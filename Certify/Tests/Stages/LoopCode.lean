import Certify.Tests.Stages.Support
import counter.gen.Counter.Manifest
import counter.gen.Counter.Evm5
import counter.gen.Counter.Bytecode

/-! # The loop checker is stated over the bytes its certificate is bound to

`certify_loop_checker G p code c` states `check_ok` of the loop checker on the caller's constant `c`.
With a document, the certificate is bound to the export's bytecode (`exportAsmTargetCode`: the
bytes `G.Manifest.bytecodeHex` holds, whose digest the certificate names, start with `G.bytecode`);
`c` must be those bytes, else it is refused with the class `asm_target`, and the kernel checks that
it is (`code_bytes`). Controls, on Counter's committed export and the driver's certificate for its
final EVM IR `evm5`, written here as the driver writes one:

* the genuine code constant is accepted, with and without the document, and `check_ok` and
  `code_bytes` state it; so is `codeSplit`, the same bytes by another term, whose `code_bytes` the
  kernel checks by evaluation, not by unfolding to the same term;
* `codeLong`, the bytecode with one more byte (`codeLong_ne`), is refused with and without the
  document by the binding, with its `asm_target` reason, before any checker runs: a refusal by the
  checker's own `decide` (which also rejects it) does not count. -/

namespace Certify.Tests.Stages.LoopCode

open Lean Elab Command Certify.Stages SolarTV.Export.Counter

def dir : System.FilePath := ".lake/build/certify-tests/loop-code"

def code : ByteArray := ⟨(bytecode.map UInt8.ofNat).toArray⟩

/-- The export's bytecode by another term: its first 40 bytes, then the rest. -/
def codeSplit : ByteArray := ⟨((bytecode.take 40 ++ bytecode.drop 40).map UInt8.ofNat).toArray⟩

/-- Another code constant: the export's bytecode with a STOP after it. -/
def codeLong : ByteArray := ⟨((bytecode ++ [0]).map UInt8.ofNat).toArray⟩

/-- An `asm_cert` body as a document of version 2.6 (the version whose body has `mem`). -/
def text26 (body : Json) : String :=
  "{\n  \"schema\": " ++ Certify.Schema.quoteJson Certify.Schema.schemaId ++
    ",\n  \"version\": \"2.6\",\n  \"kind\": \"asm_cert\",\n  \"body\": " ++
    Certify.Schema.canonical body 1 ++ "\n}\n"

/-- The certificate `c` of the route `loop` as an `asm_cert` body for the target `t`, as the driver
writes one. -/
def certDoc (t : AsmTarget) (c : CertData) : AsmCertJ :=
  { stage := t.stage, stage_sha256 := t.stageSha256, bytecode_sha256 := t.bytecodeSha256, route := "loop",
    cert := { offsets := c.offsets, needs := c.needs, top := toString (c.top.getD dynTop), turned := c.turned,
              costs := c.costs, types := c.types, rets := c.rets, env := c.env, reads := c.reads,
              calls := false, creates := false },
    maxs := c.maxs, knowns := none, ctxs := none, frames := none, skipped := [], gas_bound := none, mem := none }

/-- info: the certificate of evm5: route L, for Evm5.json -/
#guard_msgs in run_cmd do
  let (t, bytes) ← exportAsmTargetCode `SolarTV.Export.Counter `SolarTV.Export.Counter.evm5
  let (route, c) ← loopCert `SolarTV.Export.Counter.evm5 bytes
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "counter_loop.json") (text26 (toJson (certDoc t c)))
  logInfo m!"the certificate of evm5: route {route}, for {t.stage}"

namespace Doc
certify_loop_checker SolarTV.Export.Counter evm5 code code from ".lake/build/certify-tests/loop-code/counter_loop.json"
end Doc

namespace NoDoc
certify_loop_checker SolarTV.Export.Counter evm5 code code
end NoDoc

example : SolidCore.Refinement.Solar.AssembleLoop.checkL evm5 code Doc.cert Doc.maxs = true := Doc.check_ok
example : code = ⟨(bytecode.map UInt8.ofNat).toArray⟩ := Doc.code_bytes
example : SolidCore.Refinement.Solar.AssembleLoop.checkL evm5 code NoDoc.cert NoDoc.maxs = true := NoDoc.check_ok
example : code = ⟨(bytecode.map UInt8.ofNat).toArray⟩ := NoDoc.code_bytes

namespace Split
certify_loop_checker SolarTV.Export.Counter evm5 code codeSplit from ".lake/build/certify-tests/loop-code/counter_loop.json"
end Split

example : SolidCore.Refinement.Solar.AssembleLoop.checkL evm5 codeSplit Split.cert Split.maxs = true := Split.check_ok
example : codeSplit = ⟨(bytecode.map UInt8.ofNat).toArray⟩ := Split.code_bytes

theorem codeLong_ne : codeLong ≠ code := by decide +kernel

namespace Long
certify_expect_failure "is not the export's bytecode" in
certify_loop_checker SolarTV.Export.Counter evm5 code codeLong from ".lake/build/certify-tests/loop-code/counter_loop.json"

certify_expect_failure "is not the export's bytecode" in
certify_loop_checker SolarTV.Export.Counter evm5 code codeLong
end Long

end Certify.Tests.Stages.LoopCode
