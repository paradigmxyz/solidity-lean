import Certify.Stages.ExecPart
import Certify.Tests.Stages.Support
import Certify.Tests.Stages.KnownMemSupport
import Verify.LoopSource.Equiv.Counter.gen.Counter.Manifest
import Verify.LoopSource.Equiv.Counter.Proofs.Stages
import Verify.LoopSource.Equiv.Counter.gen.Counter.Bytecode

/-! # The execution part reads its request once

`#certify execution` (`Certify.Stages.executionPart`) runs on the request `runPart` decoded: the
certificate and the companion's ABI calls come from one typed snapshot of that request
(`Certify.Stages.ExecInputs.ofRequest`), and the request file is not read again. Here the part, on
Counter's `runContexts` request, replaces its own request file after `runPart` decoded it with a valid
request naming another certificate, one whose contexts `checkX` refutes
(`counter_request_run_contexts_low.json`). The part still proves the first request's run: `check_ok`,
the composed run and their companions, each checked; the report names the bytes of the first request,
and the file holds the replacement. A part that read the request again would read the replacement
and be refused at `checkX`. -/

open Lean Elab Command Certify Certify.Schema

namespace Certify.Tests.Stages.ExecOnce

def edir : System.FilePath := ".lake/build/certify-tests/exec-once"

def fixtures : System.FilePath := "Certify/Tests/Stages/fixtures"

#eval show IO Unit from do
  IO.FS.createDirAll edir
  for f in ["counter_request_run_contexts.json", "counter_asm_cert_run_contexts.json",
      "counter_interface.json", "counter_request_run_contexts_low.json",
      "counter_asm_cert_run_contexts_low.json"] do
    IO.FS.writeBinFile (edir / f) (← IO.FS.readBinFile (fixtures / f))
  IO.FS.writeFile (edir / "before.sha256")
    (Sha256.hexDigest (← IO.FS.readBinFile (edir / "counter_request_run_contexts.json")))

end Certify.Tests.Stages.ExecOnce

set_option certify.reportDir ".lake/build/certify-tests/exec-once"

-- The part replaces its own request, then runs the routes on what runPart decoded.
run_cmd runPart "execution" ".lake/build/certify-tests/exec-once/counter_request_run_contexts.json" do
  let d := Certify.Tests.Stages.ExecOnce.edir
  IO.FS.writeBinFile (d / "counter_request_run_contexts.json")
    (← IO.FS.readBinFile (d / "counter_request_run_contexts_low.json"))
  Certify.Stages.executionPart `SolarTV.Export.Counter `counterLoop `EO.SolarTV.Milestone.X
    `SolarTV.Milestone.X `EO.noPremise

certify_axioms EO.SolarTV.Milestone.X.check_ok

certify_axioms EO.SolarTV.Milestone.X.counterLoop_bytecode_run

certify_axioms EO.SolarTV.Milestone.X.counterLoop_bytecode_run_nonvacuous

-- The certificate is the first request's (its contexts accepted by checkX), and the companion's call
-- comes from that request's ABI: `count()` (selector 0x06661abd).
#guard EO.SolarTV.Milestone.X.nv_call.calldata.data.toList.map (·.toNat) == [0x06, 0x66, 0x1a, 0xbd]

namespace Certify.Tests.Stages.ExecOnce

/-- A document the report says the part read, with its digest. -/
structure ReadDoc where
  kind : String
  sha256 : String
  deriving FromJson

/-- A theorem of the report, as the test reads it. -/
structure Row where
  name : String
  status : String
  deriving FromJson

structure Probes where
  documents : Array ReadDoc
  deriving FromJson

structure Report where
  theorems : Array Row
  probes : Probes
  deriving FromJson

/-- info: 5 theorems checked; report names the first request's bytes: true; the file holds the replacement: true -/
#guard_msgs in #eval show IO Unit from do
  let p := edir / "Certify.Tests.Stages.ExecOnce.report.json"
  let s ← IO.FS.readFile p
  IO.FS.removeFile p
  let r : Report ← IO.ofExcept (Json.parse s >>= openEnvelope "lean_report" >>= fromJson?)
  let before ← IO.FS.readFile (edir / "before.sha256")
  let now := Sha256.hexDigest (← IO.FS.readBinFile (edir / "counter_request_run_contexts.json"))
  let low := Sha256.hexDigest (← IO.FS.readBinFile (edir / "counter_request_run_contexts_low.json"))
  let some d := r.probes.documents.find? (·.kind == "certify_request")
    | throw <| IO.userError "the report names no certify_request"
  unless r.theorems.all (·.status == "checked") do throw <| IO.userError "a theorem is not checked"
  IO.println s!"{r.theorems.size} theorems checked; report names the first request's bytes: {d.sha256 == before}; the file holds the replacement: {now == low && now != before}"

end Certify.Tests.Stages.ExecOnce
