import Certify.Loop.Resources

/-! The standalone `certify_loop_resources` states an `asm_cert` only for the stage and bytecode it
names, as the stage parts do: the certificate is bound (`AsmCertJ.toDocFor`) to the target of the
program it checks in its export (`(gen := G)`, `exportAsmTarget`: the row of `G.Manifest.stages`
whose definition is the program, and the export's bytecode). Controls, on the export `G` below
(final EVM IR `G.evm4`, empty, so a certificate that is accepted goes on to the block search, which
refuses with its own reason):

* the genuine certificate (for `Evm4.json`, its digest and the bytecode's) passes the binding;
* a certificate naming another stage, another stage digest or another bytecode digest is refused with
  the class `asm_target` and exactly the reasons `AsmCertJ.checkTarget` gives for that field;
* a certificate without `(gen := G)` is refused (nothing names the target it is for), as is a bytecode
  constant other than the export's `G.bytecode` (even with the same bytes) and a program the
  manifest does not list.

Each outcome is the refusal record the command throws, decoded (`Refusal`), and compared to the
expected record as a whole. -/

namespace Certify.Tests.Loop.ResourcesTarget

open Lean Elab Command Certify Certify.Schema Certify.Stages

def stageBytes : ByteArray := "{\"stage\": \"Evm4\"}\n".toUTF8
def codeBytes : ByteArray := ⟨#[0x5f, 0x5f, 0xfd]⟩

namespace G

def evm4 : SolarTV.EVM.Program.Program := { blocks := [] }

/-- A program the manifest does not list. -/
def other : SolarTV.EVM.Program.Program := { blocks := [] }

def bytecode : List Nat := [0x5f, 0x5f, 0xfd]

/-- The export's bytes under another constant. -/
def otherCode : List Nat := [0x5f, 0x5f, 0xfd]

namespace Manifest

def stages : List (String × String × String × String) :=
  [("Evm4", "evm4", "legalize-revert", Sha256.hexDigest stageBytes),
   ("Bytecode", "bytecode", "assemble", Sha256.hexDigest codeBytes)]

def bytecodeHex : String := "5f5ffd"

def bytecodeSha256 : String := Sha256.hexDigest codeBytes

end Manifest

end G

/-- What the certificate is for: `G.evm4`'s row and `G`'s bytecode. -/
def target : AsmTarget :=
  { stage := "Evm4.json", stageSha256 := Sha256.hexDigest stageBytes,
    bytecodeSha256 := Sha256.hexDigest codeBytes }

def cert0 : AsmCertCert :=
  { offsets := [0], needs := [0], top := "0", turned := [], costs := [3], types := [[]], rets := [],
    env := false, reads := false, calls := false, creates := false }

def genuine : AsmCertJ :=
  { stage := target.stage, stage_sha256 := target.stageSha256, bytecode_sha256 := target.bytecodeSha256,
    route := "loop", cert := cert0, maxs := [0], knowns := none, ctxs := none, frames := none,
    skipped := [], gas_bound := none, mem := none }

def otherStage : AsmCertJ := { genuine with stage := "Evm3.json" }
def otherStageSha : AsmCertJ := { genuine with stage_sha256 := String.ofList (List.replicate 64 'c') }
def otherCodeSha : AsmCertJ := { genuine with bytecode_sha256 := String.ofList (List.replicate 64 'd') }

/-- An `asm_cert` body as a document of version 2.6. -/
def text26 (d : AsmCertJ) : String :=
  "{\n  \"schema\": " ++ quoteJson schemaId ++ ",\n  \"version\": \"2.6\",\n  \"kind\": \"asm_cert\",\n  \"body\": " ++
    canonical (toJson d) 1 ++ "\n}\n"

def genuineDoc : String := text26 genuine
def otherStageDoc : String := text26 otherStage
def otherStageShaDoc : String := text26 otherStageSha
def otherCodeShaDoc : String := text26 otherCodeSha

/-- A refusal record the command throws: `{"ok": false, "kind", "message"}` (an `asm_target`
refusal) or `{"ok": false, "step", "reason"}` (a resources refusal). -/
structure Refusal where
  ok : Bool
  kind : Option String := none
  message : Option String := none
  step : Option String := none
  reason : Option String := none
  deriving FromJson, BEq, Repr

/-- The `asm_target` refusal of `d` for `target`, as `AsmCertJ.checkTarget` words it. -/
def targetRefusal (d : AsmCertJ) : Refusal :=
  match d.checkTarget target with
  | .error e => { ok := false, kind := some asmTargetKind, message := some e }
  | .ok () => { ok := true }

/-- What the command says of `stx`: `none` when it is accepted, else the refusal record it throws,
decoded. -/
def run (stx : Syntax) : CommandElabM (Option Refusal) := do
  try
    Certify.Loop.Resources.elabLoopResources stx
    return none
  catch e =>
    let t ← e.toMessageData.toString
    match (Json.parse t >>= fromJson? : Except String Refusal) with
    | .ok r => return some r
    | .error _ => return some { ok := false, message := some s!"not a refusal record: {t}" }

/-- Whether the outcome `got` is the refusal `want`, with its class. -/
def verdict (want : Refusal) (got : Option Refusal) : String :=
  match got with
  | none => "accepted"
  | some r =>
    let cls := r.kind.getD (r.step.getD "(no class)")
    s!"refused {cls}, the expected record: {r == want}"

/-- What the block search says of the empty `G.evm4`, which has no block. -/
def searchRefusal : Refusal :=
  { ok := false, step := some "resources", reason := some "internal: no block 0" }

/-- A certificate without `(gen := G)`: nothing names its target. -/
def noGen : Refusal :=
  { ok := false, step := some "resources",
    reason := some "input: (cert := ...) without (gen := ...): a certificate is bound to its export's Manifest and bytecode" }

def genN : Name := `Certify.Tests.Loop.ResourcesTarget.G

/-- A bytecode constant other than the export's. -/
def codeConst : Refusal :=
  { ok := false, kind := some asmTargetKind,
    message := some s!"{asmTargetKind}: the bytecode constant {genN ++ `otherCode} is not the export's {genN ++ `bytecode}, the bytes the certificate is bound to" }

/-- A program the manifest does not list. -/
def unlisted : Refusal :=
  { ok := false, kind := some asmTargetKind,
    message := some s!"{asmTargetKind}: {genN ++ `Manifest ++ `stages}: no row is the stage {genN ++ `other}" }

set_option hygiene false in
/-- info: genuine: refused resources, the expected record: true
another stage: refused asm_target, the expected record: true
another stage digest: refused asm_target, the expected record: true
another bytecode digest: refused asm_target, the expected record: true
no (gen := G): refused resources, the expected record: true
another bytecode constant: refused asm_target, the expected record: true
a program the manifest does not list: refused asm_target, the expected record: true -/
#guard_msgs in run_cmd do
  let a ← run (← `(command| certify_loop_resources N0 (gen := Certify.Tests.Loop.ResourcesTarget.G)
    (prog := G.evm4) (bytecode := G.bytecode) (fuel := "Certify/Tests/fixtures/loop_fuel.json") (sel := 1807200729) (nargs := 1)
    (cert := genuineDoc)))
  let b ← run (← `(command| certify_loop_resources N1 (gen := Certify.Tests.Loop.ResourcesTarget.G)
    (prog := G.evm4) (bytecode := G.bytecode) (fuel := "Certify/Tests/fixtures/loop_fuel.json") (sel := 1807200729) (nargs := 1)
    (cert := otherStageDoc)))
  let c ← run (← `(command| certify_loop_resources N2 (gen := Certify.Tests.Loop.ResourcesTarget.G)
    (prog := G.evm4) (bytecode := G.bytecode) (fuel := "Certify/Tests/fixtures/loop_fuel.json") (sel := 1807200729) (nargs := 1)
    (cert := otherStageShaDoc)))
  let d ← run (← `(command| certify_loop_resources N3 (gen := Certify.Tests.Loop.ResourcesTarget.G)
    (prog := G.evm4) (bytecode := G.bytecode) (fuel := "Certify/Tests/fixtures/loop_fuel.json") (sel := 1807200729) (nargs := 1)
    (cert := otherCodeShaDoc)))
  let e ← run (← `(command| certify_loop_resources N4
    (prog := G.evm4) (bytecode := G.bytecode) (fuel := "Certify/Tests/fixtures/loop_fuel.json") (sel := 1807200729) (nargs := 1)
    (cert := genuineDoc)))
  let f ← run (← `(command| certify_loop_resources N5 (gen := Certify.Tests.Loop.ResourcesTarget.G)
    (prog := G.evm4) (bytecode := G.otherCode) (fuel := "Certify/Tests/fixtures/loop_fuel.json") (sel := 1807200729) (nargs := 1)
    (cert := genuineDoc)))
  let g ← run (← `(command| certify_loop_resources N6 (gen := Certify.Tests.Loop.ResourcesTarget.G)
    (prog := G.other) (bytecode := G.bytecode) (fuel := "Certify/Tests/fixtures/loop_fuel.json") (sel := 1807200729) (nargs := 1)
    (cert := genuineDoc)))
  logInfo s!"genuine: {verdict searchRefusal a}
another stage: {verdict (targetRefusal otherStage) b}
another stage digest: {verdict (targetRefusal otherStageSha) c}
another bytecode digest: {verdict (targetRefusal otherCodeSha) d}
no (gen := G): {verdict noGen e}
another bytecode constant: {verdict codeConst f}
a program the manifest does not list: {verdict unlisted g}"

/-- info: each control's certificate differs from the genuine one in its own field alone: true -/
#guard_msgs in #eval
  IO.println s!"each control's certificate differs from the genuine one in its own field alone: {decide (
    (targetRefusal genuine).ok && (genuine.targetWhy target).isEmpty &&
    (otherStage.targetWhy target).length == 1 && (otherStageSha.targetWhy target).length == 1 &&
    (otherCodeSha.targetWhy target).length == 1)}"

end Certify.Tests.Loop.ResourcesTarget
