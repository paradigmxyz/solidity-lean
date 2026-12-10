import Certify.Command
import Certify.Stages.Run
import Certify.Stages.Assembly
import Certify.Stages.Ends
import Certify.Stages.Cut.Emit

/-! # The stage parts of §#certify§

§#certify runs "<request>"§, §#certify run_<stage> "<request>"§, §#certify stages "<request>"§
and §#certify assembly "<request>"§: the stage commands driven by a §certify_request§. The
export's namespace and stages come from the request's §stage_manifest§ document (read after its
SHA-256 checks); the proofs' namespace is §SolarTV.Milestone.<Name>§ and their label the request's
name, as the driver named them. Each part records every theorem it adds in its report, with its
statement and axioms.

A contract whose programs loop (a stage's program has a cycle: a MIR loop header or an EVM IR
cycle, certify.py's `loops_somewhere`) is on the cut-point route: §run_<stage>§ proves its stage
from the one before it through cut points (`Certify.Stages.Cut`, the stage documents' block labels
and the request's `schedule` document), never by a run equation at a fixed fuel, which programs that
differ past the fuel satisfy; the first lowered MIR has no run proof there (§run_stage0§ is refused
with class `stage_check`), §ends§ proves the final EVM IR's fixed fuel (`certify_stage_ends`) and
§stages§ composes the cut-point certificates (`certify_stages_cut`). Module plan (§lake exe certify modules§): §Runs/<Stage>§ holds
§#certify run_<stage>§ and imports this module, §<gen>.Manifest§ and the stage modules;
§Stages§ holds §#certify stages§ and imports every §Runs/<Stage>§; §Assembly§ holds
§#certify assembly§ and imports the final EVM IR, the bytecode and the manifest. -/

namespace Certify.Stages

open Lean Elab Command Schema

/-- The proofs' namespace for a run's name: §SolarTV.Milestone§ and the name in camel case. -/
def proofNamespace (name : String) : Name :=
  let camel := String.join ((name.splitOn "_").map fun s => s.capitalize)
  .str `SolarTV.Milestone camel

/-- The field of a §stage_manifest§ body this part reads (the body's whole shape is checked against
its form when it is read). -/
structure ManifestNamespace where
  contract : String
  «namespace» : String
  deriving FromJson

instance : Certify.Schema.AboutContract ManifestNamespace := ⟨(.contract ·.contract)⟩

/-- The export's namespace, from the request's §stage_manifest§. -/
def manifestNamespace : PartM Name := do
  let some m ← PartM.document? ManifestNamespace "stage_manifest"
    | throwError "{(Failure.json { kind := "input", message := "the request names no stage_manifest" }).compress}"
  return m.«namespace».toName

/-- Records a theorem the part added, with its statement and axioms. -/
def recordTheorem (n : Name) : PartM Unit := do
  let some ci := (← getEnv).find? n
    | PartM.record { name := toString n, status := .failed, why := some "not declared" }
  let axs ← liftCoreM <| collectAxioms n
  let stmt ← liftTermElabM <| return toString (← Meta.ppExpr ci.type)
  PartM.record { name := toString n, status := .checked, axioms := axs.map toString, statement := some stmt }

def runIdent (s : String) : Ident := mkIdent s.toName

/-- What the cut-point proofs read beside the stage values, from the request's documents (each noted
in the report). -/
def cutInputs : PartM Cut.Inputs := do
  let c ← read
  let inp ← (Cut.readInputsOf c.req c.dir : IO Cut.Inputs)
  for d in inp.docs do PartM.noteDocument d
  return inp

/-- One stage's proof on the cut-point route: through cut points from the stage before it. -/
def cutRun (gen ns : Name) (stage : String) : PartM Unit := do
  let ps ← programStages gen
  if (ps[0]?.bind id).any (·.short == stage.toName) then
    throwError "{(Failure.json { kind := "stage_check", message := s!"{stage}: on the cut-point route (a stage's program loops) the first lowered MIR has no run proof: a run equation at a fixed fuel holds of programs that differ past it; each later stage is proved from it through cut points (#certify run_<stage>) and the final EVM IR's fuel by #certify ends" }).compress}"
  let inp ← cutInputs
  let hb ← budgetUnder (← read).budget.heartbeats
  let names ← Cut.cutStage gen stage.toName ns inp hb
  if names.isEmpty then
    PartM.record { name := toString (ns ++ Name.mkSimple (stage ++ "_certified")), status := .failed, why := some "not declared" }
  for n in names do recordTheorem n

/-- The theorem a stage's run proof adds on the straight-line route: the first lowered MIR's fixed
fuel (`_ends`), every later stage's run equation with the one before it (`_run`). -/
def runSuffix (first : Bool) : String := if first then "_ends" else "_run"

/-- Refuses a stage part with nothing to prove: an export without the program stages it proves. -/
def noStages (what : String) : PartM Unit :=
  throwError "{(Failure.json { kind := "input", message := s!"the stage manifest lists no {what}: there is nothing to prove" }).compress}"

/-- §run_<stage>§: the proof of one stage: a run equation at fixed fuel on the straight-line route,
the cut-point simulation on the cut-point route. -/
def partRun (stage : String) (r : String) : CommandElabM Unit :=
  runPart "stages" r do
    let gen ← manifestNamespace
    let ns := proofNamespace (← read).req.name
    if ← Cut.cutRoute gen then
      cutRun gen ns stage
      return
    elabCommand (← `(command| certify_stage_run $(mkIdent gen) $(mkIdent stage.toName) in $(mkIdent ns)))
    let first := ((← programStages gen)[0]?.bind id).any (·.short == stage.toName)
    recordTheorem (ns ++ Name.mkSimple (stage ++ runSuffix first))

@[command_elab Certify.certifyCmd] def elabRunPart : CommandElab := fun stx => do
  let part := stx[1].getId.toString
  unless part.startsWith "run_" do throwUnsupportedSyntax
  partRun (part.drop 4).toString stx[2].isStrLit?.get!

/-- §runs§: every run proof, in one module. -/
syntax "certify_runs " str : command
elab_rules : command
  | `(certify_runs $r) => runPart "stages" r.getString do
    let gen ← manifestNamespace
    let ns := proofNamespace (← read).req.name
    let ps ← programStages gen
    -- Every stage of the export has its proof: an export without stages proves nothing.
    if ← Cut.cutRoute gen then
      let later := ps.toList.drop 1
      if later.isEmpty then noStages "stage after the first lowered MIR"
      for s in later do
        let some s := s | throwError "import every stage of the export"
        cutRun gen ns s.short.toString
      return
    if ps.isEmpty then noStages "program stage"
    for h : k in [0:ps.size] do
      let some s := ps[k] | throwError "import every stage of the export"
      elabCommand (← `(command| certify_stage_run $(mkIdent gen) $(mkIdent s.short) in $(mkIdent ns)))
      recordTheorem (ns ++ s.short.appendAfter (runSuffix (k == 0)))
macro_rules | `(#certify runs $r) => `(certify_runs $r)

/-- §stages§: the stages and their composition. -/
syntax "certify_stages_part " str : command
elab_rules : command
  | `(certify_stages_part $r) => runPart "stages" r.getString do
    let gen ← manifestNamespace
    let req := (← read).req
    let ns := proofNamespace req.name
    if ← Cut.cutRoute gen then
      elabCommand (← `(command| certify_stages_cut $(mkIdent gen) as $(mkIdent req.name.toName) in $(mkIdent ns)))
      for sfx in ["_mir_to_evmir", "_certified", "_certified_back"] do
        recordTheorem (ns ++ Name.mkSimple (req.name ++ sfx))
      if let some (some last) := (← programStages gen).back? then
        let n := ns ++ last.short.appendAfter "_ends_within"
        if (← getEnv).contains n then recordTheorem n
      return
    elabCommand (← `(command| certify_stages $(mkIdent gen) as $(mkIdent req.name.toName) in $(mkIdent ns)))
    for s in ← programStages gen do
      if let some s := s then
        let n := ns ++ Name.mkSimple ("stage_" ++ s.short.toString)
        if (← getEnv).contains n then recordTheorem n
    recordTheorem (ns ++ Name.mkSimple (req.name ++ "_mir_to_evmir"))
macro_rules | `(#certify stages $r) => `(certify_stages_part $r)

/-- §ends§: the final EVM IR's fixed fuel on the cut-point route (`certify_stage_ends`). -/
syntax "certify_ends_part " str : command
elab_rules : command
  | `(certify_ends_part $r) => runPart "stages" r.getString do
    let gen ← manifestNamespace
    let ns := proofNamespace (← read).req.name
    let some last := (← programStages gen).back? | noStages "final EVM IR"
    let some last := last | throwError "import every stage of the export"
    elabCommand (← `(command| certify_stage_ends $(mkIdent gen) in $(mkIdent ns)))
    recordTheorem (ns ++ last.short.appendAfter "_ends")
macro_rules | `(#certify ends $r) => `(certify_ends_part $r)

/-- §assembly§: the final EVM IR against the bytecode. -/
syntax "certify_assembly_part " str : command
elab_rules : command
  | `(certify_assembly_part $r) => runPart "assembly" r.getString do
    let gen ← manifestNamespace
    let ns := proofNamespace (← read).req.name
    elabCommand (← `(command| certify_assembly $(mkIdent gen) in $(mkIdent ns)))
    for n in [`walk_eq, `decodes] do recordTheorem (ns ++ n)
macro_rules | `(#certify assembly $r) => `(certify_assembly_part $r)

end Certify.Stages
