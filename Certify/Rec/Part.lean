import Certify.Command
import Certify.Loop.Part.Common
import Certify.Rec.Cuts.Emit
import Certify.Rec.FinalCheck
import Certify.Audit.NonVacuity
import Certify.Rec.Source

/-!
# The recursion parts of `#certify`

* `#certify rec_cuts "<request>"`, in the module `<name>.Proofs.Runs.<Stage>` of a run with one
  self-recursive function: the cut-point proof of the stage from the one before it (the
  `stage_manifest`'s `previous`) to `<Stage>`, as `certify_rec_cuts` states it. The exporter's
  input is read from the documents, not a side file: the passes (each stage's `pass`), the MIR
  function names (the first stage document's `program.mir.functions[].name`), each EVM IR stage's
  block numbers (its document's `blocks[].label`) and the `schedule` document (each slot `ret`,
  `junk` or `{"value": n}` as the symbol `ret`, `junk`, `v<n>`). Every stage document is read
  after the manifest's SHA-256 of it checks. The segment proofs' heartbeats are the part's budget (`partBudget`).
  Imports: this module, the stage modules of both sides and `stage0`.
* `#certify rec_final "<request>"`: the request's `source_facts` document decides the route and
  its program (`Certify.Rec.Final.plan`: refusals at `recursion` or `program`), and
  `rec_final_check` checks the program's table against the environment. The theorem is recorded
  only for the request it is about: the facts and the program are the request's contract's, the
  request's source digest is the program's source and the request's source file (relative to the
  request) holds bytes with that digest, and its `stage_manifest`'s bytecode digest is that of the
  program's pinned bytes and the bytecode it supplies (its `hex`) has that digest and is those
  bytes, the program's AST module is the front end's AST of the request's source, generated from
  the request's own `solc_ast` document (`Certify.Rec.Source.bind`: read through the request, by
  the SHA-256 it names, so the AST comes from the driver's record of its solc run, never from a
  path the request does not name; the `rec_source` probe records the binding), and only once
  the run's headline has its non-vacuity companion (`Certify.Audit.NonVacuity.holds` on `<module>.Final`): check-final enforces it for
  every headline, so the recursion route records nothing for a headline whose hypotheses are not
  shown satisfiable together (the classes `nonvacuity_missing` and `nonvacuity_failed`). The
  report's `nonvacuity` probe names the companion and its axioms. Imports: this module, the
  program's modules and the run's `Companion`.

Refusals are recorded with class `generator_refused`, except the companion's, with its own
class.
-/

namespace Certify.Rec.Part

open Lean Elab Command Certify Schema Certify.Loop.Part

/-! ### The `schedule` document, as the schema writes it

The fields the inference reads, by derived decoders (the request's reader checked the whole body
against `Schema.Form.schedule` first). -/

/-- `manifest::Slot`: a stack slot of a block's entry layout or below a call's arguments. -/
inductive SlotJ where
  | ret
  | junk
  | value : Nat → SlotJ
  deriving FromJson

/-- The slot as the symbol the inference reads: `ret`, `junk` or `v<n>`. -/
def SlotJ.sym : SlotJ → String
  | .ret => "ret"
  | .junk => "junk"
  | .value n => s!"v{n}"

/-- A scheduled block. -/
structure SchedBlockJ where
  block : Nat
  start : Option (Nat × Nat)
  layout : Array SlotJ
  deriving FromJson

/-- An internal call of a scheduled function. -/
structure SchedCallJ where
  block : Nat
  «return» : Option Nat
  below : Array SlotJ
  deriving FromJson

/-- A scheduled function. -/
structure SchedFnJ where
  «function» : Nat
  rebuilt : Bool
  unsupported : Option String
  blocks : Array SchedBlockJ
  calls : Array SchedCallJ
  deriving FromJson

/-- The schedule map. -/
structure ScheduleJ where
  contract : String
  functions : Array SchedFnJ
  deriving FromJson

instance : Certify.Schema.AboutContract ScheduleJ := ⟨(.contract ·.contract)⟩

/-- The schedule map as the inference reads it: each slot as its symbol. -/
def ScheduleJ.toSchedule (s : ScheduleJ) : PartM Certify.Rec.Cuts.Schedule := do
  let fns ← s.functions.toList.mapM fun f => do
    let calls ← f.calls.toList.mapM fun c => do
      let some r := c.return
        | refusePart "input" s!"schedule: function {f.function}'s call in bb{c.block} has no return block"
      return ({ block := some c.block, «return» := r, below := c.below.toList.map (·.sym) } :
        Certify.Rec.Cuts.SchedCall)
    return ({ «function» := f.function, rebuilt := f.rebuilt, unsupported := f.unsupported,
              blocks := f.blocks.toList.map fun b =>
                { block := b.block, start := b.start.map fun (x, y) => [x, y],
                  layout := b.layout.toList.map (·.sym) },
              calls } : Certify.Rec.Cuts.SchedFn)
  return { functions := fns }

/-- The exporter's input of the recursion's cut proofs, from the documents: the passes (each
stage's `pass`), the MIR function names, each EVM IR stage's block numbers and the schedule. -/
def recInput : PartM Certify.Rec.Cuts.Input := do
  let ss ← stageRefs
  let some s0 := ss[0]? | refusePart "input" "stage_manifest: no stages"
  let some m := (← stageNames s0).program.mir | refusePart "input" "stage0: not a lowered MIR program"
  let mut ids : Array (String × List Nat) := #[]
  for s in ss do
    if s.kind == "evm" || s.kind == "sched" then
      let p := (← stageNames s).program
      let some bs := p.evm <|> p.sched | refusePart "input" s!"{s.defn}: no blocks"
      ids := ids.push (s.defn, bs.blocks.toList.map (·.label))
  let schedule ← match ← documents ScheduleJ "schedule" with
    | #[] => pure none
    | #[d] => some <$> d.toSchedule
    | _ => refusePart "input" "the request names several schedule documents"
  return { names := m.functions.toList.map (·.name), passes := ss.toList.map fun s => (s.defn, s.pass),
           ids := ids.toList, schedule }

syntax (name := certifyRecCutsPart) "certify_rec_cuts_part " str : command
elab_rules : command
  | `(certify_rec_cuts_part $r) => loopPart "rec_cuts" r.getString do
    let gen ← exportNs
    let ss ← stageRefs
    let some stage := (← getEnv).mainModule.components.getLast?.map (·.toString)
      | refusePart "input" "no module name"
    let some b := ss.find? (fun s => s.defn.capitalize == stage || s.defn == stage)
      | refusePart "input" s!"{stage} is not a stage of the stage_manifest"
    let some prev := b.previous | refusePart "input" s!"{b.defn} has no stage before it"
    let some a := ss.find? (·.file == prev) | refusePart "input" s!"{prev} is not a stage of the stage_manifest"
    let some s0 := ss[0]? | refusePart "input" "stage_manifest: no stages"
    let input ← recInput
    let c (d : String) : Ident := mkIdent (gen ++ Name.mkSimple d)
    let before := (← getEnv).constants.map₂.toList.map (·.1)
    let hb := (← read).budget.heartbeats
    -- The proofs' namespace and scope of the run's stage modules (`SolarTV.Milestone.<Name>`).
    let name := (← read).req.name
    let ns := Name.str `SolarTV.Milestone (String.join ((name.splitOn "_").map fun s => s.capitalize))
    elabCommand (← `(command| namespace $(mkIdent ns)))
    elabCommand (← `(command| open $(mkIdent `Machine) $(mkIdent gen) $(mkIdent `SolarTV.Milestone.W1)))
    elabCommand (← `(command| open $(mkIdent `SolarTV.CutPoint) ($(mkIdent `seg) $(mkIdent `SegRel))))
    Certify.Rec.Cuts.stageCmdOf (c a.defn) (c b.defn) (c s0.defn) input (if hb == 0 then 2000000 else hb)
    elabCommand (← `(command| end $(mkIdent ns)))
    for (n, ci) in (← getEnv).constants.map₂.toList do
      if ci.isThm && !before.contains n && !n.isInternal then recordDecl n
    PartM.probe "rec_cuts" (Json.mkObj [("from", a.defn), ("to", b.defn)])
macro_rules | `(#certify rec_cuts $r) => `(certify_rec_cuts_part $r)

syntax (name := certifyRecFinalPart) "certify_rec_final_part " str : command
elab_rules : command
  | `(certify_rec_final_part $r) => loopPart "rec_final" r.getString do
    let req := (← read).req
    let facts ← document Certify.Rec.Final.SourceFacts "source_facts"
    -- The facts, and so the program they pick, are about the request's contract.
    unless facts.contract == req.contract do
      refusePart "input" s!"source_facts is about {facts.contract}, not the request's contract {req.contract}"
    match Certify.Rec.Final.plan facts with
    | .error r => refusePart r.step r.reason
    | .ok (rt, p) =>
      unless p.contract == req.contract do
        refusePart "program" s!"the program is {p.contract}'s, not the request's contract {req.contract}"
      -- The request's source is the one the program's AST is the front end's AST of.
      unless req.source.sha256 == p.sourceSha256 do
        refusePart "source" s!"the request's source {req.source.path} has SHA-256 {req.source.sha256}, not {p.sourceSha256}, the source of {p.contract}'s proofs"
      -- The request's source file (relative to the request) holds exactly the bytes of that digest.
      let srcBytes ← match ← ((IO.FS.readBinFile ((← read).dir / req.source.path)).toBaseIO : IO _) with
        | .ok b => pure b
        | .error e => refusePart "source" s!"the request's source {req.source.path} cannot be read: {e}"
      let srcSha := Certify.Sha256.hexDigest srcBytes
      unless srcSha == req.source.sha256 do
        refusePart "source" s!"the request's source {req.source.path} holds bytes with SHA-256 {srcSha}, not the {req.source.sha256} the request names"
      Certify.Rec.Final.checkProgram p
      -- The request's bytecode is the one the program's theorem is about.
      let m ← manifest
      unless m.contract == req.contract do
        refusePart "input" s!"the stage_manifest is {m.contract}'s, not the request's contract {req.contract}"
      let pinned ← Certify.Rec.Final.pinnedSha256 p
      unless m.bytecode.sha256 == pinned do
        refusePart "bytes" s!"the stage_manifest's bytecode has SHA-256 {m.bytecode.sha256}, not {pinned}, the bytes of {p.pinnedBytes}"
      -- The bytes the stage_manifest supplies are the ones its digest names, and the pinned bytes.
      let code ← match Certify.Data.bytesOfHex m.bytecode.hex with
        | .ok b => pure b
        | .error e => refusePart "bytes" s!"the stage_manifest's bytecode hex: {e}"
      let codeSha := Certify.Sha256.hexDigest code
      unless codeSha == m.bytecode.sha256 do
        refusePart "bytes" s!"the stage_manifest's bytecode hex has SHA-256 {codeSha}, not the {m.bytecode.sha256} it names"
      unless code.toList.map (·.toNat) == (← Certify.Rec.Final.pinnedBytesOf p) do
        refusePart "bytes" s!"the stage_manifest's bytecode is not the bytes of {p.pinnedBytes}"
      -- The program's AST is the front end's AST of the request's source, generated from the
      -- solc_ast document the request names (read through it, by its SHA-256).
      let ref ← match Certify.Rec.Source.solcAstRef req with
        | .ok r => pure r
        | .error e => refusePart "source" e
      let doc ← document Certify.Frontend.Closure.SolcAstDoc "solc_ast"
      let bound ← match Certify.Rec.Source.bind (← getEnv) p.astModule req ref doc (.ok srcBytes) with
        | .ok j => pure j
        | .error r => refusePart r.step r.reason
      -- The headline's companion (Certify/Audit/NonVacuity.lean), as certify_final and the
      -- backend's parts require it: check-final enforces it for every headline.
      let ns := req.module.toName ++ `Final
      let axs ← match ← (liftTermElabM (Certify.Audit.NonVacuity.holds ns) : CommandElabM _) with
        | .ok axs => pure axs
        | .error (cls, why) => refusePart cls s!"rec_final: {why}"
      recordDecl p.shape.proof
      PartM.probe "rec_final" (toJson rt)
      PartM.probe "rec_source" bound
      PartM.probe "nonvacuity" (Json.mkObj [("enforced", true),
        ("companion", s!"{ns ++ `satisfiable}"), ("axioms", toJson (axs.map (s!"{·}")))])
macro_rules | `(#certify rec_final $r) => `(certify_rec_final_part $r)

end Certify.Rec.Part
