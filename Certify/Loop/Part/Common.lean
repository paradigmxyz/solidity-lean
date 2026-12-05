import Certify.Command
import Certify.Loop.ResourcesCore
import Certify.Data.Stage
import Certify.Loop.LoopFuel
import Certify.Loop.InferJson

/-!
# The loop parts of `#certify`: what they share

Every loop part (`#certify loop_<part> "<request>"`, Certify/Loop/Part/*.lean) reads the
`certify_request` and its documents, works out the loop function its module is for, calls the
loop command with the values the documents give (or that Lean computes from the run's constants),
and writes the module's `lean_report`.

* **The function** comes from the module's name, as the module plan lays the loop route out:
  `<name>.Loops.<fn>.<Part>` and `<name>.Loop.<fn>.<Part>` are `fn`'s; a module of the
  one-function forms (`<name>.LoopValid`, `<name>.LoopResources`, `<name>.LoopJoin`, ...) is the
  request's only loop function's. Its route and selector are the request's `routes` entry for
  `<Contract>.<fn>`.
* **The documents**: the request's `stage_manifest` (the export's namespace), `interface` (the
  function's argument words), `loop_heads`, and per loop function one `loop_fuel` and one
  `loop_candidate`, each matched by its `function`. Every document is read after its SHA-256
  checks.
* **Refusals**: a command's refusal is an error whose message is the record
  `{"ok":false,"step":S,"reason":R}`; the part records it as a theorem `refused` with the reason
  and the failure class of its step (`failureClass`), then the module fails as before.
-/

namespace Certify.Loop.Part

open Lean Elab Command Certify Schema

/-- The failure class of a loop refusal at `step`, in the classes the negative controls name:
a generator that refuses its input (`generator_refused`), a resource bound the kernel does not
accept or that is not below `2 ^ 64` (`gas_bound`), a loop sequent or source fact that does not
check (`source_stage_check`), the published join (`statement_check`), and a headline without its
non-vacuity companion (`nonvacuity_missing`, `nonvacuity_failed`: the step is the class). -/
def classOf (step : String) : String :=
  if step == "nonvacuity_missing" || step == "nonvacuity_failed" then step
  else if step == "resource" || step == "resources" || step == "loops" || step == "check_ok" ||
      step.startsWith "b" && (step.drop 1).toString.any Char.isDigit then "gas_bound"
  else if step == "join" || step == "parts" then "statement_check"
  else if step == "valid" || step == "sequents" then "source_stage_check"
  else "generator_refused"

/-- The step and reason of a refusal record, if the message is one. -/
def refusalOf? (msg : String) : Option (String × String) :=
  (Certify.Loop.StepRefusal.parse? msg).map fun r => (r.step, r.reason)

/-- Refuses at `step` (a refusal record, as the loop commands throw). -/
def refusePart {α} (step reason : String) : PartM α := Certify.Loop.refuseRecord step reason

/-- The failure class of a declaration of the part `tool` that does not check (an error the
commands log rather than throw): a loop sequent or source fact (`source_stage_check`), the
published join (`statement_check`), a resource fact (`gas_bound`), else `generator_refused`. -/
def toolClass (tool : String) : String :=
  if tool == "loop_obligations" then "source_stage_check"
  else if tool == "loop_join" || tool == "loop_parts" then "statement_check"
  else if tool == "loop_resources" || tool == "loop_fuel" then "gas_bound"
  else "generator_refused"

/-- Runs a loop part: `runPart`, and a refusal of the commands it runs recorded with its class;
an error the commands log (a declaration that does not check) is recorded as a failed theorem with
the part's class, and fails the part. -/
def loopPart (tool : String) (r : String) (k : PartM Unit) : CommandElabM Unit :=
  runPart tool r do
    let n := (← get).messages.toList.length
    try k
    catch e =>
      let msg ← e.toMessageData.toString
      if let some (step, reason) := refusalOf? msg then
        PartM.record { name := s!"{(← getEnv).mainModule}", status := .refused, why := some reason,
                       failureClass := some (classOf step) }
      throw e
    let errs ← Certify.Loop.errorsSince n
    if let some e := errs.head? then
      PartM.record { name := s!"{(← getEnv).mainModule}", status := .failed,
                     why := some ((e.splitOn "\n").headD e), failureClass := some (toolClass tool) }
      throwError "{tool}: {errs.length} declarations do not check (see the report)"

/-- Every document of kind `kind` the request names, read after its digest checks and decoded once
into `α`; one that does not decode is refused at `input`. -/
def documents (α : Type) [FromJson α] [AboutContract α] (kind : String) : PartM (Array α) := do
  try PartM.documents α kind
  catch e => refusePart "input" (← e.toMessageData.toString)

/-- The one document of kind `kind`, which the part needs, decoded once into `α`. -/
def document (α : Type) [FromJson α] [AboutContract α] (kind : String) : PartM α := do
  let some d ← (try PartM.document? α kind catch e => refusePart "input" (← e.toMessageData.toString))
    | refusePart "input" s!"the request names no {kind} document"
  return d

/-- The function's `loop_fuel` document (`Contract.f`): the one whose `function` is `fn`. -/
def fuelFor (fn : String) : PartM Certify.Loop.LoopFuel := do
  match (← documents Certify.Loop.LoopFuel "loop_fuel").filter (·.function == fn) with
  | #[d] => return d
  | #[] => refusePart "input" s!"the request names no loop_fuel document for {fn}"
  | _ => refusePart "input" s!"the request names several loop_fuel documents for {fn}"

/-- The `loop_candidate` document about the loop `loop` of the function `fn` (`Contract.f`): the
one whose `function` is `fn` and whose `loop` (its index in the contract's `source_facts.loops`)
is `loop`, as the document states it, never inferred. -/
def candidateFor (fn : String) (loop : Nat) : PartM Certify.Loop.InferJson.LoopCandidate := do
  match (← documents Certify.Loop.InferJson.LoopCandidate "loop_candidate").filter
      (fun d => d.function == fn && d.loop == loop) with
  | #[d] => return d
  | #[] => refusePart "input" s!"the request names no loop_candidate document for loop {loop} of {fn}"
  | _ => refusePart "input" s!"the request names several loop_candidate documents for loop {loop} of {fn}"

/-- The loop function a module is for. -/
structure LoopFn where
  /-- The function's name in the contract (`f`). -/
  fn : String
  /-- `Contract.f`. -/
  qualified : String
  selector : Nat
  route : Route
  /-- The function's module directory: `<name>.Loops.f` / `<name>.Loop.f`, or `none` in the
  one-function forms. -/
  dir : Option String

/-- The loop a loop route (erasure or while) is about: its index in the contract's
`source_facts.loops`. -/
def _root_.Certify.Schema.Route.loop? : Route → Option Nat
  | .loopErasure l | .while l => some l
  | _ => none

/-- Whether a route is a loop route (erasure or while). -/
def _root_.Certify.Schema.Route.isLoop : Route → Bool
  | .loopErasure _ | .while _ => true
  | _ => false

/-- The request's loop functions, in its order. -/
def loopRoutes : PartM (Array FunctionRoute) := do
  return (← read).req.routes.filter (·.route.isLoop)

/-- The loop function of the module being elaborated (see the module documentation). -/
def loopFn : PartM LoopFn := do
  let req := (← read).req
  let comps := (← getEnv).mainModule.components.map (·.toString)
  let pick (f : String) (dir : Option String) : PartM LoopFn := do
    let q := s!"{req.contract}.{f}"
    match (← loopRoutes).find? (·.function == q) with
    | some r => return { fn := f, qualified := q, selector := r.selector, route := r.route, dir }
    | none => refusePart "input" s!"the request routes no loop function {q}"
  match comps.reverse with
  | _ :: f :: d :: _ =>
    if d == "Loops" || d == "Loop" then pick f (some d) else oneFn
  | _ => oneFn
where
  oneFn : PartM LoopFn := do
    let req := (← read).req
    match ← loopRoutes with
    | #[r] =>
      let f := (r.function.splitOn ".").getLastD r.function
      return { fn := f, qualified := r.function, selector := r.selector, route := r.route, dir := none }
    | rs => refusePart "input" s!"the module is for one loop function, and the request routes {rs.size}"

/-- The run's namespace (`Certified.<name>`, the request's `module`). -/
def runNs : PartM Name := return (← read).req.module.toName

/-- The request's `stage_manifest`. -/
def manifest : PartM Certify.Data.StageManifest := document Certify.Data.StageManifest "stage_manifest"

/-- The export's namespace, from the request's `stage_manifest`. -/
def exportNs : PartM Name := return (← manifest).ns.toName

/-! ### The `interface` document, as the loop parts read it

The fields of the body the parts read, by derived decoders (the request's reader checked the whole
body against `Schema.Form.interface` first). -/

/-- `interface::WordType`: the ABI word of a parameter. -/
inductive WordTypeJ where
  | bool
  | uint (bits : Nat)
  | int (bits : Nat)
  | enum (count : Nat)
  | fixedBytes (bytes : Nat)
  deriving FromJson

/-- `interface::Param`: its ABI words, when it has a fixed number of them. -/
structure ParamJ where
  words : Option (Array WordTypeJ)
  deriving FromJson

/-- A function of the interface: its selector, signature and inputs. -/
structure InterfaceFnJ where
  selector : Nat
  signature : String
  inputs : Array ParamJ
  deriving FromJson

/-- The interface's contract and functions. -/
structure InterfaceJ where
  contract : String
  functions : Array InterfaceFnJ
  deriving FromJson

instance : AboutContract InterfaceJ := ⟨(.contract ·.contract)⟩

/-- The ABI words of the function with selector `sel` (the `interface` document's inputs). -/
def argWords (sel : Nat) : PartM Nat := do
  let iface ← document InterfaceJ "interface"
  let some f := iface.functions.find? (·.selector == sel)
    | refusePart "input" s!"interface: no function with selector {sel}"
  f.inputs.foldlM (init := 0) fun n i => match i.words with
    | some ws => pure (n + ws.size)
    | none => refusePart "input" "interface: an input without words"

/-! ### The stages -/

/-- A stage of the manifest: its definition, kind, file, digest, pass and the stage before it, and
the manifest's row it is. -/
structure StageRef where
  defn : String
  kind : String
  file : String
  sha256 : String
  pass : String
  previous : Option String
  entry : Certify.Data.StageEntry

/-- The stages of the export, in order. -/
def stageRefs : PartM (Array StageRef) := do
  return (← manifest).stages.toArray.map fun s =>
    { defn := s.definition, kind := s.kind, file := s.file, sha256 := s.sha256, pass := s.pass,
      previous := s.previous, entry := s }

/-- The directory of the request's `stage_manifest`, which its stage files are relative to. -/
def manifestDir : PartM System.FilePath := do
  let c ← read
  let some d := c.req.documents.find? (·.kind == "stage_manifest")
    | refusePart "input" "the request names no stage_manifest document"
  return ((c.dir / d.path).parent.getD c.dir)

/-- A MIR function's name, as a `stage` document writes it. -/
structure MirFnNameJ where
  name : String

/-- A MIR program's function names. -/
structure MirNamesJ where
  functions : Array MirFnNameJ

/-- An EVM IR block's number, as a `stage` document writes it. -/
structure BlockLabelJ where
  label : Nat

/-- An EVM IR program's block numbers. -/
structure BlockLabelsJ where
  blocks : Array BlockLabelJ

/-- A stage's program: the one of its three kinds the document holds. -/
structure ProgramNamesJ where
  mir : Option MirNamesJ := none
  sched : Option BlockLabelsJ := none
  evm : Option BlockLabelsJ := none

/-- What the loop and recursion parts read of a `stage` document beside its values: the MIR
functions' names and the EVM IR blocks' numbers. -/
structure StageNamesJ where
  program : ProgramNamesJ

/-- A stage document's names, from its one read through the validated stage reader
(`Certify.Data.readStage`: its digest, the whole document read strictly, and that it is the
manifest row's stage, kind, index and pass, of the manifest's contract); a stage that is not is
refused at `input`. -/
def stageNames (s : StageRef) : PartM StageNamesJ := do
  let r ← match ← (Certify.Data.readStage (← manifest) (← manifestDir) s.entry).toBaseIO with
    | .ok r => pure r
    | .error e => refusePart "input" (toString e)
  let program : ProgramNamesJ := match r.stage.program with
    | .mir _ => { mir := some { functions := r.names.map fun name => { name } } }
    | .sched _ => { sched := some { blocks := r.labels.map fun label => { label } } }
    | .evm _ => { evm := some { blocks := r.labels.map fun label => { label } } }
  return { program }

/-- The MIR function names of the export, in order (its first stage document's
`program.mir.functions[].name`), when the `stage_manifest` lists its stages. -/
def mirNames? : PartM (Option (List String)) := do
  let ss ← stageRefs
  let some s0 := ss[0]? | return none
  let some m := (← stageNames s0).program.mir | refusePart "input" s!"{s0.defn}: not a lowered MIR program"
  return some (m.functions.toList.map (·.name))

/-- A constant's name as the commands take it, which must be in the environment. -/
def needConst (n : Name) : PartM Name := do
  unless (← getEnv).contains n do refusePart "input" s!"{n} is not in the environment (import its module)"
  return n

/-- Records a declaration the part added: a theorem with its statement and axioms, a definition
as checked. -/
def recordDecl (n : Name) : PartM Unit := do
  let some ci := (← getEnv).find? n
    | PartM.record { name := toString n, status := .failed, why := some "not declared" }
  let axs ← liftCoreM <| collectAxioms n
  let stmt ← liftTermElabM <| return toString (← Meta.ppExpr ci.type)
  let ok := axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·)
  PartM.record { name := toString n, status := if ok then .checked else .failed, axioms := axs.map toString,
                 statement := some stmt, why := if ok then none else some "depends on an axiom outside propext, Classical.choice, Quot.sound" }

/-- Elaborates a command the part built. -/
def run (stx : Syntax) : PartM Unit := elabCommand stx

end Certify.Loop.Part
