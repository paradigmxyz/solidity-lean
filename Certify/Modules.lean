import Lean
import Certify.Schema.Document
import Certify.Schema.AsmCert
import Certify.Data.Stage
import Certify.Stages.Cut.Infer

/-!
# `lake exe certify modules <request>`: a run's module plan

The certify driver writes a `certify_request` and its documents into a directory of its own (the
request may live anywhere in the package, or under its `.lake`, or be the `certify_request.json` of
the sandbox's run mount), then asks Lean for the modules to build. This command lays the run out:

* it reads the request and the documents the plan depends on (each after its SHA-256 checks):
  the `stage_manifest` (the export's stage files, in its order, and the directory they live in),
  every stage document it lists (whether a stage's program loops: `Certify.Stages.Cut.cutRouteOf`,
  the decision the stage parts take), the `interface` (whether the contract has bases: its
  `linearization`), the `spec_export` (which functions have a spec), every `asm_cert` (their
  routes), and whether the request names a `backend_output`;
* it plans every module of the run, in build order, each one part of `#certify`: the exported
  data (`Source`, `gen/<C>/Stage0`, `Mir<N>`, `Sched`, `Evm<N>`, `Bytecode`, `Manifest`, `Spec`),
  the `Lowering` and `Linearization`, the stage proofs (`Proofs/Runs/<Stage>`, `Proofs/Stages`,
  `Proofs/Assembly`; on the cut-point route, where a stage's program loops, no run proof of the
  first lowered MIR, `Proofs/Runs/<Stage>` for each later stage, `Proofs/Ends` for the final EVM
  IR's fixed fuel and `Proofs/Stages` importing exactly those, as `Certify.Stages.Part` proves
  them; and for an `asm_cert` of the execution routes with contexts `Proofs/Execution`, after
  the route `boundedMemory`'s per-call premise `MemPremise`, which the contract's proof provides
  and the plan never writes), the spec connection, the loop route's modules, `CtxGas`, `Shape`,
  `AnyCaller`, `Statement`, the non-vacuity companion (`Satisfiable`, the one module that is no
  part: `def Certified.<name>.Final.Satisfiable : Prop := certify_sat% Certified.<name>.Final.Statement`
  importing only `Statement` and `Certify.Audit.NonVacuity`; and `Companion`, its proof), `Final`
  (which imports `Companion`) and the backend's `Match`, `Statement` (its propositions, apart from
  their proofs), `Satisfiable` (no part: their companions' instances, importing only `Statement` and
  `Certify.Audit.NonVacuity`), `Certificate` and `Receipt` (tiers certified and compiled);
* it decides the run's caller route as the parts do (`Certify.Data.CallerRoute.routeOfRequest`, from the
  request's documents, evaluated in the interpreter only for a run that may be every caller): every
  caller plans `CtxGas` and `AnyCaller` (never for a spec over mappings, which the decision gives
  the fixed caller its footprint premise names), and a run that may be every caller gives its
  `Lowering` and `Statement` the export's final EVM IR (and the Lowering its bytecode), which the
  decision reads there; a route refused for `msg.sender` refuses the plan;
* it writes each module under the run's library directory `Certified/<name>/` (the module root the
  request's `module` names), or for a negative control's request (`negative = {id, ...}`) under
  `Certified/<name>/Negative/<id'>/`, its modules named `<name>.Negative.<id'>.<Module>` and
  importing only each other (`CertifyRequest.moduleRoot`: `id'` is the id with every character
  outside `[A-Za-z0-9_]` made `_` and a leading digit prefixed with `n`; two ids that map to the
  same `id'` are refused), wherever the request is, as its imports (plain `import M` lines) and
  one line `#certify <part> "<request>"` (`Satisfiable`: its definition), atomically, and refuses
  to overwrite a different file of the same path (the same bytes are kept). The line names the
  request by a path that resolves the same from
  the package root, where lake builds: relative to it, or absolute when the request is under the
  package's `.lake` and that resolves outside the package, or when it is exactly
  `<mount>/certify_request.json` for the run mount `mount` (`runMountOf`: the value of
  `CERTIFY_RUN_MOUNT`, else `/tmp/certify-run`, where the driver's sandbox mounts the run's sealed
  directory and every build of the run sees it), named as given, absolute with no `.` or `..`
  component and no symbolic link on the way. A request anywhere else is refused;
* it declares the run's library in `lakefile.lean` when the lakefile does not (the stanza the
  driver's pins accept: `lean_lib «<name>»` with `srcDir := "Certified"`), so lake resolves
  `<name>.<Module>`;
* it writes a `lean_report` (tool `modules`) at the request's `report` (relative to the request's
  directory, as every document the request names), whose probe `modules` is the ordered list of
  module names the driver builds, whose probe `plan` lists each module's `{module, path, part}`
  (`PlanEntry`, exactly those fields: `PlanEntry.decode` refuses any other), and whose probe
  `provided` lists each module the contract's proof provides and the plan builds but never writes
  (the route `boundedMemory`'s `MemPremise`) as `{module, path}` (`ProvidedEntry`), empty on every
  other route: the driver records each with its SHA-256.

A run's modules are named for the run (`<name>.Shape`, ...) and its declarations live under the
request's `module` (`Certified.<name>`), as the parts expect. What the plan cannot lay out (the
call route, whose `CallSpec` and `Ctx` modules no part writes; the recursive route's composition)
is refused with the reason, before any file is written.

The command links nothing of the proof libraries into `lake exe certify`: the caller route is
evaluated in the interpreter, in an environment that imports `Certify.Data.CallerRoute` (built by
`lake build Certify`).
-/

namespace Certify.Modules

open Lean Certify.Schema

/-- One module of a run's plan. -/
structure Planned where
  /-- The module's name, `<name>.<rel>`. -/
  module : String
  /-- Its file, relative to the run's library directory `Certified/<name>`. -/
  rel : String
  /-- The `#certify` part its one command runs. -/
  part : String
  /-- Its imports, in order. -/
  imports : Array String
  /-- Its body after the imports, when it is not one `#certify` line: the companion's
  `Satisfiable`, which runs no part. -/
  body : Option String := none
  /-- A module the contract's own proof writes, never the plan (the bounded-memory route's
  `MemPremise`): the plan builds it in its place, and refuses when its file is missing. -/
  provided : Bool := false
  deriving Repr, Inhabited, BEq

/-- One module of the `plan` probe of the `modules` report: its name, its file relative to the
package root, and its part. The driver reads exactly these fields. -/
structure PlanEntry where
  module : String
  path : String
  part : String
  deriving FromJson, ToJson, Repr, Inhabited, BEq

/-- A `plan` probe entry, decoded once, refusing a missing or any other field. -/
def PlanEntry.decode (j : Json) : Except String PlanEntry := Schema.strictly "plan" j

/-- One module of the `provided` probe of the `modules` report: a module the contract's proof
provides (`Planned.provided`), its name and its file relative to the package root. -/
structure ProvidedEntry where
  module : String
  path : String
  deriving FromJson, ToJson, Repr, Inhabited, BEq

/-- A `provided` probe entry, decoded once, refusing a missing or any other field. -/
def ProvidedEntry.decode (j : Json) : Except String ProvidedEntry := Schema.strictly "provided" j

/-- The `plan` and `provided` probes of the modules `ps` laid out in the run's library directory
`relDir` (`Certified/<name>`, relative to the package root): every module in the plan, and the
modules the contract's proof provides. -/
def planProbes (relDir : System.FilePath) (ps : Array Planned) : Array PlanEntry × Array ProvidedEntry :=
  let rel (p : Planned) := (relDir / p.rel).toString
  (ps.map fun p => { module := p.module, path := rel p, part := p.part },
    (ps.filter (·.provided)).map fun p => { module := p.module, path := rel p })

/-- What the plan reads of the request's documents. -/
structure Inputs where
  /-- The directory of the stage manifest, relative to the request's directory, as path components
  (`["gen", "Counter"]`); the stage modules take the same path under `Certified/<name>`. -/
  genDir : List String
  /-- The stage files of the manifest, without `.json`, in its order (`Stage0`, `Sched`, ...). -/
  stages : Array String
  /-- The request names a `spec_export`. -/
  specExport : Bool := false
  /-- The functions the `spec_export` has a spec for, qualified (`C.f`). -/
  specFns : Array String := #[]
  /-- The contract has bases (the `interface` document's `linearization` has more than one). -/
  bases : Bool := false
  /-- The routes of the request's `asm_cert` documents. -/
  asmRoutes : Array String := #[]
  /-- The request names a `backend_output`. -/
  backend : Bool := false
  /-- The run may be every caller (`Certify.Data.CallerRoute.Facts.mayBeAny`): its Lowering and
  Statement read the final EVM IR. -/
  mayBeAny : Bool := false
  /-- The run's caller route is every caller (`Certify.Data.CallerRoute`'s decision). -/
  anyCaller : Bool := false
  /-- A stage's program loops (`Certify.Stages.Cut.cutRouteOf` on the stage documents): the
  stages are proved through cut points, the first lowered MIR has no run proof, and the final EVM
  IR's fixed fuel has its own module (`Certify.Stages.Part`). -/
  cutRoute : Bool := false
  deriving Repr, Inhabited

/-! ## Names -/

/-- Whether `s` is a Lean identifier atom that needs no quoting. -/
def isAtom (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_' || c == '\''

/-- The driver's run names (`run::check_name`): a lowercase letter, then lowercase letters, digits
and `_`. -/
def isRunName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isLower && cs.all fun c => c.isLower || c.isDigit || c == '_'

/-- A Solidity identifier: `[A-Za-z_$][A-Za-z0-9_$]*`. -/
def isContractName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_' || c == '$') && cs.all fun c => c.isAlphanum || c == '_' || c == '$'

/-- `Evm1` to `evm1`: a stage file's definition name, as `run_<stage>` names it. -/
def lowerFirst (s : String) : String :=
  match s.toList with
  | [] => s
  | c :: cs => String.ofList (c.toLower :: cs)

/-- Whether a stage file's name is one `-Zemit-lean-stages` writes: `Stage0`, `Mir<N>`, `Sched`
or `Evm<N>`. -/
def isStageFile (s : String) : Bool :=
  let num (p : String) := s.startsWith p && s.length > p.length &&
    (s.toList.drop p.length).all Char.isDigit
  s == "Stage0" || s == "Sched" || num "Mir" || num "Evm"

/-! ## The plan -/

/-- The loop routes of the request: the function (`C.f`) and the route's name. -/
def loopFns (req : CertifyRequest) : Array (String × String) :=
  req.routes.filterMap fun r => match r.route with
    | .loopErasure _ => some (r.function, "loopErasure")
    | .while _ => some (r.function, "while")
    | _ => none

/-- The unqualified name of `C.f`. -/
def unqualified (f : String) : String := (f.splitOn ".").getLast?.getD f

/-- The composition the backend publishes for a tier (`Certify.Backend.mainOf`):
`spec_to_bytecode` (certified) or `source_to_bytecode` (compiled); none for another tier. -/
def backendMain : Tier → Option String
  | .certified => some "spec_to_bytecode"
  | .compiled => some "source_to_bytecode"
  | _ => none

/-- The body of the run's `Backend.<Contract>Satisfiable`: the instances of the hypotheses of the
backend's two propositions (`Certify.Backend.Statement`), each `certify_sat%` of its statement. -/
def backendSatisfiableBody (contract main : String) : String :=
  let ns := s!"{contract}Certificate"
  s!"def {ns}.{main}.Satisfiable : Prop := certify_sat% {ns}.{main}.Statement\n" ++
    s!"def {ns}.Satisfiable : Prop := certify_sat% {ns}.Statement\n"

/-- The plan of a run: every module, in build order. -/
def plan (req : CertifyRequest) (inp : Inputs) : Except String (Array Planned) := do
  let name := req.name
  unless isRunName name do
    throw s!"the run's name {name.quote} is not lowercase letters, digits and _ (a name the driver gives a run)"
  unless isContractName req.contract && isAtom req.contract do
    throw s!"the contract {req.contract.quote} is not a name a module can carry"
  unless req.module == s!"Certified.{name}" do
    throw s!"the request's module {req.module} is not Certified.{name} (a run's modules are named for the run)"
  if req.tier == .openFunctional then
    throw "the call route (tier open_functional) has no module plan: no part writes its CallSpec and Ctx modules"
  if inp.asmRoutes.contains "recursive" then
    throw "the recursive route has no module plan: no part composes its cut-point stages"
  unless inp.genDir.all isAtom && !inp.genDir.isEmpty do
    throw s!"the stage manifest's directory {"/".intercalate inp.genDir} is not a module path"
  for s in inp.stages do
    unless isStageFile s do throw s!"the stage manifest names {s}.json, not a stage -Zemit-lean-stages writes"
  if inp.stages.isEmpty then throw "the stage manifest names no stage"
  unless inp.stages.contains "Stage0" do
    throw "the stage manifest names no Stage0, the source stage the run's Lowering, loop cuts and backend match import"
  if let some n := req.negative then
    unless isAtom (negativeComponent n.id) do
      throw s!"the negative control's id {n.id.quote} maps to no module name component"
  let some finalEvm := inp.stages.reverse.find? (·.startsWith "Evm")
    | throw "the stage manifest names no EVM IR stage"
  let loops := loopFns req
  for (f, _) in loops do
    unless isAtom (unqualified f) do throw s!"the loop function {f} is not a name a module can carry"
  let mut out : Array Planned := #[]
  let mod (rel : String) : String := req.moduleRoot ++ "." ++ rel
  let gen (s : String) : String := mod (".".intercalate (inp.genDir ++ [s]))
  let genRel (s : String) : String := ".".intercalate (inp.genDir ++ [s])
  let add (out : Array Planned) (rel part : String) (imports : Array String) : Array Planned :=
    out.push { module := mod rel, rel := "/".intercalate (rel.splitOn ".") ++ ".lean", part, imports }
  let specTier := req.tier == .certified || req.tier == .functional
  let withSpec := inp.specExport && specTier
  let isLoop := !loops.isEmpty
  let unrolled := req.routes.any fun r => match r.route with | .unrolled .. => true | _ => false
  -- The spec connection's part: with constructor widths the one with the constructor's probe, which
  -- imports `Verify.Generic.CtorWords` (as the Lowering does then); the default part does not, so the
  -- shape, which imports the SpecConnect and the call route, never imports both.
  let specPart := if req.constructorWidths.isEmpty then "Certify.SpecConnect.Part" else "Certify.SpecConnect.Ctor"
  -- Every caller reads the shape's call route (`Certify.Shape`), which no module of a run with
  -- constructor widths may import beside its Lowering (the spec connection states the constructor's
  -- arguments for the fixed caller only).
  if inp.anyCaller && !req.constructorWidths.isEmpty then
    throw "every caller with constructor arguments has no module plan: the constructor's arguments are stated for the fixed caller only"
  -- The exported data: the source unit, the stages, the bytecode, the manifest and the spec.
  out := add out "Source" "source" #["Certify.Frontend.Part"]
  if inp.bases then
    out := add out "Linearization" "c3" #["Certify.Data.Linearization", mod "Source"]
  for s in inp.stages do
    out := add out (genRel s) "stage" #["Certify.Data.Stage"]
  out := add out (genRel "Bytecode") "stage" #["Certify.Data.Stage"]
  out := add out (genRel "Manifest") "stage" #["Certify.Data.Stage"]
  if inp.specExport then
    out := add out (genRel "Spec") "spec" #["Certify.Data.Spec"]
  let stageMods := inp.stages.map gen
  -- The source stage (not on the loop route, whose source stage is the loop obligations').
  unless isLoop do
    -- The constructor's words (`Verify.Generic.CtorWords`, `CtorLoop`) only for a constructor with
    -- arguments: they cannot share an environment with the shape's call route (both declare
    -- `SolidCore.Refinement.Generic.widthsOf_length.match_1_1`), and the shape imports the Lowering.
    out := add out "Lowering" "lowering"
      (#["Certify.Data.Lowering", mod "Source", gen "Stage0"] ++
        (if inp.mayBeAny then #[gen finalEvm, gen "Bytecode"] else #[]) ++
        (if req.constructorWidths.isEmpty then #[] else #["Verify.Generic.CtorWords", "Verify.Generic.CtorLoop"]))
  -- The backend stages: one run proof per stage, their composition, the assembly. On the cut-point
  -- route (a stage's program loops) the first lowered MIR, the manifest's first stage, has no run
  -- proof (`#certify run_stage0` is refused there): each later stage is proved from the one before it
  -- through cut points, `Ends` proves the final EVM IR's fixed fuel, and `Stages` composes them.
  if inp.cutRoute && inp.stages[0]? != some "Stage0" then
    throw s!"the stage manifest lists {(inp.stages[0]?).getD ""}.json first: on the cut-point route every stage after the first lowered MIR, Stage0, is proved from the one before it"
  let runStages := if inp.cutRoute then inp.stages.extract 1 inp.stages.size else inp.stages
  for s in runStages do
    out := add out s!"Proofs.Runs.{s}" s!"run_{lowerFirst s}"
      (#["Certify.Stages.Part", gen "Manifest"] ++ stageMods)
  if inp.cutRoute then
    out := add out "Proofs.Ends" "ends" (#["Certify.Stages.Part", gen "Manifest"] ++ stageMods)
  out := add out "Proofs.Stages" "stages"
    (#["Certify.Stages.Part", gen "Manifest"] ++ stageMods ++ runStages.map (fun s => mod s!"Proofs.Runs.{s}") ++
      (if inp.cutRoute then #[mod "Proofs.Ends"] else #[]))
  -- The execution routes with contexts: `#certify execution` on the run's asm_cert, composed with the
  -- stages read backwards (`Certify.Stages.ExecPart`); the route `boundedMemory` imports its per-call
  -- premise, the run's `MemPremise`, which the contract's proof provides.
  let execRoutes := inp.asmRoutes.filter (["runContexts", "knownContexts", "boundedMemory"].contains ·)
  if execRoutes.size > 1 then
    throw s!"the request names several asm_cert documents of the execution routes ({", ".intercalate execRoutes.toList})"
  if let some r := execRoutes[0]? then
    let bounded := r == "boundedMemory"
    if bounded then
      out := out.push { module := mod "MemPremise", rel := "MemPremise.lean", part := "premise", imports := #[],
                        provided := true }
    out := add out "Proofs.Execution" "execution"
      (#["Certify.Stages.ExecPart", gen "Manifest", gen "Bytecode"] ++ stageMods ++ #[mod "Proofs.Stages"] ++
        (if bounded then #[mod "MemPremise"] else #[]))
  unless isLoop do
    out := add out "Proofs.Assembly" "assembly"
      #["Certify.Stages.Part", gen finalEvm, gen "Bytecode", gen "Manifest"]
  if isLoop then
    -- The loop route (loops2's module plan): per function the cut, the obligations, the
    -- resources and the join; one function takes the one-function forms.
    let several := loops.size > 1
    let hasSpec (f : String) := withSpec && inp.specFns.contains f
    for (f, _) in loops do
      let fn := unqualified f
      let L := s!"Loops.{fn}"
      out := add out s!"{L}.Cut" "loop_cut" #["Certify.Loop.Part.Cut", gen "Stage0"]
      let base := #["Certify.Loop.Part.Obl", gen "Stage0", mod s!"{L}.Cut", mod "Source"]
      out := add out s!"{L}.Data" "loop_obligations" base
      for j in List.range 8 do
        out := add out s!"{L}.V{j}" "loop_obligations" #["Certify.Loop.Part.Obl", mod s!"{L}.Data"]
      out := add out s!"{L}.Obl" "loop_obligations" (base ++ (List.range 8).toArray.map (fun j => mod s!"{L}.V{j}"))
    let anySpec := loops.any (hasSpec ·.1)
    if anySpec then
      out := add out "LoopCore" "loop_core" #["Certify.Loop.Part.Final", mod "Source"]
      let whiles := (loops.filter (·.2 == "while")).map fun (f, _) => mod s!"Loops.{unqualified f}.Obl"
      out := add out "LoopSpec" "spec_connect"
        (#[specPart, mod "LoopCore", gen "Spec", mod "Source"] ++ whiles)
    let mut joins : Array String := #[]
    for (f, _) in loops do
      let fn := unqualified f
      let P (part : String) := if several then s!"Loop.{fn}.{part}" else s!"Loop{part}"
      out := add out (P "Valid") "loop_valid" #["Certify.Loop.Part.Final"]
      out := add out (P "Resources") "loop_resources"
        #["Certify.Loop.Part.Resources", gen "Bytecode", gen finalEvm]
      let mut joinImports := #["Certify.Loop.Part.Final", mod s!"Loops.{fn}.Obl", mod (P "Resources"),
        mod (P "Valid"), mod "Proofs.Stages", mod "Source"]
      if hasSpec f then
        out := add out (P "NonVac") "loop_nonvac" #["Certify.Loop.Part.Final", gen "Spec", mod (P "Valid")]
        joinImports := joinImports ++ #[mod "LoopSpec", mod (P "NonVac"), gen "Spec"]
      out := add out (P "Join") "loop_join" joinImports
      joins := joins.push (mod (P "Join"))
    if several then
      out := add out "LoopJoin" "loop_parts" (#["Certify.Loop.Part.Final"] ++ joins)
    if inp.specExport then
      out := add out "LoopSpecInventory" "loop_inventory" #["Certify.Loop.Part.Final", gen "Spec"]
  else
    if withSpec then
      out := add out "SpecConnect" "spec_connect"
        (#[specPart, mod "Lowering", gen "Spec"] ++
          (if unrolled then #["Verify.Generic.UnrollSpec"] else #[]))
    if inp.anyCaller then
      out := add out "CtxGas" "ctxgas"
        (#["Certify.Stages.CtxGasPart", gen "Manifest", gen "Bytecode"] ++ stageMods)
    let shapeLib := if req.constructorWidths.isEmpty then "Certify.Shape" else "Certify.Shape.Ctor"
    out := add out "Shape" "shape"
      (#[shapeLib, mod "Lowering", mod "Proofs.Stages", gen "Manifest", gen "Bytecode"] ++
        (if withSpec then #[gen "Spec", mod "SpecConnect"] else #[]))
    if inp.anyCaller then
      out := add out "AnyCaller" "any_caller"
        #["Certify.Shape", mod "Lowering", mod "Proofs.Stages", gen "Manifest", mod "CtxGas"]
  -- The published statement and its proof.
  let libs := if isLoop then
      #["Verify.Shapes", "Verify.ShapeBundle", "Verify.ShapeSpecExport", "Verify.Spec.Contract",
        "Verify.Spec.TreeLoop", mod "Source"]
    else
      #["Verify.Generic.Expected", "Verify.ShapeBundle", "Verify.ShapeSpecExport", "Verify.ShapeGeneric",
        "Verify.Spec.TreeMap", "Verify.Spec.GhostStep", mod "Lowering"] ++
        (if unrolled then #["Verify.Generic.Unroll"] else #[])
  out := add out "Statement" "statement"
    (#["Certify.Statement.Command"] ++ libs ++ #[gen "Manifest", gen "Bytecode"] ++
      (if withSpec then #[gen "Spec"] else #[]) ++ (if inp.mayBeAny && !isLoop then #[gen finalEvm] else #[]))
  let proof := if isLoop then
      #[mod "LoopJoin"] ++ (if inp.specExport then #[mod "LoopSpecInventory"] else #[])
    else
      #[mod "Shape"] ++ (if inp.anyCaller then #[mod "AnyCaller"] else #[])
  -- The non-vacuity companion (`Certify.Audit.NonVacuity`): the instance of the statement's
  -- hypotheses, in a module that sees only the statement and the walk, and its proof from the
  -- run's witnesses (`Certify.Statement.Companion`), which the final module imports.
  let ns := s!"Certified.{name}.Final"
  out := out.push {
    module := mod "Satisfiable", rel := "Satisfiable.lean", part := "satisfiable"
    imports := #[mod "Statement", "Certify.Audit.NonVacuity"]
    body := some s!"def {ns}.Satisfiable : Prop := certify_sat% {ns}.Statement\n" }
  out := add out "Companion" "companion" (#["Certify.Statement.Companion", mod "Satisfiable"] ++ proof)
  out := add out "Final" "final" (#["Certify.Statement.Command", mod "Statement"] ++ proof ++ #[mod "Companion"])
  -- The backend's composition with the published statement, when the run has a backend: the
  -- match, the propositions apart from their proofs, their companions' instances (a module that
  -- sees only the propositions and the walk), the composition with its companion, and the receipt
  -- with its own.
  if inp.backend then
    let C := req.contract
    let some main := backendMain req.tier
      | throw s!"the backend composes the tiers certified and compiled, not {repr req.tier}"
    out := add out s!"Backend.{C}Match" "backend_match"
      #["ModelAdapters", gen "Stage0", "Certify.Backend.Match"]
    out := add out s!"Backend.{C}Statement" "backend_statement"
      #[mod s!"Backend.{C}Match", mod "Statement", "Certify.Backend.Statement"]
    out := out.push {
      module := mod s!"Backend.{C}Satisfiable", rel := s!"Backend/{C}Satisfiable.lean", part := "backend_satisfiable"
      imports := #[mod s!"Backend.{C}Statement", "Certify.Audit.NonVacuity"]
      body := some (backendSatisfiableBody C main) }
    out := add out s!"Backend.{C}Certificate" "backend_certificate"
      #[mod s!"Backend.{C}Match", mod "Final", "SolidCore.Refinement.Generic.Value", "Verify.ShapeGeneric",
        mod s!"Backend.{C}Satisfiable", "Certify.Backend.Certificate"]
    out := add out s!"Backend.{C}Receipt" "backend_receipt"
      #[mod s!"Backend.{C}Certificate", "Certify.Backend.Certificate"]
  -- Every module once.
  let names := out.map (·.module)
  for i in [0:names.size] do
    if (names.extract 0 i).contains names[i]! then throw s!"the plan lists {names[i]!} twice"
  -- Every module of the run a module imports is one the plan builds before it: a plan never
  -- writes a module whose import nothing provides.
  let runPrefix := req.moduleRoot ++ "."
  for i in [0:out.size] do
    for m in out[i]!.imports do
      if m.startsWith runPrefix && !(names.extract 0 i).contains m then
        throw s!"the plan's {out[i]!.module} imports {m}, which the plan does not build before it"
  return out

/-- A module's text: its imports and one `#certify` line on the request at `request` (or its own
body). -/
def Planned.text (p : Planned) (request : String) : String :=
  String.join (p.imports.toList.map fun m => s!"import {m}\n") ++
    "\n" ++ p.body.getD s!"#certify {p.part} {request.quote}\n"

/-! ## Reading the documents -/

/-- What the plan reads of the `interface` document: the contract it is about, the linearization
(the contract and its bases) and the immutables. -/
structure InterfaceDoc where
  contract : String
  linearization : Option (Array Json) := none
  immutables : Option (Array Json) := none
  deriving FromJson

instance : AboutContract InterfaceDoc := ⟨(.contract ·.contract)⟩

/-- One spec of a `spec_export` bundle: the function it is for. -/
structure SpecDoc where
  name : String
  deriving FromJson

/-- A bundle's spec: its specs. -/
structure BundleSpecDoc where
  specs : Array SpecDoc
  deriving FromJson

/-- A contract's bundle: its spec, when it has one. -/
structure BundleDoc where
  spec : Option BundleSpecDoc := none
  deriving FromJson

/-- One contract of a `spec_export`: its name and bundle. -/
structure SpecContractDoc where
  name : String
  bundle : Option BundleDoc := none
  deriving FromJson

/-- What the plan reads of a `spec_export`: its contracts. -/
structure SpecExportDoc where
  contracts : Array SpecContractDoc
  deriving FromJson

instance : AboutContract SpecExportDoc := ⟨fun e => .exports (e.contracts.map (·.name))⟩

/-- One feature of `source_facts`: whether only the constructor reaches it. -/
structure FeatureDoc where
  creation_only : Option Bool := none
  deriving FromJson

/-- What the plan reads of `source_facts`: the contract they are about and its features. -/
structure SourceFactsDoc where
  contract : String
  features : Option (Array FeatureDoc) := none
  deriving FromJson

instance : AboutContract SourceFactsDoc := ⟨(.contract ·.contract)⟩

/-- A document body decoded as `α`, the decoding error prefixed with the document's kind. -/
def decodeDoc {α} [FromJson α] (kind : String) (body : Json) : Except String α :=
  (fromJson? body).mapError (s!"{kind}: " ++ ·)

/-- The stage manifest's file names, without `.json`, in its order. -/
def stageFiles (m : Data.StageManifest) : Except String (Array String) := do
  m.stages.toArray.mapM fun s => do
    let f := s.file
    unless f.endsWith ".json" do throw s!"stage_manifest: stage file {f.quote} is not a .json document"
    return String.ofList (f.toList.take (f.length - 5))

/-- Whether the `interface` document's `linearization` names bases. -/
def hasBases (iface : InterfaceDoc) : Bool :=
  match iface.linearization with
  | some l => l.size > 1
  | none => false

/-- The functions of `contract` the `spec_export` has a spec for. -/
def specFunctions (spec : SpecExportDoc) (contract : String) : Array String :=
  spec.contracts.filter (·.name == contract) |>.flatMap fun c =>
    ((c.bundle.bind (·.spec)).map fun s => s.specs.map (·.name)).getD #[]

/-- Whether the run may be every caller, before any evaluation (`Certify.Data.CallerRoute.Facts.mayBeAny`,
restated here on the documents so the plan links no proof library): the generic route, no
constructor arguments, not the runtime-only tier, no unrolled loop, tier `certified`. -/
def mayBeAny (req : CertifyRequest) (iface : Option InterfaceDoc) (sourceFacts : Option SourceFactsDoc) : Bool :=
  let loops := req.routes.any fun r => match r.route with
    | .loopErasure _ | .while _ | .unrolled .. => true
    | _ => false
  let features := (sourceFacts.bind (·.features)).getD #[]
  let immutables := (iface.bind (·.immutables)).getD #[]
  let runtime := req.constructorWidths.isEmpty && !features.isEmpty && immutables.isEmpty &&
    features.all (·.creation_only == some true)
  !loops && req.constructorWidths.isEmpty && !runtime && req.tier == .certified

unsafe def routeOfRequestUnsafe (path : String) : IO Json := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Certify.Data.CallerRoute }] {} (loadExts := true)
  let f ← IO.ofExcept <| env.evalConst (String → IO Json) {} `Certify.Data.CallerRoute.routeOfRequest
  f path

/-- The run's caller route from its documents (`Certify.Data.CallerRoute.routeOfRequest`, evaluated in
the interpreter): `{caller, gas?, note, sym}` or `{error}`. -/
@[implemented_by routeOfRequestUnsafe]
opaque routeOfRequest (path : String) : IO Json

/-- What the plan reads of the caller route's answer: `{caller, note, refused}` or `{error}`. -/
structure RouteAnswer where
  error : Option String := none
  caller : Option String := none
  note : Option String := none
  refused : Option Json := none
  deriving FromJson

/-- The plan's reading of the caller route's answer `j` (`routeOfRequest`'s): every caller or not,
or why the plan is refused (a route refused for `msg.sender`, a decision that could not be
evaluated, or a request that asks for every caller the decision does not give). -/
def decideOfAnswer (req : CertifyRequest) (j : Json) : Except String Bool := do
  let .ok a := (fromJson? j : Except String RouteAnswer)
    | throw s!"the caller route: unexpected {j.compress}"
  if let some e := a.error then throw s!"the caller route: {e}"
  match a.caller with
  | some "any" => return true
  | some "0x2000" =>
    if req.anyCaller then
      throw s!"the request asks for every caller (any_caller), which the decision does not give: {a.note.getD ""}"
    return false
  | some "blocked" => throw s!"the caller route: BLOCKED (msg.sender): {(a.refused.getD .null).compress}"
  | _ => throw s!"the caller route: unexpected {j.compress}"

/-- The caller route of the plan (`decideOfAnswer` of `routeOfRequest`'s answer). Evaluated only for a
run that may be every caller. -/
def decideRoute (req : CertifyRequest) (inp : Inputs) (path : String) : IO (Except String Bool) := do
  unless inp.mayBeAny do
    return if req.anyCaller then .error "the request asks for every caller (any_caller), which a run that cannot be every caller does not give" else .ok false
  return decideOfAnswer req (← routeOfRequest path)

/-- A stage's program as the route decision reads it. -/
def routeProg : Data.StageProgram → Stages.Cut.Prog
  | .mir m => .ofMir m
  | .sched p | .evm p => .ofEvm p

/-- Whether the export is on the cut-point route, decided on the stage documents the manifest `m`
lists (relative to `mdir`), each read once as the stage parts read it (`Certify.Data.readStage`: its
SHA-256 checked against the manifest's row, decoded strictly, refused unless it is that stage of that
contract), by the stage parts' predicate (`Certify.Stages.Cut.cutRouteOf`). -/
def cutRouteOfManifest (m : Data.StageManifest) (mdir : System.FilePath) : IO Bool := do
  let mut ps := #[]
  for e in m.stages do
    let r ← Data.readStage m mdir e
    ps := ps.push (r.stage.pass, routeProg r.stage.program)
  IO.ofExcept ((Stages.Cut.cutRouteOf ps.toList).mapError (s!"the stage manifest's stages: " ++ ·))

/-- The plan's inputs from the request's documents, each read after its digest checks, relative to
the request's directory `dir`. -/
def readInputs (req : CertifyRequest) (dir : System.FilePath) : IO Inputs := do
  let some mref := req.documents.find? (·.kind == "stage_manifest")
    | throw <| IO.userError "the request names no stage_manifest"
  let some manifest ← req.document? Data.StageManifest dir "stage_manifest"
    | throw <| IO.userError "the request names no stage_manifest"
  let stages ← IO.ofExcept (stageFiles manifest)
  let genDir := ((mref.path.splitOn "/").dropLast).filter (· != ".")
  if genDir.any (· == "..") then
    throw <| IO.userError s!"the stage manifest {mref.path} is outside the request's directory"
  let cutRoute ← cutRouteOfManifest manifest ((dir / mref.path).parent.getD dir)
  let iface ← req.document? InterfaceDoc dir "interface"
  let spec ← req.document? SpecExportDoc dir "spec_export"
  -- Each `asm_cert` is read once, typed at its version; the plan reads its route from that value.
  let asm ← req.asmCerts dir
  let facts ← req.document? SourceFactsDoc dir "source_facts"
  return { genDir, stages, cutRoute, specExport := spec.isSome, mayBeAny := mayBeAny req iface facts,
           specFns := (spec.map (specFunctions · req.contract)).getD #[],
           bases := (iface.map hasBases).getD false,
           asmRoutes := asm.map (·.2.route),
           backend := req.documents.any (·.kind == "backend_output") }

/-! ## Writing -/

/-- Writes `text` at `path` through a scratch file in the same directory and a rename, so the
file is never half written. A file already there with the same bytes is kept (`false`); one with
other bytes is refused. Returns whether it wrote. -/
def writeAtomic (path : System.FilePath) (text : String) : IO Bool := do
  if ← path.pathExists then
    if (← IO.FS.readFile path) == text then return false
    throw <| IO.userError s!"{path} exists with other content; refusing to overwrite it"
  if let some d := path.parent then IO.FS.createDirAll d
  let t ← IO.monoNanosNow
  let tmp : System.FilePath := path.toString ++ s!".tmp{t}"
  IO.FS.writeFile tmp text
  IO.FS.rename tmp path
  return true

/-- The stanza that declares the run's library: the driver's (solar's `lakefile_lib`). -/
def lakefileStanza (name contract : String) : String :=
  s!"\n-- {name}: the stages of Certified/{name}/{name}.sol's {contract} and their kernel proofs, which\n" ++
  "-- solar's scripts/certify writes.\n" ++
  s!"lean_lib «{name}» where\n  srcDir := \"Certified\"\n  roots := #[`{name}.Proofs]\n  globs := #[.submodules `{name}]\n"

/-- Whether the lakefile declares `lean_lib <name>` (as `«name»` or bare) at a line's start. -/
def libDeclared (text name : String) : Bool :=
  (text.splitOn "\n").any fun l =>
    l.startsWith "lean_lib " &&
      (let r := String.ofList (l.toList.drop 9)
       [s!"«{name}»", name].any fun n => r == n || r.startsWith (n ++ " "))

/-- Declares the run's library in `lakefile.lean` (in the working directory) unless it is
declared; returns what it did. -/
def ensureLib (name contract : String) : IO String := do
  let lf : System.FilePath := "lakefile.lean"
  unless ← lf.pathExists do throw <| IO.userError "no lakefile.lean in the working directory (run in the Lean project)"
  let text ← IO.FS.readFile lf
  if libDeclared text name then return "declared"
  let t ← IO.monoNanosNow
  let tmp : System.FilePath := s!"lakefile.lean.tmp{t}"
  IO.FS.writeFile tmp (text ++ lakefileStanza name contract)
  IO.FS.rename tmp lf
  return "appended"

/-- Where a run's modules go and how they name the request. -/
structure Layout where
  /-- The run's library directory, `<package>/Certified/<name>`: the module root the request's
  `module` (`Certified.<name>`) names, where lake finds `<name>.<Module>`; for a negative control
  `<package>/Certified/<name>/Negative/<id'>`, where lake finds `<name>.Negative.<id'>.<Module>`. -/
  moduleDir : System.FilePath
  /-- `moduleDir` relative to the package root. -/
  relDir : System.FilePath
  /-- The request's path as each module's `#certify` line names it, resolving the same from the
  package root (where lake builds): relative to the package root when the request is in the
  package, else absolute (a request under the package's `.lake` where that resolves outside it, or
  the run mount's request). -/
  ref : String
  deriving Repr, BEq

/-- `path` relative to the directory `dir` when it is strictly under it (both resolved paths). -/
def under (dir path : System.FilePath) : Option String :=
  let pre := dir.toString ++ "/"
  if path.toString.startsWith pre then some (String.ofList (path.toString.toList.drop pre.length)) else none

/-- The environment variable naming the run mount (`runMountOf`). -/
def runMountVar : String := "CERTIFY_RUN_MOUNT"

/-- The run mount when `CERTIFY_RUN_MOUNT` is unset or empty: where the driver's sandbox mounts the
run's sealed directory. -/
def defaultRunMount : String := "/tmp/certify-run"

/-- Whether `p` is absolute and plain: `/` then one or more components, none empty, `.` or `..` (so
no trailing `/` either). -/
def plainAbsolute (p : System.FilePath) : Bool :=
  p.isAbsolute && match p.toString.splitOn "/" with
    | "" :: rest => !rest.isEmpty && rest.all (fun c => c != "" && c != "." && c != "..")
    | _ => false

/-- The run mount for the value `v` of `CERTIFY_RUN_MOUNT`: `defaultRunMount` when unset or empty;
none (no run mount is accepted) when the value is not plain and absolute (`plainAbsolute`). -/
def runMountOf (v : Option String) : Option System.FilePath :=
  let s := match v with
    | none => defaultRunMount
    | some "" => defaultRunMount
    | some s => s
  let p : System.FilePath := s
  if plainAbsolute p then some p else none

/-- The layout of the run `name` whose request is at `reqPath` (relative to `root` unless absolute),
in the package at `root`. The request may be anywhere in the package, or under the package's
`.lake` (which may resolve elsewhere), or be exactly `<mount>/certify_request.json` for the run
mount `mount`, as given (plain and absolute) and its own resolved path (no link on the way, the
mount's included); any other request is refused, since a module's `#certify` line could not name
it as lake sees the package. -/
def layout (root reqPath : System.FilePath) (req : CertifyRequest)
    (mount : Option System.FilePath) : IO Layout := do
  let rootR ← IO.FS.realPath root
  let reqR ← IO.FS.realPath (if reqPath.isAbsolute then reqPath else root / reqPath)
  let relDir := (req.moduleRoot.splitOn ".").foldl (· / ·) (System.FilePath.mk "Certified")
  let moduleDir := root / relDir
  if let some rel := under rootR reqR then return { moduleDir, relDir, ref := rel }
  let lake := root / ".lake"
  if ← lake.isDir then
    if (under (← IO.FS.realPath lake) reqR).isSome then return { moduleDir, relDir, ref := reqR.toString }
  if let some m := mount then
    if plainAbsolute reqPath && reqPath.parent == some m && reqPath.fileName == some "certify_request.json"
        && reqR == reqPath then
      return { moduleDir, relDir, ref := reqPath.toString }
  throw <| IO.userError s!"the request {reqR} is outside the package {rootR} and its .lake"

/-- `certify modules REQUEST`: writes the run's modules and the `lean_report` whose `modules`
probe is the build list. Exit 0 with the list; 1 when the request cannot be laid out (the report
then holds the refusal; no module is written when the plan is refused); 2 on a usage error or an
unreadable request. The run mount is `mount` (`runMountOf`); `main` reads it from `CERTIFY_RUN_MOUNT`. -/
def runAt (mount : Option System.FilePath) (args : List String) : IO UInt32 := do
  let emit (code : UInt32) (kvs : List (String × Json)) : IO UInt32 := do
    IO.println (Json.mkObj ([("command", Json.str "modules")] ++ kvs)).compress
    return code
  let [reqPath] := args
    | emit 2 [("ok", false), ("error", "usage"), ("message", "modules REQUEST")]
  let (req, dir) ← match ← (readRequest reqPath).toBaseIO with
    | .ok v => pure v
    | .error e => return ← emit 2 [("ok", false), ("error", "input"), ("message", toString e)]
  let reportPath := dir / req.report
  let refuse (why : String) : IO UInt32 := do
    let t : TheoremResult := { name := s!"{req.module}.modules", status := .refused, why := some why,
                               failureClass := some "input" }
    let report : LeanReport := { module := req.module, tool := "modules", theorems := #[t] }
    writeDocument reportPath "lean_report" (toJson report)
    emit 1 [("ok", false), ("error", "refused"), ("message", why), ("report", reportPath.toString)]
  try
    let lay ← layout (← IO.currentDir) reqPath req mount
    let inp ← readInputs req dir
    let inp ← match ← decideRoute req inp reqPath with
      | .ok any => pure { inp with anyCaller := any }
      | .error e => return ← refuse e
    let ps ← match plan req inp with
      | .ok ps => pure ps
      | .error e => return ← refuse e
    let ref := lay.ref
    -- A negative control's directory names its id: another id that maps to the same one is refused.
    if let some n := req.negative then
      let marker := lay.moduleDir / "negative.id"
      if ← marker.pathExists then
        let other ← IO.FS.readFile marker
        unless other == n.id ++ "\n" do
          return ← refuse s!"the negative control ids {(other.replace "\n" "").quote} and {n.id.quote} both map to {negativeComponent n.id}"
    -- A module the contract's proof provides must be there; the plan never writes it.
    for p in ps.filter (·.provided) do
      unless ← (lay.moduleDir / p.rel).pathExists do
        return ← refuse s!"the route boundedMemory needs its per-call premise module {lay.relDir / p.rel} ({p.module}), which the contract's proof provides: it declares {req.module}.MemPremise.mem_runs : ∀ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call), V call → Certify.Stages.MemRoute.MemRuns o call p mem"
    -- Refuse a different existing file before writing anything.
    for p in ps.filter (!·.provided) do
      let f := lay.moduleDir / p.rel
      if ← f.pathExists then
        unless (← IO.FS.readFile f) == p.text ref do
          return ← refuse s!"{lay.relDir / p.rel} exists with other content; refusing to overwrite it"
    if let some n := req.negative then discard <| writeAtomic (lay.moduleDir / "negative.id") (n.id ++ "\n")
    let mut written : Nat := 0
    for p in ps.filter (!·.provided) do
      if ← writeAtomic (lay.moduleDir / p.rel) (p.text ref) then written := written + 1
    let lib ← ensureLib req.name req.contract
    let (plan, provided) := planProbes lay.relDir ps
    let probes : List (String × Json) := [("modules", toJson (ps.map (·.module))),
      ("plan", toJson plan), ("provided", toJson provided), ("request", toJson ref), ("lakefile", toJson lib)]
    let report : LeanReport := { module := req.module, tool := "modules", probes }
    writeDocument reportPath "lean_report" (toJson report)
    emit 0 [("ok", true), ("modules", ps.size), ("written", written), ("lakefile", lib),
      ("report", reportPath.toString)]
  catch e => refuse (toString e)

/-- `certify modules REQUEST` (`runAt`) with the run mount `CERTIFY_RUN_MOUNT` names (`runMountOf`). -/
def main (args : List String) : IO UInt32 := do
  runAt (runMountOf (← IO.getEnv runMountVar)) args

end Certify.Modules
