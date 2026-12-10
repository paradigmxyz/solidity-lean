import SolidCore.Refinement.Generic.Value
import SolidCore.Refinement.Generic.StageFrom
import SolidCore.Refinement.Solar.AssembleGasLoop
import Certify.Stages.Ctx
import Certify.Frontend.Part
import Certify.Data.Stage
import Certify.Data.Documents
import Certify.SpecConnect.Footprint
import Certify.SpecConnect.SpecExport

/-!
# The caller route of a generic run: the fixed caller or every caller

Whether a run on the generic route is stated for every caller (its Lowering module's
`check_sym_stage0` and `checkValueSym_stage0`, the `CtxGas` and `AnyCaller` modules, and the
statement's every-caller conjunct) or for the fixed caller `0x2000`, decided as generic.py's
`decide_route` decided it (with `caller_route` and `ctx_route`), from the same evaluations its probe
made:

1. the check for every caller, per external function: SolidCore's erasure with `msg.sender` the
   symbolic word (`Generic.eraseFnSym`) and the symbolic run of the first lowered MIR with `CALLER`
   that word (`Generic.symTree … .allSym`) exist and agree (`Generic.Tree.agree`), at the fuels the
   Lowering module states (`fuel`, `mirFuel := 4096`);
2. a contract whose core reads `msg.sender` (its printed core names `Expr.caller`) and fails that
   check for some function gets no route at all: the run is refused, naming each function
   (`Route.blocked`);
3. otherwise every caller only when every function agrees, the constructor takes no arguments, the
   run is not the runtime-only tier, no loop is unrolled, the tier is `certified` (the published
   Expected statement the every-caller conjunct is added to), and the checker with contexts and gas
   certifies the whole final EVM IR (`ctxGas` with no skipped block, reading no environment word);
   its gas bound at the final EVM IR's fuel (`fuelOf`, as the stage proofs state it) is the
   every-caller conjunct's bound;
4. a run that would be every caller by 3 whose spec reads mappings (the footprint table of its
   `spec_export` bundle against its contract is not empty, `footprintRows`) is the fixed caller:
   each call's footprint premise names the fixed caller (`CallFootprintSep 0x2000`) and the spec
   connection proves its theorems for it, so the plan, the Lowering, the statement and the shape all
   take the fixed caller from this one decision (the statement refuses a premise with every caller).

Nothing here is trusted: every caller only makes the run state `check_sym_stage0`,
`checkValueSym_stage0`, the certificate's `check_ok` and `gas_le`, which the kernel decides.

The same decision is computed from two sources of the same data, so every consumer agrees:
`probeOfDocuments` reads the request's documents (`solc_ast`, translated as the `source` part
translates it, the stage manifest and its stages, the `interface`, the `spec_export`), which
`lake exe certify modules` evaluates in the interpreter to plan the `CtxGas` and `AnyCaller`
modules; `probeOfEnv` reads the run's built modules (the source unit, `stage0`, the final EVM IR
and the bytecode) and the same `spec_export` document, which the `lowering`, `any_caller` and
`statement` parts use. The request's `any_caller` cannot make a run every-caller: when it is
`true` and the decision is not every caller, the run is refused (`checkRequest`); `false` (what
the driver sends) leaves the decision to this module.
-/

namespace Certify.Data.CallerRoute

open Lean Certify.Schema
open SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Solidity SolidCore.Solidity.Source

/-- The first 500 characters of a verdict, as generic.py's reasons keep them. -/
def clip (s : String) : String := String.ofList (s.toList.take 500)

/-! ## The decision -/

/-- What the decision reads of the request and its documents, without evaluating anything. -/
structure Facts where
  /-- A function on the loop route (`loopErasure`, `while`): not the generic route. -/
  loops : Bool := false
  /-- A runtime loop the source check unrolls (`unrolled`): the unrolled check is the fixed caller's. -/
  unrolled : Bool := false
  /-- The tier is `certified`: the run publishes the Expected statement. -/
  spec : Bool := false
  /-- The constructor takes argument words (`constructor_widths`). -/
  ctorArgs : Bool := false
  /-- The runtime-only tier (every source feature only creation reaches, no immutables). -/
  runtime : Bool := false
  deriving Repr, Inhabited

/-- Whether a run is the runtime-only tier, as the Lowering module decides it: no constructor
arguments, some source feature, every one only creation reaches, and no immutables. -/
def runtimeTier (req : CertifyRequest) (iface : Option Doc.Interface) (sourceFacts : Option Doc.SourceFacts) :
    Bool :=
  let features := Doc.SourceFacts.featuresOf sourceFacts
  let immutables := (iface.map (·.immutables)).getD #[]
  req.constructorWidths.isEmpty && !features.isEmpty && immutables.isEmpty &&
    features.all (·.creation_only)

/-- The facts of a request with its `interface` and `source_facts` documents. -/
def factsOf (req : CertifyRequest) (iface : Option Doc.Interface) (sourceFacts : Option Doc.SourceFacts) : Facts :=
  { loops := req.routes.any fun r => match r.route with
      | .loopErasure _ | .while _ => true
      | _ => false
    unrolled := req.routes.any fun r => match r.route with | .unrolled .. => true | _ => false
    spec := req.tier == .certified
    ctorArgs := !req.constructorWidths.isEmpty
    runtime := runtimeTier req iface sourceFacts }

/-- Whether the decision can be every caller at all, before any evaluation: the generic route, no
constructor arguments, not the runtime-only tier, no unrolled loop, tier `certified`. -/
def Facts.mayBeAny (f : Facts) : Bool :=
  !f.loops && !f.ctorArgs && !f.runtime && !f.unrolled && f.spec

/-- The caller route. -/
inductive Route where
  /-- Every caller, with the checker with contexts' gas bound. -/
  | any (gas : Nat)
  /-- The fixed caller `0x2000`, and why. -/
  | fixed (why : String)
  /-- No route: the contract reads `msg.sender` and the check for every caller refuses these
  functions (signature, verdict). -/
  | blocked (refused : List (String × String))
  deriving Repr, Inhabited, BEq

def Route.isAny : Route → Bool
  | .any _ => true
  | _ => false

/-- The gas bound of every caller, when it is the route. -/
def Route.gas? : Route → Option Nat
  | .any g => some g
  | _ => none

/-- The route's line, as generic.py logged it. -/
def Route.note : Route → String
  | .any g => s!"caller route: any (gas bound of the checker with contexts: {g})"
  | .fixed why => s!"caller route: the fixed caller 0x2000 ({why})"
  | .blocked _ => "caller route: BLOCKED (msg.sender)"

/-- The refusal of a blocked route, one clause per function, as generic.py's reasons word it. -/
def Route.blockedWhy : Route → Option String
  | .blocked fs => some ("; ".intercalate (fs.map fun (sig, v) =>
      s!"msg.sender: {sig}: the generic check for every caller refuses it ({clip (if v.isEmpty then "no verdict" else v)}); " ++
      "a contract that reads msg.sender needs the check for every caller"))
  | _ => none

/-- The route's fields in the report: `caller`, `gas` or `refused`, and `note`. -/
def Route.fields (r : Route) : List (String × Json) :=
  let base : List (String × Json) := match r with
    | .any g => [("caller", Json.str "any"), ("gas", toJson g)]
    | .fixed _ => [("caller", Json.str "0x2000")]
    | .blocked fs => [("caller", Json.str "blocked"),
        ("refused", Json.arr (fs.toArray.map fun (s, v) => Json.mkObj [("function", Json.str s), ("verdict", Json.str (clip v))]))]
  base ++ [("note", Json.str r.note)]

instance : ToJson Route where
  toJson r := Json.mkObj r.fields

/-- Why a spec over mappings is the fixed caller's. -/
def mappingsWhy : String :=
  "a spec over mappings: each call's footprint premise names the fixed caller, and the spec " ++
    "connection proves its theorems for it"

/-- generic.py's `decide_route` (with `caller_route`): `sym` the check for every caller per function
(signature, verdict; `agree` when it holds), `readsSender` whether the core reads `msg.sender`, `ctx`
the checker with contexts' gas bound or why it cannot certify the final EVM IR, `mappings` whether
the spec reads mappings (`footprintRows` is not empty). `sym` is forced only when the decision reads
it, and `mappings` and `ctx` only for a run that would otherwise be every caller. -/
def decide (f : Facts) (readsSender : Bool) (sym : Unit → List (String × String))
    (mappings : Unit → Bool) (ctx : Unit → Except String Nat) : Route := Id.run do
  if f.loops then return .fixed "a loop function: the loop route states the fixed caller's calls"
  let syms := if readsSender || (!f.ctorArgs && !f.runtime) then sym () else []
  let agree := !syms.isEmpty && syms.all (·.2 == "agree")
  if readsSender && !agree then
    return .blocked (syms.filter (·.2 != "agree"))
  if f.ctorArgs then return .fixed "constructor arguments are stated on the fixed caller"
  if f.runtime then
    return .fixed ("runtime-only tier: the constructor is neither run nor certified; SolidCore's " ++
      "runtime dispatcher, Generic.Loop.solidCoreRuntime, runs calls from it, from any storage; " ++
      "deployment outside the statement")
  if !agree then return .fixed "the check for every caller refuses it"
  if f.unrolled then return .fixed "unrolled loops: the unrolled source check is stated for the fixed caller"
  if !f.spec then return .fixed "no specification, so no published Expected statement to add it to"
  if mappings () then return .fixed mappingsWhy
  match ctx () with
  | .ok g => return .any g
  | .error why => return .fixed why

/-! ## The evaluations -/

/-- One external function of the run: its signature, selector and argument count. -/
structure Fn where
  sig : String
  sel : Nat
  arity : Nat
  deriving Repr, Inhabited

/-- What the decision evaluates: the run's source unit and contract, its first lowered MIR, its
external functions, its final EVM IR (the last program stage) and runtime code, and the erasure's
fuel. The final EVM IR is read only for a run that may be every caller. -/
structure Probe where
  unit : SourceUnit
  contract : String
  stage0 : SolarTV.MIR.Lowered.Module
  fns : List Fn
  final : Option SolarTV.EVM.Program.Program := none
  code : Array Nat := #[]
  /-- Whether the program stages start at the first lowered MIR (`stage0`). -/
  fromStage0 : Bool := true
  fuel : Nat := 4096
  /-- The bundle of the request's `spec_export` for the contract, when it names one. -/
  bundle : Option SolidCore.Spec.Bundle := none

/-- The interpreter fuel of the symbolic run of the first lowered MIR (the Lowering's `mirFuel`). -/
def mirFuel : Nat := 4096

def pretty1 {α} [Repr α] (a : α) : String := ((repr a).pretty 100000000).replace "\n" " "

/-- The probe's verdict of the check for every caller on one function: `agree`, or why not. -/
def symVerdict (core : Contract) (m : SolarTV.MIR.Lowered.Module) (fuel : Nat) (f : Fn) : String :=
  match core.findFunctionBySelector? f.sel with
  | none => "no source function"
  | some fn =>
    match Generic.eraseFnSym (Generic.envOf core) fuel fn, Generic.symTree m f.sel f.arity mirFuel .allSym with
    | none, _ => "source tree undefined (erasure)" ++ (match Generic.widthsOfT fn.params fn.paramAbiCleanups with
      | none => ": a parameter is not a word"
      | some _ => if fn.returns.all Generic.wordBinding then "" else ": a result is not a word")
    | _, none => "MIR symbolic run undefined"
    | some a, some b =>
      if Generic.Tree.agree a b then "agree"
      else "trees differ: source " ++ pretty1 a.canon ++ " MIR " ++ pretty1 b.canon

/-- Whether `c` may be part of a Python identifier (`\w`) or is a dot. -/
private def wordOrDot (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

/-- Whether a printed core names `msg.sender`: generic.py's `SENDER_ATOM`,
`(?<![\w.])(?:SolidCore\.Solidity\.Source\.)?Expr\.caller\b`. -/
def namesSender (core : String) : Bool := Id.run do
  let parts := core.splitOn "Expr.caller"
  let qual := "SolidCore.Solidity.Source."
  for k in [1:parts.length] do
    let before := parts[k - 1]!
    let after := parts[k]!
    let endsWord := match after.toList.head? with
      | some c => !(c.isAlphanum || c == '_')
      | none => true
    let pre := String.ofList (before.toList.take (before.length - qual.length))
    let startsOk := (match before.toList.getLast? with
        | some c => !wordOrDot c
        | none => true) ||
      (before.endsWith qual && match pre.toList.getLast? with
        | some c => !wordOrDot c
        | none => true)
    if endsWord && startsOk then return true
  return false

/-- The checker with contexts and gas on the final EVM IR, as generic.py's `ctx_route`: its gas
bound (`AssembleLoop.gasBoundL` of the certificate at the final EVM IR's fuel), or why it cannot
certify the whole program. -/
def ctxRoute (p : Probe) : Except String Nat := do
  unless p.fromStage0 do throw "the backend composition does not start at stage0"
  let some final := p.final | throw "the final EVM IR was not read"
  let c ← match Certify.Stages.ctxGas final p.code [] with
    | .ok c => pure c
    | .error e => throw s!"the checker with contexts and gas: {e.message}"
  if c.reads then
    throw "the final EVM IR reads environment words the checker with contexts does not bind to the caller"
  let cert : SolidCore.Refinement.Solar.Assemble.Cert :=
    { offsets := c.offsets, needs := [], top := c.top.getD (2 ^ 140), turned := c.turned, costs := c.costs,
      rets := c.rets, env := c.env, reads := c.reads }
  let n := Certify.Stages.fuelOf (Certify.Stages.evmBlocks final) (Certify.Stages.evmCalls final) 0
  return SolidCore.Refinement.Solar.AssembleLoop.gasBoundL cert n

/-- The footprint table of the probe's spec against its contract `c`: what the statement states as
each call's footprint premise (`Certify.SpecConnect.footprintTableOf` on the Lowering's contract and
fuel and the run's bundle, which the `spec` part defines from the same document), with no spec slots
(`requestSpecSlots`, below); empty without a bundle or when no function of the spec reads mappings. -/
def footprintRows (c : TypeCheck.CheckedContract) (p : Probe) : List SolidCore.Spec.FootprintRow :=
  match p.bundle with
  | none => []
  | some b => match Certify.SpecConnect.footprintTableOf (.ok c) p.fuel b ([], []) with
    | .ok t => t
    | .error _ => []

/-- The request's spec connection reads no spec slots, so neither does `footprintRows`: if it ever
does, the statement's table reads them and this decision must read them too. -/
example : Certify.SpecConnect.requestSpecSlots = false := rfl

/-- The decision on a probe, with the verdicts of the check for every caller when it was evaluated. -/
def routeOf (f : Facts) (p : Probe) : Except String (Route × List (String × String)) := do
  let c ← match TypeCheck.CheckedInput.contract p.unit p.contract with
    | .ok c => pure c
    | .error _ => throw "SolidCore does not type-check the contract"
  let core := c.core
  let syms : Thunk (List (String × String)) := Thunk.mk fun _ =>
    p.fns.map fun fn => (fn.sig, symVerdict core p.stage0 p.fuel fn)
  let reads := namesSender (pretty1 core)
  let r := decide f reads (fun _ => syms.get) (fun _ => !(footprintRows c p).isEmpty) (fun _ => ctxRoute p)
  let evaluated := !f.loops && (reads || (!f.ctorArgs && !f.runtime))
  return (r, if evaluated then syms.get else [])

/-- A route with its verdicts, as the report's JSON. -/
def routeJson (r : Route) (syms : List (String × String)) : Json :=
  Json.mkObj (r.fields ++ [("sym", Json.mkObj (syms.map fun (s, v) => (s, Json.str (clip v))))])

/-! ## Reading the inputs -/

/-- The interface's external functions, in signature order (the Lowering's `fn<k>` order). -/
def fnsOfInterface (iface : Doc.Interface) : List Fn :=
  let out := iface.functions.map fun f => ({ sig := f.signature, sel := f.selector, arity := f.inputs.size } : Fn)
  (out.qsort (·.sig < ·.sig)).toList

/-- The erasure's fuel: the Lowering's (`2 ^ 256 + 64` for a constructor with arguments and loops). -/
def fuelOfFacts (req : CertifyRequest) (sourceFacts : Option Doc.SourceFacts) : Nat :=
  if !req.constructorWidths.isEmpty && (Doc.SourceFacts.loopsOf sourceFacts).any (·.creation_only)
  then 2 ^ 256 + 64 else 4096

/-- The source unit of a translation. -/
def unitOfTranslation (t : Certify.Frontend.Translation) : Except String SourceUnit := do
  let items ← t.items.mapM fun
    | .contract i => match t.contracts[i]? with
      | some d => .ok (SourceItem.contract d)
      | none => .error s!"solc_ast: no contract {i} in the translation"
    | .item s => .ok s
  return ⟨items⟩

/-- The program stages of a stage manifest (without the bytecode), in its order. -/
def programEntries (m : Certify.Data.StageManifest) : List Certify.Data.StageEntry :=
  m.stages.filter (·.kind != "bytecode")

/-- The facts of a request from its documents. -/
def factsOfDocuments (req : CertifyRequest) (dir : System.FilePath) : IO Facts := do
  return factsOf req (← Doc.read? Doc.Interface req dir "interface") (← Doc.read? Doc.SourceFacts req dir "source_facts")

/-- The bundle of the contract `contract` in a `spec_export` document, when the request names one
(`SpecExportJ.contract`, as the `spec` part reads it). -/
def bundleOf (contract : String) : Option Certify.SpecConnect.SpecJson.SpecExportJ →
    Except String (Option SolidCore.Spec.Bundle)
  | none => .ok none
  | some e => return some (← e.contract contract).bundle

/-- The probe from the request's documents, each read after its SHA-256 checks: the stage
manifest's first and last program stages (`Certify.Data.readStage`: each the stage its manifest row
lists, of the manifest's contract) and its bytecode, the `interface`, the source unit `unit` gives
(run once the stages are read), and the `spec_export`'s bundle of the contract. -/
def probeOfDocumentsWith (req : CertifyRequest) (dir : System.FilePath) (unit : IO SourceUnit) : IO Probe := do
  let need (α : Type) [FromJson α] [AboutContract α] (kind : String) : IO α := do
    match ← Doc.read? α req dir kind with
    | some j => pure j
    | none => throw <| IO.userError s!"the request names no {kind} document"
  let iface ← need Doc.Interface "interface"
  let facts ← Doc.read? Doc.SourceFacts req dir "source_facts"
  let m ← need Certify.Data.StageManifest "stage_manifest"
  let some mref := req.documents.find? (·.kind == "stage_manifest")
    | throw <| IO.userError "the request names no stage_manifest document"
  let mdir := (dir / mref.path).parent.getD dir
  let progs := programEntries m
  let some first := progs.head? | throw <| IO.userError "the stage manifest names no program stage"
  let some last := progs.getLast? | throw <| IO.userError "the stage manifest names no program stage"
  -- Each stage through the validated reader: its digest, its whole document, and that it is the
  -- manifest row's stage (kind, index, pass) of the manifest's contract, before any route is
  -- chosen from it.
  let stage (e : Certify.Data.StageEntry) : IO Certify.Data.StageProgram := do
    return (← Certify.Data.readStage m mdir e).stage.program
  let stage0 ← match ← stage first with
    | .mir p => pure p
    | _ => throw <| IO.userError s!"the first program stage {first.file} is not lowered MIR"
  let final ← match ← stage last with
    | .sched p | .evm p => pure p
    | .mir _ => throw <| IO.userError s!"the last program stage {last.file} is not EVM IR"
  let bytes ← IO.ofExcept (Certify.Data.bytesOfHex m.bytecode.hex)
  let code := (bytes.toList.map (·.toNat)).take m.bytecode.codeEnd
  let unit ← unit
  let spec ← Doc.read? Certify.SpecConnect.SpecJson.SpecExportJ req dir "spec_export"
  let bundle ← IO.ofExcept ((bundleOf req.contract spec).mapError IO.userError)
  return { unit, contract := req.contract, stage0, fns := fnsOfInterface iface,
           final := some final, code := code.toArray, fromStage0 := first.definition == "stage0",
           fuel := fuelOfFacts req facts, bundle }

/-- The probe from the request's documents (`probeOfDocumentsWith`), the `solc_ast` read first and
its source unit translated as the `source` part translates it, once the stages are read. -/
def probeOfDocuments (req : CertifyRequest) (dir : System.FilePath) : IO Probe := do
  let some ast ← Doc.read? Certify.Frontend.Closure.SolcAstDoc req dir "solc_ast"
    | throw <| IO.userError "the request names no solc_ast document"
  probeOfDocumentsWith req dir do
    -- The source part's own translation (`Certify.Frontend.translateRequest`).
    let t ← match ← Certify.Frontend.translateRequest dir req ast s!"{req.module}.Src" with
      | .ok t => pure t
      | .error r => throw <| IO.userError s!"solc_ast: {r.message}"
    IO.ofExcept (unitOfTranslation t)

/-- The route of the request `req` in `dir` from its documents, with the probe `probe` reads, as
`routeOfRequest` gives it: the probe is read only for a run that may be every caller. -/
def routeOfDocuments (req : CertifyRequest) (dir : System.FilePath) (probe : IO Probe) : IO Json := do
  let f ← factsOfDocuments req dir
  unless f.mayBeAny do
    return toJson (Route.fixed "the run cannot be every caller: loop route, constructor arguments, runtime-only tier, unrolled loops or no specification")
  match routeOf f (← probe) with
  | .ok (r, syms) => return routeJson r syms
  | .error e => return Json.mkObj [("error", Json.str e)]

/-- The route of the request at `path` from its documents, as JSON (`{caller, gas?, note, sym}`, or
`{error}`): what `lake exe certify modules` evaluates in the interpreter. The check for every caller
and the checker with contexts are evaluated only for a run that may be every caller
(`Facts.mayBeAny`); the others take the fixed caller here, and a contract among them that reads
`msg.sender` and fails the check is refused by its Lowering module. -/
def routeOfRequest (path : String) : IO Json := do
  try
    let (req, dir) ← readRequest path
    routeOfDocuments req dir (probeOfDocuments req dir)
  catch e => return Json.mkObj [("error", Json.str (toString e))]

/-! ## In a part -/

open Lean Elab Command

unsafe def evalConstUnsafe (α : Type) (n : Lean.Name) : CommandElabM α := do
  match (← getEnv).evalConst α (← getOptions) n with
  | .ok v => return v
  | .error e => throwError "caller route: cannot evaluate {n}: {e}"

/-- The value of a constant of the environment. -/
@[implemented_by evalConstUnsafe]
opaque evalConst (α : Type) (n : Lean.Name) : CommandElabM α

/-- The facts of the part's request. -/
def factsOfPart : PartM Facts := do
  let req := (← read).req
  return factsOf req (← PartM.document? Doc.Interface "interface") (← PartM.document? Doc.SourceFacts "source_facts")

/-- The probe from the run's built modules: the source unit (`<module>.Src.importedSourceUnit`),
the export's `stage0` and, for a run that may be every caller, its last program stage and its
`bytecode`, named by the request's stage manifest, and the `spec_export`'s bundle of the contract
(the document the `spec` part defines the run's bundle from); the `interface`'s functions. -/
def probeOfEnv (f : Facts) : PartM Probe := do
  let req := (← read).req
  let some iface ← PartM.document? Doc.Interface "interface"
    | throwError "caller route: the request names no interface document"
  let facts ← PartM.document? Doc.SourceFacts "source_facts"
  let some m ← PartM.document? Certify.Data.StageManifest "stage_manifest"
    | throwError "caller route: the request names no stage_manifest document"
  let gen ← match Certify.Data.parseDotted m.ns with
    | .ok n => pure n
    | .error e => throwError "caller route: {e}"
  let progs := programEntries m
  let some first := progs.head? | throwError "caller route: the stage manifest names no program stage"
  let some last := progs.getLast? | throwError "caller route: the stage manifest names no program stage"
  let env ← getEnv
  let unitN := req.module.toName ++ `Src ++ `importedSourceUnit
  let finalN := gen ++ Lean.Name.mkSimple last.definition
  let codeN := gen ++ `bytecode
  let need := [unitN, gen ++ Lean.Name.mkSimple first.definition] ++ (if f.mayBeAny then [finalN, codeN] else [])
  for n in need do
    unless env.contains n do
      throwError "caller route: {n} is not in the environment (import the run's Source, its first and final stages and its Bytecode)"
  let unit ← evalConst SourceUnit unitN
  let stage0 ← evalConst SolarTV.MIR.Lowered.Module (gen ++ Lean.Name.mkSimple first.definition)
  let (final, code) ← if f.mayBeAny then do
      let p ← evalConst SolarTV.EVM.Program.Program finalN
      let c ← evalConst (List Nat) codeN
      pure (some p, c.toArray)
    else pure (none, #[])
  let bundle ← if f.mayBeAny then
      match bundleOf req.contract (← PartM.document? Certify.SpecConnect.SpecJson.SpecExportJ "spec_export") with
      | .ok b => pure b
      | .error e => throwError "caller route: {e}"
    else pure none
  let fns := fnsOfInterface iface
  return { unit, contract := req.contract, stage0, fns, final, code,
           fromStage0 := first.definition == "stage0", fuel := fuelOfFacts req facts, bundle }

/-- The run's route in a part, from its built modules, recorded as the part's probe `caller_route`. -/
def routeOfPart : PartM Route := do
  let f ← factsOfPart
  if f.loops then
    let r := Route.fixed "a loop function: the loop route states the fixed caller's calls"
    PartM.probe "caller_route" (toJson r)
    return r
  match routeOf f (← probeOfEnv f) with
  | .ok (r, syms) =>
    PartM.probe "caller_route" (routeJson r syms)
    return r
  | .error e => throwError "caller route: {e}"

/-- The request's `any_caller` against the decision: it cannot ask for every caller the decision does
not give, so it never makes a run every-caller. -/
def checkRequest (req : CertifyRequest) (r : Route) : Except String Unit :=
  if req.anyCaller && !r.isAny then
    .error s!"the request asks for every caller (any_caller), which the decision does not give: {r.note}"
  else .ok ()

end Certify.Data.CallerRoute
