import Certify.Statement.Basic
import Certify.Command
import Certify.Data.CallerRoute
import Certify.Data.Witness
import Certify.Data.Documents
import Certify.SpecConnect.Footprint

/-!
# The statement's input, from the request

The published statement of a run is derived here from the run's `certify_request` and the documents it
names, with the naming conventions of a run's modules, and from the declarations of the modules the
statement imports (the Lowering module's functions, checks and storage, the export's bundle); no
statement term is read as text from the driver. What each input is:

* the contract, fuel, functions and storage: the run's Lowering module, `<module>.Lowering`
  (`contract?`, `fuel`, `fns`, `fn<k>`, `storageLit`, or `storageOf` on the constructor's argument words
  when the request has `constructor_widths`; no `storageLit` is the runtime tier); on the call route
  (tier `open_functional`) the statement input `<module>.CallSpec`;
* the tier: the request's (`compiled`, `certified`: the export's spec, read by `bundlePost` and
  `bundleAllowed`, the driver-fixed `Generic.Expected`; `open_functional`);
* the caller route: `Certify.Data.CallerRoute`'s decision (generic.py's `decide_route`) on the
  run's Source, `stage0`, final EVM IR and bytecode, not the request's `any_caller`, which can only
  ask for what the decision gives; the decision itself takes the fixed caller for a spec whose
  functions read mappings (the footprint premise below names the fixed caller), so a footprint premise
  with every caller is refused as the two disagreeing;
* the gas bound: the `asm_cert` document of the loop checker (route `loop` or `known`) or of the
  checker with known contexts (route `knownContexts`), the main one as the Shape part selects it, its
  `gas_bound`; the routes `runContexts` and `boundedMemory` state no gas bound the statement could
  take, and are refused (`mainGasBound`); for every caller also the bound of the checker with contexts: the `gas_bound` of the
  request's `asm_cert` of route `contexts` when it names one, else the decision's;
* the signatures: the `interface` document, matched to the Lowering's functions by selector; the
  constructor's parameter names and types: its `constructor`;
* the non-vacuity witness: `Certify.Data.Witness`'s decision on the run's source (generic.py's
  `spec_witness` and `synth_witness`), the same as the Shape part's, which the request's
  `succeeds_witness` can only confirm;
* loops the source check unrolls (the Lowering's check is `Generic.checkL`): the `source_facts`
  document's runtime loops, each with its line and trip count;
* the runtime tier's reasons that creation is outside it: the `source_facts` features only creation
  reaches (`feature (line N): detail`, as the driver's front end words them);
* the runtime bytes: the `stage_manifest`'s bytecode, and the export's namespace: its `namespace`;
* for the certified tier, each call's footprint premise (`Shape.premise`): the footprint table of the
  Lowering's contract against the export (Certify/SpecConnect/Footprint.lean), the caller the
  fixed-caller route's, the key positions the export's address parameters, the slots the spec
  connection's own (`fnSlots`); none when no function reads a mapping. The driver writes no premise.

The result is the run's `Config`, whose shape the statement modes of `Certify.Statement.Plain` read; its
terms are this module's own, built from the names above, and its `excluded` list (the record's) is
written here, as generic.py and call_route.py wrote it.
-/

namespace Certify.Statement

open Lean Elab Command Meta Certify Certify.Schema

/-! ## Reading the request's documents -/

/-- The one document of kind `kind`, decoded once into `α` (its digest and its whole form checked
when it is read). -/
def documentOne (α : Type) [FromJson α] [AboutContract α] (kind : String) : PartM α := do
  match ← PartM.documents α kind with
  | #[d] => return d
  | #[] => refuse s!"the request names no {kind} document"
  | _ => refuse s!"the request names several {kind} documents"

/-- A non-negative interchange integer as a natural number. -/
def bigNat? (i : BigInt) : Option Nat := if i.val ≥ 0 then some i.val.toNat else none

/-- The `gas_bound` of the `asm_cert` document of `docs` (the request's) whose route is one of `routes`;
`none` when the request names no such certificate. -/
def asmGasBound? (docs : Array Certify.Stages.AsmCertJ) (routes : List String) : PartM (Option Nat) := do
  -- The documents are the request's, read once by the caller (`PartM.asmCerts`); the bound is that
  -- value's.
  match docs.filter (routes.contains ·.route) with
  | #[] => return none
  | #[d] =>
    match d.gas_bound.bind (·.toNat?) with
    | some n => return some n
    | none => refuse s!"asm_cert ({routes}): no gas_bound (the statement's gas bound is the certificate's)"
  | _ => refuse s!"the request names several asm_cert documents of route {routes}"

/-- The routes of a request's main `asm_cert`, the one the Shape part composes or refuses
(`Certify.Shape.readAsmCert`): every route but the every-caller run's `contexts` and `recursive`. -/
def mainAsmRoutes : List String := ["loop", "known", "knownContexts", "runContexts", "boundedMemory"]

/-- The statement's gas bound: the `gas_bound` of the request's main `asm_cert`, selected as the Shape
part selects it, of the route `loop`, `known` or `knownContexts` (whose checkers' forward theorems run
every call from one bound, `gasBoundL` at the final EVM IR's fuel, which the certificate's bound is at
least). The routes `runContexts` (no gas bound) and `boundedMemory` (each call's own gas, under a
per-call premise) give no bound for every valid call, and are refused rather than given one. -/
def mainGasBound (docs : Array Certify.Stages.AsmCertJ) : PartM Nat := do
  -- The documents are the request's, read once by the caller (`PartM.asmCerts`).
  match docs.filter (mainAsmRoutes.contains ·.route) with
  | #[] => refuse "the request names no asm_cert of the loop checker (route loop, known or knownContexts)"
  | #[d] =>
    if d.route == "runContexts" then
      refuse "asm_cert: the route runContexts states no gas bound (AssembleCtx.checkX proves none): the statement's gas bound has no source"
    if d.route == "boundedMemory" then
      refuse "asm_cert: the route boundedMemory states no gas bound (each call's gas is its own, Verify.Gas.Mem.callGasM, under a per-call premise): the statement's gas bound for every valid call has no source"
    match d.gas_bound.bind (·.toNat?) with
    | some n => return n
    | none => refuse s!"asm_cert ({d.route}): no gas_bound (the statement's gas bound is the certificate's)"
  | _ => refuse "the request names several asm_cert documents of the loop checker"

/-! ## The modules the statement imports -/

unsafe def evalNatUnsafe (t : Term) : CommandElabM Nat :=
  liftTermElabM <| Term.evalTerm Nat (mkConst ``Nat) t

@[implemented_by evalNatUnsafe]
opaque evalNat (t : Term) : CommandElabM Nat

/-- The Lowering's functions in order: `fn<k>` with its selector and argument count. -/
def loweringFns (L : Name) : CommandElabM (Array (Name × Nat × Nat)) := do
  let env ← getEnv
  let mut out := #[]
  let mut k := 0
  while env.contains (L ++ Name.mkSimple s!"fn{k}") do
    let n := L ++ Name.mkSimple s!"fn{k}"
    let sel ← evalNat (← `(($(mkIdent n)).sel))
    let ar ← evalNat (← `(($(mkIdent n)).params.length))
    out := out.push (n, sel, ar)
    k := k + 1
  return out

/-- The head constant of a declaration's statement (of `c ... = true`, `c`'s), under its binders. -/
def headOfDecl (n : Name) : CommandElabM Name := do
  let some ci := (← getEnv).find? n | return .anonymous
  liftTermElabM <| forallTelescope ci.type fun _ b => do
    let b ← whnfR b
    let b := match b.consumeMData.eq? with | some (_, l, _) => l | none => b
    return b.getAppFn.constName?.getD .anonymous

/-- The natural numbers of a list literal (`[0, 0]`), or none. -/
partial def natListLit? (e : Expr) : Option (List Nat) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then do
    let h ← natLit (e.getArg! 1)
    let t ← natListLit? (e.getArg! 2)
    return h :: t
  else none
where
  natLit (e : Expr) : Option Nat :=
    match e.consumeMData with
    | .lit (.natVal n) => some n
    | e => if e.isAppOfArity ``OfNat.ofNat 3 then natLit (e.getArg! 1) else none

/-- The constructor's argument words on which SolidCore's constructor returns, as the Lowering
module states them (`ctorReturns_witness : Generic.CtorReturns fuel contract? ws`); none when it has
no such theorem (the constructor does not branch to a revert). -/
def loweringCtorWitness? (L : Name) : CommandElabM (Option (List Nat)) := do
  let some ci := (← getEnv).find? (L ++ `ctorReturns_witness) | return none
  match natListLit? ci.type.getAppArgs.back! with
  | some ws => return some ws
  | none => refuse s!"{L}.ctorReturns_witness: its argument words are not a list of literals"

/-! ## The record's exclusions, as generic.py and call_route.py wrote them -/

def callsFixed : String :=
  "calls: one frame, caller 0x2000, contract at 0x1000, the block and transaction of " ++
  "Target.message; no external calls, GAS reads or return data in the code (the loop " ++
  "checker's fragment)"

def callsAny : String :=
  "calls: one frame; the equivalence, the non-payable revert and the specification hold from " ++
  "every caller below 2^160 other than the contract (ctx.Ok), with the contract address and " ++
  "the block and transaction fixed; no external calls, GAS reads or return data in the code " ++
  "(the loop checker's fragment)"

def callersAny (anyGas : Nat) : String :=
  "callers: from every caller below 2^160 other than the contract, at the gas bound of the " ++
  s!"checker with contexts ({anyGas}): the exact bytecode runs as the source, a call with " ++
  "a value other than 0 reverts with empty output, no logs and unchanged storage, and every " ++
  "result meets the exported specification's allowed statuses and postcondition read in " ++
  "that caller's context (partial correctness); the Expected conjunct keeps the fixed frame"

def callRouteExcluded : List String := [
  "resources: no gas bound (a callee may spend any gas it is forwarded)",
  "runs at a gas of 2 ^ 256 or more: OpenFunctional and CallEnvOk quantify over gas below 2 ^ 256",
  "the callee's answer: a returned word matches the source on some admitted world's answer " ++
    "(CallWorldOk), not necessarily the answer this environment's actual callee gives " ++
    "(Shapes.OpenFunctional.equiv is existential in the world)",
  "calls whose target argument is the contract itself, or whose low 160 bits are an address " ++
    "of EthLib's Fusaka precompile set, 0x01-0x11 and 0x100 (Generic.CValid)",
  "environments in which, in a successful valid run at a gas below 2 ^ 256, a frame of the code at a STATICCALL byte " ++
    "whose run goes on to the run's final frame (reached from the start or not) targets an " ++
    "address of SolidCore's precompile set 0x01-0x0a other than ECRECOVER at address 1 with no " ++
    "delegation there and at least 3000 gas passed on (CallEnvOk); " ++
    "CallEnvOk asks nothing of the code at a target outside 0x01-0x0a, which may be empty or a " ++
    "delegation; for ECRECOVER (address 1) it asks that the code there, if any, is no delegation"]

/-- A constructor parameter: its name, ABI type and width in bits. -/
structure CtorParam where
  name : String
  abiType : String
  width : Nat

/-- What the exclusions of a generic run read. -/
structure Facts where
  sigs : List String
  ctor : Option (Array CtorParam) := none
  ctorWitness : Option (List Nat) := none
  /-- Each unrolled loop: its function, where it is (`line N`) and its trip count. -/
  unrolled : List (String × String × Nat) := []
  runtimeWhy : Option (List String) := none
  spec : Bool := false
  succeedsWitness : Option String := none
  anyGas : Option Nat := none
  /-- Each call's footprint premise, when the spec's functions read mappings. -/
  premise : Option String := none

def ctorArgVars (n : Nat) : List String := (List.range n).map (s!"A{·}")

/-- generic.py's `shape_json` exclusions. -/
def genericExcluded (f : Facts) : List String := Id.run do
  let sigs := ", ".intercalate f.sigs
  let mut ex : Array String := #[
    "deployment: the init code is not covered; the statement is about the runtime bytecode from any storage that holds the slots the constructor writes, as SolidCore's constructor run with no arguments leaves them",
    "source model trusted: SolidCore's checked contract (the solc AST through scripts/solc_ast_to_lean_source.py and the type checker) is the meaning of the source (frontend trust boundary)",
    callsFixed,
    "gas: the bound is the loop checker's (22100 per item times the final EVM IR's block fuel, plus memory), coarse; below it the bytecode may fail without effects, which equivalence admits",
    s!"valid calls: {sigs} ABI-encoded with clean argument words, any value below 2^256 (no function is payable: the value reverts on both sides), any storage covering the constructor's slots; other call data is outside the statement; payable functions not exercised"]
  unless f.unrolled.isEmpty do
    ex := ex.push ("loops: every runtime loop runs a number of iterations its own words fix (" ++
      ", ".intercalate (f.unrolled.map fun (fn, w, k) => s!"{fn} at {w}: {k}") ++
      "); the source check unrolls each (Loop.eraseLoopCall) and the gas bound is the loop " ++
      "checker's at the final EVM IR's fixed fuel; loops of any other count stay on the loop route")
  if let some why := f.runtimeWhy then
    ex := ex.set! 0 ("deployment: runtime-only tier, the init code and the constructor are neither run nor certified: the statement " ++
      "is about the runtime bytecode from any storage, against SolidCore's dispatcher on the " ++
      "runtime code alone (Generic.Loop.solidCoreRuntime), with no constructor run; it says " ++
      "nothing about what the constructor writes. Creation is outside it because: " ++ "; ".intercalate why)
    ex := ex.set! (ex.size - 1) (s!"valid calls: {sigs} ABI-encoded on any argument words, any value below 2^256 (no " ++
      "function is payable: the value reverts on both sides), from any storage; other call data " ++
      "is outside the statement")
  if let some ps := f.ctor then
    let vars := ctorArgVars ps.size
    if let some w := f.ctorWitness then
      ex := #[ex[0]!] ++ #[("creations that revert: the statement covers the argument lists on which SolidCore's " ++
        s!"constructor returns (CtorReturns, a premise; the witness {w} is one); on the others the source deploys nothing")] ++
        ex.extract 1 ex.size
    ex := ex.set! 0 ("deployment: the init code is not covered; the statement is about the runtime bytecode, " ++
      "for every constructor argument list (" ++
      ", ".intercalate ((vars.zip ps.toList).map fun (v, p) => s!"{v} for {p.name} : {p.abiType}, below 2^{p.width}") ++
      "), against SolidCore's contract deployed by its constructor on those words " ++
      "(solidCoreFromArgs), from any storage that holds the slots that constructor writes")
    ex := ex.set! (ex.size - 1) ((ex[ex.size - 1]!).replace "the constructor's slots" "the slots the constructor writes on the arguments")
  if f.spec then
    ex := ex.push "spec: solar-verify's export of the source's NatSpec, with its succeeds-if conditions; events are covered by equivalence"
    if let some w := f.succeedsWitness then
      ex := ex.push ("spec without succeeds-if conditions: the statement's allowed statuses and postcondition " ++
        "are the export's, each with the driver's witness clause (tools/certify/succeeds_witness.py): " ++
        s!"{w} on zero words with no value, from the constructor's slots " ++
        "written with 0, from a pre-state meeting its precondition, succeeds; no other call is " ++
        "required to succeed")
  if let some g := f.anyGas then
    ex := (ex.map fun e => if e == callsFixed then callsAny else e).push (callersAny g)
  if let some p := f.premise then
    ex := ex.push ("hashes: the allowed statuses and the postcondition are stated on the valid calls whose " ++
      "keccak256 footprint is separated, keccak256 injective with images at least 2^128 on the " ++
      s!"preimages of the mapping slots the call reads and writes for its keys ({p}, a premise of " ++
      "each call, in the statement); the translation on every valid call")
  return ex.toList

/-! ## The run's shape -/

/-- The last component of `Contract.f`. -/
def shortName (s : String) : String := (s.splitOn ".").getLast!

/-- The run's `Config` for the statement commands, from the request (see the module's
documentation). -/
def configOfRequest : PartM Config := do
  let req := (← read).req
  let name := req.name
  let contract := req.contract
  let root := req.module
  -- The root of the run's module names: the run's name, or a negative control's own.
  let mroot := req.moduleRoot
  let modules := if mroot == name then none else some mroot
  unless root == s!"Certified.{name}" do
    refuse s!"the request's module {root} is not Certified.{name} (the run's modules are named for the run)"
  let man ← documentOne Certify.Data.StageManifest "stage_manifest"
  let exportNs := man.ns
  let hex := man.bytecode.hex
  let srcAst : SourceAstShape := { file := s!"Certified/{name}/Source.lean", «namespace» := s!"{root}.Src",
                                   contract := contract }
  if req.tier == .openFunctional then
    let ns := s!"{root}.CallSpec"
    let shape : Shape := {
      kind := "open_functional", contract := s!"{ns}.contract?", fuel := s!"{ns}.fuel",
      valid := s!"SolidCore.Refinement.Generic.CValid {ns}.fns",
      allowed := "fun _ _ _ => True", post := "fun _ _ _ => True",
      vacuity := "no specification: the call route states equivalence and termination (any status) in every " ++
        "admitted world, with no postcondition",
      spec := "none: no specification requested (the call route states equivalence and termination)",
      env := #["SolidCore.Refinement.Solar.AssembleCallPre.EcrecoverAgree"],
      env_ok := s!"SolidCore.Refinement.Shapes.CallEnvOk {ns}.fns {root}.Final.code",
      wide := "SolidCore.Refinement.Shapes.CallWorldOk", «admit» := "SolidCore.Refinement.Shapes.CallWorldOk",
      spec_modules := #[s!"{mroot}.CallSpec", "Verify.ShapeCall"],
      proof_module := s!"{mroot}.CallProof", proof := s!"{root}.CallProof.claim",
      export_ns := exportNs, excluded := callRouteExcluded.toArray }
    return { name, contract, hex, shape := Keyed.of shape, modules }
  unless req.tier == .compiled || req.tier == .certified do
    refuse s!"tier {repr req.tier}: the statement from a request states compiled, certified or open_functional"
  let env ← getEnv
  let L := root.toName ++ `Lowering
  let ns := s!"{root}.Lowering"
  for n in [`contract?, `fuel, `fns, `check_stage0] do
    unless env.contains (L ++ n) do refuse s!"{L ++ n} is not in the environment (import the run's Lowering module)"
  let fns ← loweringFns L
  if fns.isEmpty then refuse s!"{L}: no functions (fn0, …)"
  -- Signatures by selector, from the interface.
  let iface ← documentOne Certify.Data.Doc.Interface "interface"
  let mut bySel : Std.HashMap Nat String := {}
  for f in iface.functions do
    bySel := bySel.insert f.selector f.signature
  let sigs ← fns.toList.mapM fun (n, sel, _) => match bySel[sel]? with
    | some s => pure s
    | none => refuse s!"interface: no function with {n}'s selector {sel}"
  -- The runtime tier's Lowering states no constructor's storage (neither literal nor on the words).
  let runtime := !env.contains (L ++ `storageLit) && !env.contains (L ++ `storageOf)
  let unroll := (← headOfDecl (L ++ `check_stage0)) == `SolidCore.Refinement.Generic.checkL
  let spec := req.tier == .certified
  -- The constructor's parameters, when the statement quantifies its argument words.
  let ctor ← if req.constructorWidths.isEmpty then pure none else do
    let some c := iface.«constructor» | refuse "constructor_widths without the interface's constructor"
    let ins := c.inputs
    unless ins.size == req.constructorWidths.size do
      refuse "constructor_widths: not one width per constructor parameter"
    let ps := (ins.zip req.constructorWidths).map fun (p, w) =>
      ({ name := p.name, abiType := p.abi_type, width := w } : CtorParam)
    pure (some ps)
  let ctorWit ← if ctor.isSome then loweringCtorWitness? L else pure none
  -- The caller route: the decision, which the request's any_caller cannot widen.
  let route ← Certify.Data.CallerRoute.routeOfPart
  if let some why := route.blockedWhy then refuse why
  if let .error e := Certify.Data.CallerRoute.checkRequest req route then refuse e
  -- Each call's footprint premise (Certify/SpecConnect/Footprint.lean): the table of the functions
  -- that read mappings, from the Lowering's contract and the export, the same the spec connection
  -- proves each such function under. None for a spec that reads no mapping.
  let bundle := s!"{root}.gen.{contract}.Spec.{contract}"
  let premise ← if spec && env.contains bundle.toName then do
      match ← liftTermElabM (Certify.SpecConnect.tableOfTerms (mkIdent (L ++ `contract?)) (mkIdent (L ++ `fuel))
          bundle.toName) with
      | .ok [] => pure none
      | .ok tbl => pure (some (Certify.SpecConnect.premiseText tbl))
      | .error e => refuse s!"the spec's footprint table does not evaluate: {e}"
    else pure none
  -- A spec over mappings is the fixed caller's: each call's footprint premise names the fixed caller
  -- (`CallFootprintSep 0x2000`) and the connected theorems are proved for it. The decision takes the
  -- fixed caller for it from the same table (`CallerRoute.footprintRows`), so the plan, the Lowering
  -- and this statement agree; every caller here means they do not, and is refused.
  let anyCaller := route.isAny
  if premise.isSome && (anyCaller || ctor.isSome || unroll) then
    refuse ("a spec whose functions read mappings: each call's footprint premise is stated, and the " ++
      "connected theorems proved, for the fixed caller only, without constructor arguments or unrolled loops" ++
      (if anyCaller then s!" ({route.note})" else ""))
  if runtime && (ctor.isSome || spec || anyCaller) then
    refuse "runtime tier: stated on the compiled tier with the fixed caller only"
  -- The non-vacuity witness: the decision the Shape part also makes, which the request's
  -- succeeds_witness can only confirm.
  let choice ← if spec then some <$> Certify.Data.Witness.choiceOfPart else pure none
  if let some (.refused why) := choice then refuse why
  let sw : Option Certify.Data.Witness.Fn := match choice with
    | some (.zeroCall f) => some f
    | _ => none
  if ctor.isSome && (anyCaller || sw.isSome) then
    refuse "constructor parameters: stated for the fixed caller, with a non-vacuity witness of a function with succeeds-if conditions"
  if anyCaller && !spec then refuse "the caller route any needs the published Expected statement (tier certified)"
  -- Gas bounds, both selected from the request's certificates, each read once, typed at its version.
  let certs := (← PartM.asmCerts).map (·.2)
  let gas ← mainGasBound certs
  let anyGas ← if anyCaller then do
      match ← asmGasBound? certs ["contexts"] with
      | some g => pure (some g)
      | none => pure route.gas?
    else pure none
  -- Unrolled loops: the source facts' runtime loops.
  let unrolled ← if unroll then do
      let facts ← documentOne Certify.Data.Doc.SourceFacts "source_facts"
      let mut out := #[]
      for l in facts.loops do
        if l.creation_only then continue
        let fn := l.«function»
        let line := l.span.line
        let some k := l.trip_count.bind bigNat?
          | refuse s!"source_facts: the loop of {fn} at line {line} has no trip count (the unrolled check needs one)"
        out := out.push (shortName fn, s!"line {line}", k)
      pure out.toList
    else pure []
  -- The runtime tier's reasons creation is outside it: the source facts' features only creation
  -- reaches, as the driver's front end words them (`feature (line N): detail`).
  let runtimeWhy ← if runtime then do
      let facts ← documentOne Certify.Data.Doc.SourceFacts "source_facts"
      let mut why := #[]
      for f in facts.features do
        unless f.creation_only do continue
        why := why.push s!"{f.feature} (line {f.span.line}): {f.detail}"
      if why.isEmpty then refuse "runtime tier: the source facts name no feature only creation reaches (the reason creation is outside the statement)"
      pure (some why.toList)
    else pure none
  let swName := sw.map (·.name)
  let facts : Facts := { sigs := sigs, ctor := ctor, ctorWitness := ctorWit, unrolled := unrolled, runtimeWhy := runtimeWhy, spec := spec, succeedsWitness := swName, anyGas := anyGas, premise := premise }
  let excluded := genericExcluded facts
  -- The shape the statement modes read.
  let vars := (ctor.map fun ps => ctorArgVars ps.size).getD []
  let varList := ", ".intercalate vars
  let storage := if ctor.isSome then s!"{ns}.storageOf [{varList}]" else s!"{ns}.storageLit"
  let valid := if runtime then s!"SolidCore.Refinement.Shapes.runtimeValid ({ns}.fns)"
    else s!"SolidCore.Refinement.Shapes.genericValid ({ns}.fns) ({storage})"
  let mut specMods := [s!"{mroot}.Lowering", "Verify.ShapeGeneric"] ++ (if unroll then ["Verify.Generic.Unroll"] else [])
    ++ (if runtime then ["Verify.ShapeGenericRuntime"] else [])
  let mut generic : GenericShape := { lowering := s!"{mroot}.Lowering", ns := ns, style := "core",
                                      check := "check_stage0", check_value := "checkValue_stage0", fns := s!"{ns}.fns" }
  unless runtime do generic := { generic with storage := storage }
  if unroll then generic := { generic with unroll := true }
  if runtime then generic := { generic with runtime := true }
  let mut sh : Shape := {
    kind := if spec then "certified" else "compiled", contract := s!"{ns}.contract?", fuel := s!"{ns}.fuel",
    valid := valid, gas := s!"fun _ => {gas}", env := some #[],
    spec := if spec then "solar-verify's export of the source's NatSpec in this run, read by the published statement (bundlePost, bundleAllowed)"
      else "none: no specification requested",
    proof_module := s!"{mroot}.Shape", proof := s!"{root}.Shape.published", export_ns := exportNs,
    excluded := excluded.toArray, source_ast := Keyed.of srcAst }
  if runtime then sh := { sh with source_sem := "SolidCore.Refinement.Generic.Loop.solidCoreRuntime" }
  if let some ps := ctor then
    let cargs := (vars.zip ps.toList).toArray.map fun (v, p) =>
      Keyed.of ({ var := v, lt := s!"2 ^ {p.width}" } : CtorArgShape)
    sh := { sh with ctor_args := cargs }
    generic := { generic with ctor := Keyed.of ({ args := vars.toArray, widths := ps.map (·.width),
                                                  branches := ctorWit.isSome } : GenericCtorShape) }
    if let some w := ctorWit then sh := { sh with ctor_returns := Keyed.of ({ witness := w.toArray } : CtorReturnsShape) }
  if spec then
    unless env.contains bundle.toName do refuse s!"the spec bundle {bundle} is not in the environment (import the export's Spec)"
    specMods := specMods ++ ["Verify.Spec.TreeMap", "Verify.ShapeSpecExport", "Verify.Spec.GhostStep"] ++
      (if premise.isSome then ["Certify.SpecConnect.Under"] else [])
    generic := { generic with spec_connect := Keyed.of ({ ghost_fixed := true } : SpecConnectShape) }
    sh := { sh with
      allowed_export := true,
      spec_export := Keyed.of ({ ctx := "SolidCore.Refinement.Shapes.ctxOfCall",
                                 step := s!"SolidCore.Refinement.Shapes.exportStep {bundle}" } : SpecExportShape),
      nonvacuous := s!"{root}.Shape.nonvacuous", statement := "expected", premise := premise,
      source_unit := s!"{root}.Src.importedSourceUnit", source_contract := contract, storage := storage,
      entries := fns.map fun (n, sel, ar) =>
        Keyed.of ({ signature := (bySel[sel]?).getD "", fn := n.toString, sel := sel, arity := ar } : EntryShape) }
    if let some w := sw then
      sh := { sh with succeeds_witness := Keyed.of ({ «function» := w.name, sel := w.sel, arity := w.arity,
                                                      args := (List.replicate w.arity 0).toArray, storage := some #[] } : SucceedsWitnessShape) }
  if let some g := anyGas then
    generic := { generic with caller := "any", check_sym := "check_sym_stage0", check_value_sym := "checkValueSym_stage0" }
    sh := { sh with any_caller := Keyed.of ({ «module» := s!"{mroot}.AnyCaller",
                                              proof := s!"{root}.AnyCaller.published_any", gas := s!"fun _ => {g}" } : AnyCallerShape) }
  sh := { sh with spec_modules := specMods.toArray, generic := Keyed.of generic }
  return { name, contract, hex, shape := Keyed.of sh, modules }

end Certify.Statement
