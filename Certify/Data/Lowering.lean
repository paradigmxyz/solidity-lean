import SolidCore.Refinement.Generic.Value
import SolidCore.Refinement.Generic.Shape
import SolidCore.Refinement.Generic.StageFrom
import Verify.Generic.Unroll
import Verify.VC.KernelIdx
import SolidCore.Refinement.KernelCopies
import SolidCore.Refinement.KernelRfl
import SolidCore.Refinement.KernelTable
import Certify.Data.Stage
import Certify.Data.CallerRoute
import Certify.Data.Documents

/-!
# `#certify lowering "<request>"`: the generic source check of a run

The module `<name>/Lowering.lean` (`Certified.<name>.Lowering`) that `generic.py`'s `lowering_lean`
writes today, built here from the request and the run's `Source` and `Stage0` modules:

- the external functions (`sel<i>`, `fn<i>`, `fns`) from the `interface` document, in signature order
  as the ABI lists them, each parameter's ABI word as `Abi.Param`;
- the events' topics (`digestTable`, `digest_eq`) from the interface's events;
- `coreLit` and, by variant, `storageLit` (the constructor's storage), `ctorWidths`, `ctorTree`,
  `ctorWrites` and `storageOf` (a constructor with word parameters, `constructor_widths`), or the
  runtime tier's `core_of`: SolidCore's own evaluation of the checked contract, which this part runs
  (the driver's probe did, in a scratch module), written as the terms Lean's `repr` gives and
  elaborated where they are declared; `shape_eq` proves in the kernel that they are what
  `contract?` gives, so the evaluation is not trusted;
- the constructor with loops (a `creation_only` loop of `source_facts`) runs with fuel
  `2 ^ 256 + 64` and `Generic.ctorShapeOfL`; unrolled routes (`routes`) check with `Generic.checkL`;
  the run's caller route (`Certify.Data.CallerRoute`, generic.py's `decide_route`) adds
  `check_sym_stage0` and `checkValueSym_stage0` when it is every caller, and refuses a contract that
  reads `msg.sender` and fails the check for every caller; the module then also imports the export's
  final EVM IR and bytecode, which the decision's checker with contexts reads.

Every declaration is the text's own shape, elaborated from a fixed quotation with the data spliced
in, so its name, type and value are the ones the text elaborated to.
-/

set_option hygiene false

namespace Certify.Data.LoweringProbe

open SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Solidity SolidCore.Solidity.Source
open EthLib.Base SolidCore.Refinement.Evm.Wide

/-! The constructor probe's three checks, as `Verify.Generic.CtorWords` states them
(`wordParams`, `normalsOnly`, `normalAt`): the probe evaluates them here, while the declarations it
writes name `Verify.Generic.CtorWords`'s, which the run's Lowering module imports only for a
constructor with arguments (that module cannot share an environment with the shape's call route:
both declare `SolidCore.Refinement.Generic.widthsOf_length.match_1_1`). The kernel checks the
written declarations against `CtorWords`'s definitions. -/

/-- A `uint256`-typed or `address` word parameter, not a storage reference (`Generic.wordParams`). -/
def wordParams (ps : List BindingDecl) : Bool :=
  ps.all fun p => (match p.ty with | .uint256 => true | .address => true | _ => false) && !p.isStorageRef

/-- A parameter the typed constructor route binds: a word, `bool`, `int256` or `bytes32`, not a
storage reference (`Generic.ctorParams`). -/
def ctorParams (ps : List BindingDecl) : Bool :=
  ps.all fun p => !p.isStorageRef &&
    match p.ty with
    | .uint256 | .address | .bool | .int256 => true
    | .fixedBytes 32 => true
    | _ => false

/-- Every leaf normal with the writes `W` and no logs, or a revert (`Generic.normalsOnly`). -/
def normalsOnly (W : Generic.Writes) : Generic.Br → Bool
  | .leaf (.normal S) => S.writes == W && S.logs.isEmpty
  | .leaf (.reverted _) => true
  | .leaf (.returned _ _ _) => false
  | .leaf (.raised _) => false
  | .ite _ t e => normalsOnly W t && normalsOnly W e

/-- The erasure's leaf at the words `ws` is normal (`Generic.normalAt`). -/
def normalAt (b : Generic.Br) (ws : List Nat) : Bool :=
  match b.eval ⟨ws, fun _ => 0, Generic.solHash, Generic.callerWord⟩ with
  | .normal _ => true
  | _ => false

/-- What the constructor does, as the probe found it. -/
inductive CtorResult where
  /-- It returns with no logs, leaving this storage (`reprStr` of it). -/
  | storage (s : String)
  /-- Word parameters: their bounds, the erasure tree, its normal writes and a witness. -/
  | args (wds : List Nat) (tree writes : String) (witness : List Nat)
  /-- Not run (the runtime tier). -/
  | runtime
  | refused (why : String)

/-- The first normal leaf of an erasure tree. -/
def firstNormal : Generic.Br → Option Generic.SymState
  | .leaf (.normal S) => some S
  | .leaf _ => none
  | .ite _ t e => (firstNormal t).orElse fun _ => firstNormal e

def pretty1 {α} [Repr α] (a : α) : String := ((repr a).pretty 100000000).replace "\n" " "

/-- SolidCore's checked contract's core, printed as the probe printed it. -/
def coreOf (unit : SourceUnit) (contract : String) : Except String String :=
  match TypeCheck.CheckedInput.contract unit contract with
  | .error _ => .error "SolidCore does not type-check the contract"
  | .ok c => .ok (pretty1 c.core)

/-- The constructor with no arguments, as the probe evaluated it. -/
def ctorStorage (unit : SourceUnit) (contract : String) (fuel : Nat) : CtorResult :=
  match TypeCheck.CheckedInput.contract unit contract with
  | .error _ => .refused "SolidCore does not type-check the contract"
  | .ok c =>
    match TypeCheck.CheckedContract.constructWithContext? fuel c (Wide.ctxOf c) State.empty
        SolidCore.Refinement.selfAddress 0 [] with
    | some (CallResult.returned d _) =>
      if d.events.isEmpty then .storage (reprStr d.storage.toList)
      else .refused "the constructor returns with logs"
    | some _ => .refused "the constructor does not return (reverts or fails) with no arguments"
    | none => .refused "the constructor is undefined with no arguments"

/-- The constructor's body erased over its word parameters, as the probe evaluated it. -/
def ctorArgs (unit : SourceUnit) (contract : String) (fuel : Nat) (loops : Bool) : CtorResult :=
  match TypeCheck.CheckedInput.contract unit contract with
  | .error _ => .refused "SolidCore does not type-check the contract"
  | .ok c =>
  let core := c.core
  match TypeCheck.CheckedProgram.constructorFunctionFor? c.program c.decl with
  | none => .refused "no constructor function"
  | some fn =>
  match (if loops then Generic.widthsOf else Generic.widthsOfT) fn.params fn.paramAbiCleanups with
  | none => .refused "the constructor parameters' widths are undefined"
  | some wds =>
  if loops && !wordParams fn.params then .refused "a constructor parameter is not a uint256-typed or address word"
  else if !loops && !(ctorParams fn.params && Generic.tagsOk fn) then
    .refused "a constructor parameter is not a word, bool, int256 or bytes32, or its name is not its own"
  else if !fn.returns.isEmpty then .refused "the constructor returns values"
  else
  let E := { Generic.envOf core with facts := Generic.argFacts wds 0 }
  let S0 := { Generic.initState fn with caller := .lit SolidCore.Refinement.selfAddress }
  let b? := if loops then Generic.Loop.eraseLoopCall E fuel fn.body S0 else Generic.eraseStmt E fuel fn.body S0
  match b? with
  | none => .refused "the constructor's body is outside the erasure"
  | some b =>
  match firstNormal b with
  | none => .refused "the constructor's erasure has no normal leaf"
  | some S =>
  if !normalsOnly S.writes b then .refused "the constructor's erasure has normal leaves that differ"
  else
  let zeros := wds.map fun _ => 0
  let ones := wds.map fun _ => 1
  match (if normalAt b zeros then some zeros else if normalAt b ones then some ones else none) with
  | none => .refused "the constructor returns on no argument list tried (all zeros, all ones)"
  | some w => .args wds (pretty1 b) (pretty1 S.writes) w

end Certify.Data.LoweringProbe

namespace Certify.Data

open Lean Elab Command Meta Schema Certify.Data.LoweringProbe

/-- An interface function: its signature, selector and parameters' ABI words. -/
structure IfFn where
  signature : String
  selector : Nat
  params : List Doc.Param

/-- The parameter's `Abi.Param` as the text writes it. -/
def paramSyntax (p : Doc.Param) : CommandElabM Term := do
  let some #[w] := p.words | throwError "#certify lowering: parameter {p.abi_type} is not one static word"
  let lit (n : Nat) := Syntax.mkNumLit (toString n)
  match w with
  | .bool => `(.bool)
  | .uint n => `(.uint $(lit n))
  | .int n => `(.int $(lit n))
  | .enum n => `(.enum $(lit n))
  | .fixedBytes _ => throwError "#certify lowering: the ABI word {repr w} of {p.abi_type} is outside the generic check"

def hexLit (n : Nat) : Term := ⟨Syntax.mkNumLit ("0x" ++ String.ofList (Nat.toDigits 16 n))⟩

/-- Parses a term Lean's `repr` printed. -/
def parseTerm (what s : String) : CommandElabM Term := do
  match Parser.runParserCategory (← getEnv) `term s with
  | .ok stx => return ⟨stx⟩
  | .error e => throwError "#certify lowering: {what}: {e}"

unsafe def evalUnit (n : Name) : CommandElabM SolidCore.Solidity.SourceUnit := do
  match (← getEnv).evalConst SolidCore.Solidity.SourceUnit (← getOptions) n with
  | .ok u => return u
  | .error e => throwError "#certify lowering: cannot evaluate {n}: {e}"

@[implemented_by evalUnit]
opaque evalUnitImpl (n : Name) : CommandElabM SolidCore.Solidity.SourceUnit

/-- A `kernel_table` of `generic.py`: `pre<i> : ty := f "sig"`, `kernel_rfl pre<i>_eq pre<i> v`, the
table `name` and `eq : f = name`. -/
def kernelTable (name eq ty f pre : String) (entries : List (String × Term)) : CommandElabM Unit := do
  let tyS ← parseTerm "table type" ty
  let fS := mkIdent f.toName
  let mut rows : Array Term := #[]
  let mut eqs : Array Term := #[]
  for (s, v) in entries, i in [0:entries.length] do
    let d := mkIdent s!"{pre}{i}".toName
    let h := mkIdent s!"{pre}{i}_eq".toName
    let sig := Syntax.mkStrLit s
    elabCommand (← `(def $d : $tyS := $fS $sig))
    elabCommand (← `(kernel_rfl $h $d $v))
    rows := rows.push (← `(($sig, $v)))
    eqs := eqs.push ⟨h⟩
  let nm := mkIdent name.toName
  let eqI := mkIdent eq.toName
  elabCommand (← `(def $nm : String → $tyS := KernelTable.tableOr $fS [$rows,*]))
  let agrees ← if eqs.isEmpty then `(trivial) else `(⟨$eqs,*, trivial⟩)
  elabCommand (← `(theorem $eqI : $fS = $nm := KernelTable.eq_tableOr $agrees))

/-- `#certify lowering "<request>"`. -/
syntax (name := certifyLoweringCmd) "certify_lowering_module " str : command

@[command_elab certifyLoweringCmd]
def elabCertifyLowering : CommandElab := fun stx => do
  let some path := stx[1].isStrLit? | throwError "certify_lowering_module: expected the request's path"
  runPart "lowering" path do
    let c ← read
    let req := c.req
    -- Each document is checked against its whole form when it is read, then decoded once.
    let some iface ← PartM.document? Doc.Interface "interface"
      | throwError "#certify lowering: the request names no interface document"
    let facts? ← PartM.document? Doc.SourceFacts "source_facts"
    let stageNs ← match ← PartM.document? StageManifest "stage_manifest" with
      | some m => match parseDotted m.ns with
        | .ok n => pure n | .error e => throwError "#certify lowering: {e}"
      | none => pure (`SolarTV ++ `Export ++ req.name.toName ++ req.contract.toName)
    -- The external functions, in signature order (the ABI's).
    let fns : Array IfFn := iface.functions.map fun f =>
      { signature := f.signature, selector := f.selector, params := f.inputs.toList }
    let fns := fns.qsort (·.signature < ·.signature)
    if fns.isEmpty then throwError "#certify lowering: the contract has no external functions"
    -- The events with a topic (an anonymous event has none).
    let events := (iface.events.filterMap fun e => e.topic.map fun t => (e.signature, t.val)).qsort (·.1 < ·.1)
    let ctorLoops := (Doc.SourceFacts.loopsOf facts?).any (·.creation_only)
    let ctorArgs := !req.constructorWidths.isEmpty
    let runtimeTier := CallerRoute.runtimeTier req (some iface) facts?
    let unroll := req.routes.any fun r => match r.route with | .unrolled .. => true | _ => false
    -- The caller route (generic.py's decide_route), from the run's Source, stages and bytecode.
    let route ← CallerRoute.routeOfPart
    if let some why := route.blockedWhy then throwError "#certify lowering: {why}"
    if let .error e := CallerRoute.checkRequest req route then throwError "#certify lowering: {e}"
    let sym := route.isAny
    if unroll && (sym || runtimeTier || ctorArgs) then
      throwError "#certify lowering: unrolled loops: the unrolled source check is stated for the fixed caller, with no constructor arguments, outside the runtime-only tier"
    if runtimeTier && sym then throwError "#certify lowering: runtime tier: stated for the fixed caller only"
    if ctorArgs && sym then throwError "#certify lowering: constructor parameters: the caller route any is not stated for constructor arguments"
    let loopFuel := ctorArgs && ctorLoops
    let fuelN : Nat := if loopFuel then 2 ^ 256 + 64 else 4096
    -- SolidCore's evaluation of the checked contract (the driver's probe, run here).
    let srcName := `Certified ++ req.name.toName ++ `Src ++ `importedSourceUnit
    let unit ← evalUnitImpl srcName
    let core ← match coreOf unit req.contract with
      | .ok s => pure s | .error e => throwError "#certify lowering: {e}"
    let ctorRes := if runtimeTier then .runtime
      else if ctorArgs then LoweringProbe.ctorArgs unit req.contract fuelN ctorLoops
      else ctorStorage unit req.contract fuelN
    if let .refused why := ctorRes then throwError "#certify lowering: {why}"
    if let .args wds _ _ _ := ctorRes then
      let want := req.constructorWidths.toList.map fun w => 2 ^ w - 1
      unless wds == want do
        throwError "#certify lowering: constructor parameters: SolidCore's bounds {wds} are not the request's {want}"
    PartM.probe "core" (Json.str core)
    -- The module, as the text declares it.
    let ns := `Certified ++ req.name.toName ++ `Lowering
    elabCommand (← `(namespace $(mkIdent ns)))
    elabCommand (← `(open SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Solidity SolidCore.Solidity.Source))
    elabCommand (← `(open EthLib.Base SolidCore.Refinement.Evm.Wide))
    try
      if loopFuel then elabCommand (← `(def fuel : Nat := 2 ^ 256 + 64))
      else elabCommand (← `(def fuel : Nat := 4096))
      elabCommand (← `(def mirFuel : Nat := 4096))
      let unitI := mkIdent srcName
      let cstr := Syntax.mkStrLit req.contract
      elabCommand (← `(def contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract :=
        TypeCheck.CheckedInput.contract $unitI $cstr))
      let mut fnIds : Array Term := #[]
      for f in fns, i in [0:fns.size] do
        let s := mkIdent s!"sel{i}".toName
        let fi := mkIdent s!"fn{i}".toName
        elabCommand (← `(abbrev $s : Nat := $(hexLit f.selector)))
        let ps : Array Term ← f.params.toArray.mapM fun p => do let t ← paramSyntax p; pure t
        elabCommand (← `(def $fi : Fn := ⟨$s, [$ps,*]⟩))
        fnIds := fnIds.push ⟨fi⟩
      elabCommand (← `(def fns : List Fn := [$fnIds,*]))
      let coreS ← parseTerm "coreLit" core
      elabCommand (← `(def coreLit : Contract := $coreS))
      let mut usings : Array Ident := #[mkIdent `selector_eq]
      let mut shapeRhs ← `((some (coreLit, true)))
      let ctorShape := if loopFuel then `Generic.ctorShapeOfL else `Generic.ctorShapeOf
      match ctorRes with
      | .storage s =>
        let sS ← parseTerm "storageLit" s
        elabCommand (← `(def storageLit : List (Nat × Nat) := $sS))
        if s != "[]" then usings := usings.push (mkIdent `SolidCore.Verify.VC.mkIdx_eq)
      | .runtime =>
        -- As the driver did: the runtime tier's storage line is not "[]", so its copies compute
        -- the hash map's bucket index on Nat as well.
        usings := usings.push (mkIdent `SolidCore.Verify.VC.mkIdx_eq)
      | .args wds tree writes _ =>
        let wS : Array Term := wds.toArray.map fun n => ⟨Syntax.mkNumLit (toString n)⟩
        elabCommand (← `(def ctorWidths : List Nat := [$wS,*]))
        let tS ← parseTerm "ctorTree" tree
        elabCommand (← `(def ctorTree : Generic.Br := $tS))
        let wrS ← parseTerm "ctorWrites" writes
        elabCommand (← `(def ctorWrites : Generic.Writes := $wrS))
        elabCommand (← `(def storageOf (ws : List Nat) : List (Nat × Nat) := Generic.storageOf ctorWrites ws))
      | _ => pure ()
      kernelTable "selectorTable" "selector_eq" "SolidCore.Solidity.Shared.Word"
        "SolidCore.Solidity.Source.ABI.selectorFromSignature" "selSig"
        (fns.toList.zipIdx.map fun (f, i) => (f.signature, ⟨mkIdent s!"sel{i}".toName⟩))
      unless events.isEmpty do
        kernelTable "digestTable" "digest_eq" "Nat" "SolidCore.Solidity.Source.Keccak.digestWord" "topicSig"
          (events.toList.map fun (s, t) => (s, hexLit t))
        usings := usings.push (mkIdent `digest_eq)
      match ctorRes with
      | .runtime =>
        elabCommand (← `(def shape? : Option Contract :=
          match contract? with
          | .ok c => some c.core
          | .error _ => none))
        shapeRhs ← `((some coreLit))
      | .args .. =>
        let cs := mkIdent ctorShape
        elabCommand (← `(def shape? : Option (Contract × Bool) := $cs fuel contract? ctorWidths ctorTree ctorWrites))
      | _ => elabCommand (← `(def shape? : Option (Contract × Bool) := Generic.shapeOf fuel contract? storageLit))
      elabCommand (← `(kernel_rfl shape_eq shape? $shapeRhs using $usings*))
      let st := mkIdent (stageNs ++ `stage0)
      if unroll then
        elabCommand (← `(
          theorem check_stage0 : Generic.checkL fuel mirFuel coreLit $st fns .all = true := by
            decide +kernel))
      else
        elabCommand (← `(
          theorem check_stage0 : Generic.check fuel mirFuel coreLit $st fns .all = true := by
            decide +kernel))
      elabCommand (← `(
        theorem checkValue_stage0 : Generic.checkValue mirFuel coreLit $st fns .all = true := by
          decide +kernel))
      if sym then
        elabCommand (← `(
          theorem check_sym_stage0 : Generic.checkSym fuel mirFuel coreLit $st fns = true := by
            decide +kernel))
        elabCommand (← `(
          theorem checkValueSym_stage0 : Generic.checkValue mirFuel coreLit $st fns .allSym = true := by
            decide +kernel))
      match ctorRes with
      | .runtime =>
        elabCommand (← `(theorem core_of {c : TypeCheck.CheckedContract} (hc : contract? = .ok c) : c.core = coreLit := by
          have h := shape_eq
          unfold shape? at h
          rw [hc] at h
          exact Option.some.inj h))
      | .args _ _ _ witness =>
        let dep := mkIdent (if loopFuel then `Generic.deployed_of_ctorShapeOfL else `Generic.deployed_of_ctorShapeOf)
        elabCommand (← `(theorem deployed_of {c : TypeCheck.CheckedContract} (hc : contract? = .ok c) :
            c.core = coreLit ∧
              (∀ ws, ws.length = ctorWidths.length → (∀ a ∈ ws, a < 2 ^ 256) →
                Generic.argsClean ctorWidths ws = true → Generic.CtorReturns fuel contract? ws →
                ∃ d, Generic.Loop.LoadDeployed fuel c ws d ∧
                  ∀ σ, Generic.Covers (storageOf ws) σ → Generic.Loop.CoversLoad d σ) ∧
              (∀ ws, ws.length = ctorWidths.length → (∀ a ∈ ws, a < 2 ^ 256) →
                Generic.argsClean ctorWidths ws = true → Generic.normalAt ctorTree ws = true →
                Generic.CtorReturns fuel contract? ws) :=
          $dep shape_eq hc))
        let wit : Array Term := witness.toArray.map fun n => ⟨Syntax.mkNumLit (toString n)⟩
        let cs := mkIdent ctorShape
        elabCommand (← `(theorem ctorReturns_witness : Generic.CtorReturns fuel contract? [$wit,*] := by
          have h := shape_eq
          unfold shape? $cs:ident at h
          split at h
          · next c hc =>
            exact (deployed_of hc).2.2 [$wit,*] rfl (by decide) (by decide +kernel) (by decide +kernel)
          · simp at h))
      | _ =>
        elabCommand (← `(theorem deployed_of {c : TypeCheck.CheckedContract} (hc : contract? = .ok c) :
            c.core = coreLit ∧ ∃ d, Wide.DeployedAt fuel c d storageLit :=
          Generic.deployed_of_shapeOf shape_eq hc))
    finally
      elabCommand (← `(end $(mkIdent ns)))
    PartM.record { name := s!"{ns}", status := .checked, statement := some "generic source check" }

macro_rules | `(#certify lowering $r) => `(certify_lowering_module $r)

end Certify.Data
