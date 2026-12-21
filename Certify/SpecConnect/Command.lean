import Lean
import Certify.SpecConnect.Config
import Certify.SpecConnect.Probe
import Certify.SpecConnect.Search
import Certify.SpecConnect.CtorData
import Certify.SpecConnect.Tactic
import Certify.SpecConnect.Footprint
import Verify.Spec.HashScope
import Verify.Spec.Tree
import Verify.Spec.TreeMap
import Verify.Spec.TreeMapNested
import Verify.Spec.TreeIn
import Verify.Spec.TreeSucceeds
import Verify.Spec.TreeSucceedsTry
import Verify.VC.KernelIdx
import SolidCore.Refinement.KernelRfl

/-!
# `certify_spec`: a contract's exported spec, of SolidCore's checked contract

`certify_spec M from cfg` (a Lean term `cfg : Config`; `#certify spec_connect` builds it from a run's
request) is the whole body of a spec connection module after its imports. It does what
tools/certify/spec_connect.py did, in one Lean process and without text:

1. It evaluates the probe (`Certify.SpecConnect.probe`, and the loop, while, every-caller and
   constructor probes) in the interpreter: for each function of the exported spec, SolidCore's
   function of its selector and the generic stage's tree, the storage the constructor leaves, and
   with `--loops --ctor-args` the constructor's erasure over its argument words (loop_final.py's
   constructor probe, which spec_connect.py read as `--ctor-json`).
2. It refuses what spec_connect.py refused, on the same conditions, as structured failures.
3. It adds, in namespace `M`, the declarations spec_connect.py wrote (same names, same types): data
   (`F_tree`, `deployed`) as terms built by `ToExpr`, fixed-shape declarations by syntax quotations
   (with `kernel_rfl` for the kernel's checks), and each `_meets` proof through one tactic,
   `certify_meets` (Certify/SpecConnect/Tactic.lean), run under a heartbeat budget, a failure reported
   with its unsolved goal.
4. Where spec_connect.py searched for counterexamples, it runs `SpecConnectSearch` by evaluation and
   states each proposal's refutation, which the kernel checks; each refutation's open goals are
   closed by `certify_vc` (Certify/Rules.lean), as the obligations are.

Every failure is a record `{function, obligation, reason, goal?, counterexample?}`, logged as an error
and, when the configuration names an output file, written there as JSON with the proved theorems.
Nothing it evaluates is trusted: every tree and storage is stated of the contract by the kernel.
-/

namespace Certify.SpecConnect

open Lean Meta Elab Command Term

/-! ## Results -/

/-- Why one obligation of one function was not proved. -/
structure Failure where
  function : String
  obligation : String
  reason : String
  goal : Option String := none
  counterexample : Option Json := none
  deriving ToJson, FromJson, Inhabited

/-- The command's verdict, written as JSON to `Config.output`. -/
structure Verdict where
  ok : Bool
  module : String
  /-- The published theorems, as spec_connect.py printed them on success. -/
  proved : Array String
  failures : Array Failure
  /-- Kernel-checked refutations, by name. -/
  refuted : Array String := #[]
  /-- Proposed counterexamples whose refutation did not check (the proofs decided). -/
  unchecked : Array Failure := #[]
  /-- With `loops`: the hashes the module records (spec_connect.py's receipt, without the module's
  own SHA-256, which the driver takes of the file). -/
  receipt : Option Json := none
  deriving ToJson, FromJson

/-! ## Evaluation in the interpreter -/

instance : Nonempty SolidCore.Spec.Bundle := ⟨⟨default, 0⟩⟩

unsafe def evalTUnsafe (α : Type) [Nonempty α] (e : Expr) : MetaM α := do
  Meta.evalExpr α (← inferType e) e

/-- The value of the closed term `e`, computed by the interpreter. Untrusted: what it gives is used
only to propose terms the kernel then checks. -/
@[implemented_by evalTUnsafe]
opaque evalT (α : Type) [Nonempty α] (e : Expr) : MetaM α

/-! ## State of one run -/

/-- One function to connect. -/
structure Fn where
  /-- Its index in the bundle. -/
  idx : Nat
  name : String
  fid : String
  arity : Nat
  sel : Nat
  tree : SolidCore.Refinement.Generic.Tree
  /-- Literal mapping slots and slots of mappings of mappings. -/
  slots : List Nat × List Nat := ([], [])
  /-- For a function that hashes keys into slots: its footprint row (Certify/SpecConnect/Footprint.lean),
  the premise its calls are proved under. -/
  row : Option SolidCore.Spec.FootprintRow := none
  /-- Number of succeeds-if conditions. -/
  nsi : Nat := 0
  /-- Argument widths: the loop and while routes. -/
  ws : Option (List Nat) := none
  /-- The while route's obligation module and namespace. -/
  whileNs : Option Name := none
  /-- The every-caller tree, payable flag and widths. -/
  sym : Option (Bool × Option (List Nat) × SolidCore.Refinement.Generic.Tree) := none

structure RunState where
  failures : Array Failure := #[]
  refuted : Array String := #[]
  /-- The declaration of each refutation in `refuted`, in its order. -/
  refutedDecls : Array Name := #[]
  /-- The published theorems, once the run finished without failure. -/
  proved : Array String := #[]
  /-- Proposals whose refutation did not check, with why (the proofs then decide). -/
  unchecked : Array Failure := #[]
  /-- Log failures as errors (off when a `#certify` part reports them instead). -/
  log : Bool := true
  /-- Whether the verdict was written (`finish`); a run that stops at a refusal is finished by
  `runSpec`. -/
  finished : Bool := false

abbrev RunM := StateRefT RunState CommandElabM

def fail (function obligation reason : String) (goal : Option String := none)
    (cex : Option Json := none) : RunM Unit :=
  modify fun s => { s with failures := s.failures.push { function, obligation, reason, goal, counterexample := cex } }

/-- A Lean identifier for a spec function's name (its part after the contract). -/
def ident (name : String) : String :=
  let base := (name.splitOn ".").getLast!
  String.map (fun c => if c.isAlphanum || c == '_' then c else '_') base

/-- Run a command, turning its errors into a failure of `obligation`. -/
def runCmd (function obligation : String) (stx : Syntax) : RunM Bool := do
  let before := (← getThe Command.State).messages
  modifyThe Command.State fun s => { s with messages := {} }
  liftM (m := CommandElabM) <| elabCommand stx
  let msgs := (← getThe Command.State).messages
  let errs := msgs.toList.filter (·.severity == .error)
  -- Errors become structured failures (logged once, by `finish`); the rest stays.
  let kept := msgs.toList.filter (·.severity != .error)
  modifyThe Command.State fun s => { s with messages := kept.foldl (·.add ·) before }
  if errs.isEmpty then return true
  let text ← errs.mapM fun m => m.data.toString
  fail function obligation (String.intercalate "\n" text)
  return false

/-- Add the definition `name : type := value` (data the probe computed, as a term). -/
def addData (name : Name) (type value : Expr) : RunM Unit := do
  let env ← getEnv
  let decl := Declaration.defnDecl
    { name, levelParams := [], type, value, hints := .regular (getMaxHeight env value + 1), safety := .safe }
  liftM (m := CommandElabM) <| liftCoreM do
    addDecl decl
    enableRealizationsForConst name
    try compileDecl decl catch _ => pure ()

/-- The axioms a published theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The caller's limit `caller` lowered to a helper's `helper` (`maxHeartbeats` and `maxRecDepth`, where
0 is no limit): a helper may lower the limits it runs under, never raise them. -/
def lowerLimit (caller helper : Nat) : Nat :=
  if caller == 0 then helper else if helper == 0 then caller else min caller helper

/-- Elaborate `type`, prove it by `tac` and add it as the theorem `name`, within the caller's resource
limits (under `#certify`, the request's): its recursion depth, and its heartbeats lowered to `budget`
(thousands, as `maxHeartbeats`), never raised. A failure, with its unsolved goals, when the tactic
fails, leaves goals or runs out of heartbeats; with `audit`, also when the proof depends on an axiom
other than the three (`allowedAxioms`), and the theorem is then not added. -/
def proveThm (function obligation : String) (name : Name) (type : Term) (tac : TSyntax `tactic)
    (budget : Nat) (audit : Bool := false) : RunM Bool := do
  let r ← liftM (m := CommandElabM) <| liftTermElabM <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := lowerLimit c.maxHeartbeats (budget * 1000) }) <|
    withCurrHeartbeats do
    let ty ← Term.elabType type
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let mv ← mkFreshExprMVar ty .syntheticOpaque
    let goal0 ← Meta.ppGoal mv.mvarId!
    tryCatchRuntimeEx (do
      let gs ← Tactic.run mv.mvarId! (Tactic.evalTactic tac)
      if !gs.isEmpty then
        let pp ← gs.mapM fun g => do return toString (← Meta.ppGoal g)
        return Except.error ("the tactic leaves goals", some (String.intercalate "\n\n" pp))
      let val ← instantiateMVars mv
      if val.hasMVar || val.hasSorry then
        return .error ("the proof is incomplete", some (toString goal0))
      if audit then
        let mut axs : Array Name := #[]
        for c in ty.getUsedConstants ++ val.getUsedConstants do
          for a in ← collectAxioms c do
            unless axs.contains a do axs := axs.push a
        let bad := axs.filter (· ∉ allowedAxioms)
        unless bad.isEmpty do
          return .error (s!"the proof depends on axioms {bad.toList}", some (toString goal0))
      addDecl (.thmDecl { name, levelParams := [], type := ty, value := val })
      return .ok ())
      (fun e => do return .error (toString (← e.toMessageData.toString), some (toString goal0)))
  match r with
  | .ok () => return true
  | .error (why, goal) => fail function obligation why goal; return false

/-- Check that `name` depends on no axiom but the three. -/
def checkAxioms (function : String) (name : Name) : RunM Bool := do
  if !(← getEnv).contains name then return false
  let axs ← liftM (m := CommandElabM) <| liftCoreM <| collectAxioms name
  let bad := axs.filter (· ∉ allowedAxioms)
  if bad.isEmpty then return true
  fail function s!"{name}" s!"depends on axioms {bad.toList}"
  return false

/-! ## Syntax helpers -/

def num (n : Nat) : Term := quote n

def numList (ns : List Nat) : CommandElabM Term := do
  let xs : Array Term := ns.toArray.map num
  `([$xs,*])

def intTerm (i : Int) : CommandElabM Term :=
  if i ≥ 0 then pure (num i.toNat) else `(- $(num (-i).toNat))

def intList (is : List Int) : CommandElabM Term := do
  let xs ← is.toArray.mapM intTerm
  `([$xs,*])

def pairList (ps : List (Nat × Nat)) : CommandElabM Term := do
  let xs ← ps.toArray.mapM fun (a, b) => `(($(num a), $(num b)))
  `([$xs,*])

def lemmas (ts : Array Syntax) : CommandElabM (Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",") := do
  let ls ← ts.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $(⟨t⟩):term)
  return ls

def id' (n : Name) : Ident := mkIdent n
def loc (s : String) : Ident := mkIdent (Name.mkSimple s)

section
set_option hygiene false

/-- The equations of the kernel's checks: the core module's selector table, KernelIdx's and the
configured extras. -/
def usingIds (cfg : Config) : Array Ident :=
  #[id' (cfg.namespace ++ `selector_eq), id' `SolidCore.Verify.VC.mkIdx_eq] ++ cfg.using.map id'

/-- The module's header: its opens, `spec`, `ctx` and `ctxOf`. -/
def headerCmds (bundleRef : Name) : CommandElabM (Array Syntax) := do
  let b := id' bundleRef
  return #[
    ← `(open SolidCore.Spec SolidCore.Refinement SolidCore.Refinement.Generic),
    ← `(/-- The exported spec. -/
        abbrev spec : Bundle := $b),
    ← `(/-- The call context of the stage's calls (no value), as SolidCore's runs see it. -/
        def ctx : Ctx := { sender := 0x2000, value := 0, timestamp := 1, self := 0x1000 }),
    ← `(/-- The call context of every call: `ctx` with the call's value. -/
        def ctxOf (call : SolarTV.Call) : Ctx := { ctx with value := call.callvalue })]

/-- `deploy?` and its kernel check, after `deployed`. -/
def deployCmds (cfg : Config) : CommandElabM (Array Syntax) := do
  let contract := id' (cfg.namespace ++ `contract?)
  let fuel := id' (cfg.namespace ++ `fuel)
  let us := usingIds cfg
  return #[
    ← `(/-- Whether the contract deploys with that storage and no logs. -/
        def deploy? : Bool :=
          match $contract:ident with
          | .ok c => Wide.deployedAt $fuel c deployed
          | .error _ => false),
    ← `(kernel_rfl deploy_eq deploy? true using $us*)]

/-- `deploy_ok`. -/
def deployOkCmd (cfg : Config) : CommandElabM Syntax := do
  let contract := id' (cfg.namespace ++ `contract?)
  let fuel := id' (cfg.namespace ++ `fuel)
  `(/-- The contract deploys with that storage. -/
    theorem deploy_ok {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : $contract = .ok c) :
        ∃ d, Wide.DeployedAt $fuel c d deployed := by
      have h := deploy_eq
      simp only [deploy?, hc] at h
      exact Wide.deployedAt_of h)

/-- `fn_F`: the function as the stage's ABI sees it. -/
def fnCmd (f : Fn) : CommandElabM Syntax := do
  let fnId := loc s!"fn_{f.fid}"
  `(def $fnId : SolidCore.Refinement.Abi.Fn := ⟨$(num f.sel), List.replicate $(num f.arity) (.uint 256)⟩)

/-- `F_erase?` and `F_erase_eq`: how SolidCore dispatches the selector and the stage erases it. -/
def eraseCmds (cfg : Config) (f : Fn) (erase : Name) : CommandElabM (Array Syntax) := do
  let contract := id' (cfg.namespace ++ `contract?)
  let fuel := id' (cfg.namespace ++ `fuel)
  let eraseQ := loc s!"{f.fid}_erase?"
  let eraseEq := loc s!"{f.fid}_erase_eq"
  let treeId := loc s!"{f.fid}_tree"
  let er := id' erase
  let us := usingIds cfg
  return #[
    ← `(def $eraseQ : Option (Nat × Option Tree) :=
          match $contract:ident with
          | .ok c => (c.core.findFunctionBySelector? $(num f.sel)).map fun f => (f.params.length, $er (envOf c.core) $fuel f)
          | .error _ => none),
    ← `(kernel_rfl $eraseEq $eraseQ (some ($(num f.arity), some $treeId)) using $us*)]

/-- `F_spec`: the function's exported spec. -/
def specCmd (f : Fn) : CommandElabM Syntax := do
  let specId := loc s!"{f.fid}_spec"
  `(def $specId : FnSpec := spec.spec.specs[$(num f.idx)]'(by decide))

/-- **The step from the tree's spec to the contract's**: `_holds_in` (every world) and `_holds`
(the closed world), from `holdsFn_of_tree_in` and its variants. This is the one place a generic
spec-to-bytecode theorem would replace. -/
def holdsCmds (cfg : Config) (f : Fn) (unroll : Bool) : CommandElabM (Array Syntax) := do
  let contract := id' (cfg.namespace ++ `contract?)
  let fuel := id' (cfg.namespace ++ `fuel)
  let fnId := loc s!"fn_{f.fid}"
  let specId := loc s!"{f.fid}_spec"
  let eraseQ := loc s!"{f.fid}_erase?"
  let eraseEq := loc s!"{f.fid}_erase_eq"
  let holdsIn := loc s!"{f.fid}_holds_in"
  let holds := loc s!"{f.fid}_holds"
  let meetsId := loc s!"{f.fid}_meets"
  let hstepB ← if cfg.ghostFixed then
      pure #[← `(bracketedBinder| (hstep : ∀ call, SolidCore.Verify.VC.stageScope $fnId deployed call → ∀ g, step call g = g))]
    else pure #[]
  let hstepA : Array Term ← if cfg.ghostFixed then pure #[← `(hstep)] else pure #[]
  let holdsLemma := loc ((if cfg.ghostFixed then "holdsFn_of_tree_fixed_in" else "holdsFn_of_tree_in") ++ (if unroll then "L" else ""))
  return #[
    ← `(theorem $holdsIn (W : SolidCore.Refinement.World) {c : SolidCore.Solidity.TypeCheck.CheckedContract}
          (hc : $contract = .ok c) (step : GhostStep) $hstepB:bracketedBinder* :
          HoldsFn (solidCoreIn W $fuel) c (SolidCore.Verify.VC.stageScope $fnId deployed) spec ctxOf step $specId := by
        obtain ⟨dd, hdd⟩ := deploy_ok hc
        have hmap := $eraseEq
        simp only [$eraseQ:ident, hc, Option.map_eq_some_iff, Prod.mk.injEq] at hmap
        obtain ⟨f, hf, hlen, hT⟩ := hmap
        exact $holdsLemma W (fn := $fnId) (ctx := ctx) hdd (by decide) hf (by simpa [$fnId:ident] using hlen) hT
          (fun call h => by simp [ctxOf, ctx, h]) $hstepA* (by simpa [$fnId:ident] using $meetsId)),
    ← `(theorem $holds {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : $contract = .ok c)
          (step : GhostStep) $hstepB:bracketedBinder* :
          HoldsFn (solidCore $fuel) c (SolidCore.Verify.VC.stageScope $fnId deployed) spec ctxOf step $specId := by
        dsimp only [solidCore]; rw [← Source.runIn_closed]
        exact $holdsIn World.closed hc step $hstepA*)]

/-- With `--ctor-args`: `F_holds_args`, the spec of the contract deployed with every argument list on
which the constructor returns, from the core module's `deployed_of` (in place of `_holds_in` and
`_holds`); with `isLocal` (`--loops --ctor-args`) from this module's constructor section
(`ctorSectionCmds`). -/
def holdsArgsCmd (cfg : Config) (f : Fn) (isLocal : Bool := false) : CommandElabM Syntax := do
  let ns := cfg.namespace
  let contract := id' (ns ++ `contract?)
  let fuel := id' (ns ++ `fuel)
  let widths := if isLocal then loc "ctorWidths" else id' (ns ++ `ctorWidths)
  let storageOf := if isLocal then loc "storageOf" else id' (ns ++ `storageOf)
  let dep : Term ← if isLocal then `((deployed_of hc).1) else `(($(id' (ns ++ `deployed_of)) hc).2.1)
  let fnId := loc s!"fn_{f.fid}"
  let specId := loc s!"{f.fid}_spec"
  let eraseQ := loc s!"{f.fid}_erase?"
  let eraseEq := loc s!"{f.fid}_erase_eq"
  let holdsArgs := loc s!"{f.fid}_holds_args"
  let meetsId := loc s!"{f.fid}_meets"
  let hstepB ← if cfg.ghostFixed then
      pure #[← `(bracketedBinder| (hstep : ∀ call, SolidCore.Verify.VC.stageScope $fnId ($storageOf ws) call → ∀ g, step call g = g))]
    else pure #[]
  let hstepA : Array Term ← if cfg.ghostFixed then pure #[← `(hstep)] else pure #[]
  let holdsLemma := loc (if cfg.ghostFixed then "holdsFn_of_tree_fixed_args" else "holdsFn_of_tree_args")
  `(theorem $holdsArgs {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : $contract = .ok c)
        (step : GhostStep) (ws : List Nat) (hl : ws.length = ($widths).length)
        (ha : ∀ a ∈ ws, a < 2 ^ 256)
        (hcl : SolidCore.Refinement.Generic.argsClean $widths ws = true)
        (hret : SolidCore.Refinement.Generic.CtorReturns $fuel $contract ws) $hstepB:bracketedBinder* :
        HoldsFn (solidCoreFromArgs callerAddress $fuel ws) c
          (SolidCore.Verify.VC.stageScope $fnId ($storageOf ws)) spec ctxOf step $specId := by
      obtain ⟨d, hd, hcov⟩ := $dep ws hl ha hcl hret
      have hmap := $eraseEq
      simp only [$eraseQ:ident, hc, Option.map_eq_some_iff, Prod.mk.injEq] at hmap
      obtain ⟨f, hf, hlen, hT⟩ := hmap
      exact $holdsLemma hd hcov (fn := $fnId) (ctx := ctx) (by decide) hf (by simpa [$fnId:ident] using hlen) hT
        (fun call h => by simp [ctxOf, ctx, h]) $hstepA* (by simpa [$fnId:ident] using $meetsId))

/-- The premise of a footprint row on a call's argument words, as a term over `args`:
`NestedFootprintSep 8192 idx ms ns args`. -/
def rowPremise (r : SolidCore.Spec.FootprintRow) (args : Term) : CommandElabM Term := do
  `(SolidCore.Spec.NestedFootprintSep $(num fixedCaller) $(← numList r.2.1) $(← numList r.2.2.1) $(← numList r.2.2.2) $args)

/-- **A function that reads mappings, of SolidCore's contract, under each call's premise**: `F_holds`,
`HoldsFnUnder` of the function's footprint premise on the call's argument words, from
`holdsFnUnder_of_tree_fixed` and `F_meets` (`TreeMeetsFixedOn` of the same premise). No global hash
premise: the premise is the call's own. -/
def holdsUnderCmd (cfg : Config) (f : Fn) (r : SolidCore.Spec.FootprintRow) : CommandElabM Syntax := do
  let contract := id' (cfg.namespace ++ `contract?)
  let fuel := id' (cfg.namespace ++ `fuel)
  let fnId := loc s!"fn_{f.fid}"
  let specId := loc s!"{f.fid}_spec"
  let eraseQ := loc s!"{f.fid}_erase?"
  let eraseEq := loc s!"{f.fid}_erase_eq"
  let holds := loc s!"{f.fid}_holds"
  let meetsId := loc s!"{f.fid}_meets"
  let callP ← rowPremise r (← `(SolidCore.Spec.callArgs call))
  let argsP ← rowPremise r (← `(args))
  `(theorem $holds {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : $contract = .ok c)
        (step : GhostStep) (hstep : ∀ call, SolidCore.Verify.VC.stageScope $fnId deployed call → ∀ g, step call g = g) :
        SolidCore.Spec.HoldsFnUnder (fun call => $callP) (solidCore $fuel) c
          (SolidCore.Verify.VC.stageScope $fnId deployed) spec ctxOf step $specId := by
      obtain ⟨dd, hdd⟩ := deploy_ok hc
      have hmap := $eraseEq
      simp only [$eraseQ:ident, hc, Option.map_eq_some_iff, Prod.mk.injEq] at hmap
      obtain ⟨f, hf, hlen, hT⟩ := hmap
      exact SolidCore.Spec.holdsFnUnder_of_tree_fixed (P := fun args => $argsP) hdd (fn := $fnId) (ctx := ctx)
        (by decide) hf (by simpa [$fnId:ident] using hlen) hT (fun call h => by simp [ctxOf, ctx, h]) hstep
        (by simpa [$fnId:ident] using $meetsId))

end

section
set_option hygiene false

/-- The canonical type checker on a source unit, its instance given explicitly. -/
def checkedOn (unit : Term) (cname : String) : CommandElabM Term :=
  `(@SolidCore.Solidity.TypeCheck.CheckedInput.contract SolidCore.Solidity.TypeCheck.SourceUnitAst
      SolidCore.Solidity.TypeCheck.checkedInputSourceUnit $unit $(Syntax.mkStrLit cname))

/-- `--loops`: the provenance literals and the kernel's checks that the spec module's bundle is this
run's export and the core module's contract is the canonical checker on this run's AST
(spec_connect.py's `fresh_block`). `exported` and `FreshSource.importedSourceUnit` are added before
these, as data. -/
def freshCmds (cfg : Config) (mod : Name) (fr : FreshInputs) (cname : String) : CommandElabM (Array Syntax) := do
  let contract := id' (cfg.namespace ++ `contract?)
  let bundle := id' cfg.bundle
  let us := usingIds cfg
  let freshUnit := id' (mod ++ `FreshSource ++ `importedSourceUnit)
  let onFresh ← checkedOn freshUnit cname
  let onEmpty ← checkedOn (← `(({ items := [] } : SolidCore.Solidity.SourceUnit))) cname
  let str (s : String) : Term := Syntax.mkStrLit s
  return #[
    ← `(/-- The SHA-256 of the source bytes this run hashed, exported and translated. -/
        def sourceSha256 : String := $(str fr.sourceSha256)),
    ← `(/-- The SHA-256 of the solar-verify binary that exported them. -/
        def exporterSha256 : String := $(str fr.exporterSha256)),
    ← `(def astToolSha256 : String := $(str fr.astToolSha256)),
    ← `(def astToolCacheSha256 : String := $(str fr.astToolCacheSha256)),
    ← `(def solcSha256 : String := $(str fr.solcSha256)),
    ← `(/-- The SHA-256 of the text of `exported`'s definition as solar-verify printed it. -/
        def exportedSha256 : String := $(str fr.exportedSha256)),
    ← `(/-- **The bundle is this run's export of the source bytes.** -/
        theorem spec_is_fresh : $bundle = exported := rfl),
    ← `(/-- **The checked contract is the front end's AST of the source bytes.** -/
        theorem source_is_fresh : $contract = $onFresh := rfl),
    ← `(/-- Whether the core module's checked contract is a contract, as the kernel evaluates it. -/
        def contractOk? : Bool := ($contract).isOk),
    ← `(kernel_rfl contractOk_eq contractOk? true using $us*),
    ← `(/-- Whether the canonical type checker gives a contract on a source unit without it. -/
        def emptyOk? : Bool := ($onEmpty).isOk),
    ← `(kernel_rfl emptyOk_eq emptyOk? false using $us*),
    ← `(/-- The equality tells source units apart. -/
        theorem source_is_fresh_discriminates : $contract ≠ $onEmpty := by
          intro h
          have hl := contractOk_eq
          have hr := emptyOk_eq
          unfold contractOk? at hl
          unfold emptyOk? at hr
          rw [h, hr] at hl
          exact Bool.false_ne_true hl)]

/-- `--loops`: `spec_source` and `receipt`. -/
def receiptCmds (cfg : Config) (manifest srcDef : Name) (cname : String) (mod : Name) : CommandElabM (Array Syntax) := do
  let contract := id' (cfg.namespace ++ `contract?)
  let bundle := id' cfg.bundle
  let man := id' manifest
  let src := id' srcDef
  let onFresh ← checkedOn (id' (mod ++ `FreshSource ++ `importedSourceUnit)) cname
  return #[
    ← `(theorem spec_source : ($man).source = $src ∧ ($man).sourceSha256 = sourceSha256 := ⟨rfl, rfl⟩),
    ← `(/-- **The receipt.** -/
        theorem receipt : $bundle = exported ∧ $contract = $onFresh ∧
            ($man).source = $src ∧ ($man).sourceSha256 = sourceSha256 :=
          ⟨spec_is_fresh, source_is_fresh, spec_source.1, spec_source.2⟩)]

/-- Every proof method must rule out successes promised for calls that
the function rejects because of their value. -/
def refusalCmd (mod bundleRef : Name) (f : Fn) : CommandElabM Syntax := do
  let specId := loc s!"{f.fid}_spec"
  let vr := loc s!"{f.fid}_value_refuses"
  let modSpec := id' (mod ++ `spec)
  let b := id' bundleRef
  -- The value refusal's simp set (spec_connect.py's `value_refuses`).
  let dsV ← lemmas #[specId, modSpec, b, ← `(Bundle.satAll), ← `(Bundle.sat), ← `(List.getElem_cons_zero),
    ← `(List.getElem_cons_succ), ← `(List.mem_cons), ← `(List.not_mem_nil), ← `(or_false), ← `(forall_eq_or_imp),
    ← `(forall_eq), ← `(SolidCore.Spec.eval), ← `(mkEnv), ← `(Env.cur), ← `(SolidCore.Spec.ctxAt),
    ← `(SolidCore.Spec.BinOp.apply), ← `(ofProp_ne_zero), ← `(decide_eq_true_eq)]
  `(theorem $vr : ValueRefuses spec $specId := by
      intro a v iargs pre hv0 hv hne hsat
      certify_vc [$dsV,*])

/-- Check the given tree against the function specification for every caller.
The caller must separately prove that the tree models this function. Source
erasure and translation validation share these obligations unchanged. -/
def fromTreeCmds (mod bundleRef : Name) (f : Fn) :
    CommandElabM (Array (String × Syntax)) := do
  let specId := loc s!"{f.fid}_spec"
  let treeFrom := loc s!"{f.fid}_tree_from"
  let meets0 := loc s!"{f.fid}_meets0_from"
  let succ := loc s!"{f.fid}_succeeds_from"
  let meetsF := loc s!"{f.fid}_meets_from"
  let modSpec := id' (mod ++ `spec)
  let b := id' bundleRef
  let n := num f.arity
  -- `certify_vc` introduces the caller of a goal from every caller (with `a % 2 ^ 256 = a`) itself.
  let ds ← lemmas #[treeFrom, specId, modSpec, b, ← `(SolidCore.Spec.ctxAt), ← `(ofProp_eq_zero)]
  let ds0 ← lemmas #[treeFrom, specId, ← `(SolidCore.Spec.FnSpec.noSucc), modSpec, b, ← `(SolidCore.Spec.ctxAt), ← `(ofProp_eq_zero)]
  let mut out : Array (String × Syntax) := #[]
  if f.nsi > 0 then
    out := out.push ("meets0_from", ← `(theorem $meets0 : TreeMeetsFrom spec ($specId).noSucc $n $treeFrom := by
        certify_meets [$ds0,*]))
    out := out.push ("succeeds_from", ← `(set_option linter.unusedTactic false in
      set_option linter.unreachableTactic false in
      set_option linter.unnecessarySeqFocus false in
      theorem $succ : ∀ a, a < 2 ^ 160 → a ≠ selfAddress →
          TreeSucceedsAt a spec $specId (ctxAt a 0) $n $treeFrom := by
        certify_meets [$ds,*]))
    out := out.push ("meets_from", ← `(theorem $meetsF : TreeMeetsFrom spec $specId $n $treeFrom :=
      fun a ha hne => treeMeetsFixedAt_of_succeeds ($meets0 a ha hne) ($succ a ha hne)))
  else
    out := out.push ("meets_from", ← `(theorem $meetsF : TreeMeetsFrom spec $specId $n $treeFrom := by
        certify_meets [$ds,*]))
  return out.push ("value_refuses", ← refusalCmd mod bundleRef f)

/-- `--any-caller`: `F_erase_from?`, its kernel check, and unless `tree_only` the spec from every
caller at every value (spec_connect.py's `from_block`); `F_tree_from` is added before, as data. -/
def fromCmds (cfg : Config) (mod : Name) (bundleRef : Name) (f : Fn) (payable : Bool)
    (ws : Option (List Nat)) (treeOnly : Bool) : CommandElabM (Array (String × Syntax)) := do
  let ns := cfg.namespace
  let contract := id' (ns ++ `contract?)
  let fuel := id' (ns ++ `fuel)
  let us := usingIds cfg
  let fnId := loc s!"fn_{f.fid}"
  let specId := loc s!"{f.fid}_spec"
  let treeFrom := loc s!"{f.fid}_tree_from"
  let eraseQ := loc s!"{f.fid}_erase_from?"
  let eraseEq := loc s!"{f.fid}_erase_from_eq"
  let meetsF := loc s!"{f.fid}_meets_from"
  let vr := loc s!"{f.fid}_value_refuses"
  let holdsF := loc s!"{f.fid}_holds_from"
  let pay : Term ← if payable then `(true) else `(false)
  let wsl : Term ← match ws with
    | none => `(none)
    | some l => do `(some $(← numList l))
  let n := num f.arity
  let mut out : Array (String × Syntax) := #[
    ("erase_from", ← `(def $eraseQ : Option (Nat × Option Tree × Bool × Option (List Nat)) :=
        match $contract:ident with
        | .ok c => (c.core.findFunctionBySelector? ($fnId).sel).map fun f =>
            (f.params.length, eraseFnSym (envOf c.core) $fuel f, f.payable, widthsOf f.params f.paramAbiCleanups)
        | .error _ => none)),
    ("erase_from_eq", ← `(kernel_rfl $eraseEq $eraseQ (some ($n, some $treeFrom, $pay, $wsl)) using $us*))]
  if treeOnly then return out
  out := out ++ (← fromTreeCmds mod bundleRef f)
  out := out.push ("holds_from", ← `(theorem $holdsF {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : $contract = .ok c)
        (step : GhostStep) (hstep : ∀ call, valueScope $fnId deployed call → ∀ g, step call g = g) :
        ∀ a, a < 2 ^ 160 → a ≠ selfAddress →
          HoldsFn (solidCoreFrom a $fuel) c (valueScope $fnId deployed) spec
            (SolidCore.Verify.AnyCaller.ctxOfCallFrom a) step $specId := by
      obtain ⟨dd, hdd⟩ := deploy_ok hc
      have hmap := $eraseEq
      simp only [$eraseQ:ident, hc, Option.map_eq_some_iff, Prod.mk.injEq] at hmap
      obtain ⟨f, hf, hlen, hT, hpay, hw⟩ := hmap
      exact holdsFn_of_tree_from hdd (by decide) hf (by simpa [$fnId:ident] using hlen) hT hw hpay hstep
        (by simpa [$fnId:ident] using $meetsF) $vr))
  return out

/-- `--loops`: the loop erasure's kernel check, `F_spec`, and unless `tree_only` `F_meets`'s
statement and `F_loop_spec` (spec_connect.py's `loop_block`); `F_tree` is added before, as data. -/
def loopCmds (cfg : Config) (f : Fn) (ws : List Nat) : CommandElabM (Array (String × Syntax)) := do
  let ns := cfg.namespace
  let contract := id' (ns ++ `contract?)
  let fuel := id' (ns ++ `fuel)
  let us := usingIds cfg
  let treeId := loc s!"{f.fid}_tree"
  let loopQ := loc s!"{f.fid}_loop?"
  let loopEq := loc s!"{f.fid}_loop_eq"
  let loopSpec := loc s!"{f.fid}_loop_spec"
  let meetsId := loc s!"{f.fid}_meets"
  let wsT ← numList ws
  let n := num f.arity
  let sel := num f.sel
  let i := num f.idx
  let meets := loc (if cfg.ghostFixed then "TreeMeetsFixed" else "TreeMeets")
  let ofCheck := id' (if cfg.ghostFixed then `TreeLoop.loopSpec_of_check_fixed else `TreeLoop.loopSpec_of_check)
  let mut out : Array (String × Syntax) := #[
    ("loop?", ← `(def $loopQ : Bool := TreeLoop.contractLoopCheck $contract $fuel $sel $n $wsT $treeId spec $i)),
    ("loop_eq", ← `(kernel_rfl $loopEq $loopQ true using $us*)),
    ("spec", ← specCmd f)]
  if cfg.treeOnly then return out
  out := out.push ("loop_spec", ← `(theorem $loopSpec {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : $contract = .ok c) :
        TreeLoop.LoopSpec c $fuel $sel $wsT $treeId spec :=
      $ofCheck hc $loopEq (by decide)
        (TreeLoop.meets_of_index (P := fun fs => $meets spec fs TreeLoop.ctx0 $n $treeId) $i
          (by decide) (by decide) $meetsId)))
  return out

/-- `--loops --while`: the tie of the obligation module's tree to `F_tree`, the export's check,
`F_spec` and unless `tree_only` `F_loop_spec` (spec_connect.py's `while_block`). -/
def whileCmds (cfg : Config) (f : Fn) (ws : List Nat) (wns : Name) : CommandElabM (Array (String × Syntax)) := do
  let ns := cfg.namespace
  let contract := id' (ns ++ `contract?)
  let us := usingIds cfg
  let treeId := loc s!"{f.fid}_tree"
  let treeEq := loc s!"{f.fid}_tree_eq"
  let whileQ := loc s!"{f.fid}_while?"
  let whileEq := loc s!"{f.fid}_while_eq"
  let loopSpec := loc s!"{f.fid}_loop_spec"
  let meetsId := loc s!"{f.fid}_meets"
  let te := id' (wns ++ `Te)
  let wsT ← numList ws
  let n := num f.arity
  let sel := num f.sel
  let i := num f.idx
  let meets := loc (if cfg.ghostFixed then "TreeMeetsFixed" else "TreeMeets")
  let ofCheck := id' (if cfg.ghostFixed then `Verify.LoopSource.Invariant.Final.whileSpec_of_check_fixed
    else `Verify.LoopSource.Invariant.Final.whileSpec_of_check)
  let mut out : Array (String × Syntax) := #[
    ("tree_eq", ← `(theorem $treeEq : $te = $treeId := rfl)),
    ("while?", ← `(def $whileQ : Bool := Verify.LoopSource.Invariant.Final.whileSpecCheck $contract $sel spec $i)),
    ("while_eq", ← `(kernel_rfl $whileEq $whileQ true using $us*)),
    ("spec", ← specCmd f)]
  if cfg.treeOnly then return out
  out := out.push ("loop_spec", ← `(theorem $loopSpec :
        Verify.LoopSource.Invariant.Final.WhileSpec $contract $sel $n $wsT $te spec := by
      rw [$treeEq:ident]
      exact $ofCheck (by decide) $whileEq
        (TreeLoop.meets_of_index (P := fun fs => $meets spec fs TreeLoop.ctx0 $n $treeId) $i
          (by decide) (by decide) $meetsId)))
  return out

/-- `--loops --ctor-args`: the constructor's section (spec_connect.py's `ctor_section`): its erasure
stated of the core module's contract by the kernel (`shape_eq`), the deployment for every argument
list (`deployed_of`), the contract's check and the constructor's return on every argument list of
clean words. `ctorTree` and `ctorWrites` are added before, as data. -/
def ctorSectionCmds (cfg : Config) (widths : List Nat) : CommandElabM (Array (String × Syntax)) := do
  let ns := cfg.namespace
  let contract := id' (ns ++ `contract?)
  let fuel := id' (ns ++ `fuel)
  let us := usingIds cfg
  let wsT ← numList widths
  return #[
    ("ctorWidths", ← `(/-- The constructor parameters' bounds (the largest clean word of each), as SolidCore's check reads them. -/
        def ctorWidths : List Nat := $wsT)),
    ("storageOf", ← `(/-- What the constructor leaves in storage on the argument words `ws`. -/
        def storageOf (ws : List Nat) : List (Nat × Nat) := SolidCore.Refinement.Generic.storageOf ctorWrites ws)),
    ("shapeV", ← `(/-- Whether the core module's constructor erases, at its fuel, to `ctorTree` with `ctorWrites`. -/
        def shapeV : Option Bool :=
          (SolidCore.Refinement.Generic.ctorShapeOf $fuel $contract:ident ctorWidths ctorTree ctorWrites).map Prod.snd)),
    ("shape_eq", ← `(kernel_rfl shape_eq shapeV (some true) using $us*)),
    ("deployed_of", ← `(/-- **The deployment for every argument list** on which the constructor returns, and its return
        wherever its erasure's leaf is normal. -/
        theorem deployed_of {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : $contract:ident = .ok c) :
            (∀ ws, ws.length = ctorWidths.length → (∀ a ∈ ws, a < 2 ^ 256) →
                SolidCore.Refinement.Generic.argsClean ctorWidths ws = true →
                SolidCore.Refinement.Generic.CtorReturns $fuel $contract:ident ws →
                ∃ d, SolidCore.Refinement.Generic.Loop.LoadDeployed $fuel c ws d ∧
                  ∀ σ, SolidCore.Refinement.Generic.Covers (storageOf ws) σ → SolidCore.Refinement.Generic.Loop.CoversLoad d σ) ∧
              (∀ ws, ws.length = ctorWidths.length → (∀ a ∈ ws, a < 2 ^ 256) →
                SolidCore.Refinement.Generic.argsClean ctorWidths ws = true →
                SolidCore.Refinement.Generic.normalAt ctorTree ws = true →
                SolidCore.Refinement.Generic.CtorReturns $fuel $contract:ident ws) :=
          SolidCore.Refinement.Generic.deployed_of_ctorShapeOf_snd shape_eq hc)),
    ("checks", ← `(/-- The core module's contract checks. -/
        theorem checks : ∃ c, $contract:ident = .ok c := by
          have h := shape_eq
          unfold shapeV at h
          revert h
          cases $contract:ident with
          | error e => intro h; simp [SolidCore.Refinement.Generic.ctorShapeOf] at h
          | ok c => intro _; exact ⟨c, rfl⟩)),
    ("returns", ← `(/-- **The constructor returns on every argument list of clean words** (its erasure is one normal leaf). -/
        theorem returns (ws : List Nat) (hl : ws.length = ctorWidths.length) (ha : ∀ a ∈ ws, a < 2 ^ 256)
            (hcl : SolidCore.Refinement.Generic.argsClean ctorWidths ws = true) :
            SolidCore.Refinement.Generic.CtorReturns $fuel $contract:ident ws := by
          obtain ⟨c, hc⟩ := checks
          exact (deployed_of hc).2 ws hl ha hcl rfl))]

/-- `--loops --ctor-args`: a loop function's spec of the contract deployed with every argument list,
from its `_loop_spec` (spec_connect.py's `loop_args_block`, Verify/Spec/TreeLoopArgs.lean). -/
def loopArgsCmd (cfg : Config) (f : Fn) (ws : List Nat) : CommandElabM Syntax := do
  let ns := cfg.namespace
  let contract := id' (ns ++ `contract?)
  let fuel := id' (ns ++ `fuel)
  let holdsArgs := loc s!"{f.fid}_holds_args"
  let specId := loc s!"{f.fid}_spec"
  let loopSpec := loc s!"{f.fid}_loop_spec"
  let wsT ← numList ws
  `(theorem $holdsArgs {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : $contract:ident = .ok c)
        (ws : List Nat) (hl : ws.length = ctorWidths.length) (ha : ∀ a ∈ ws, a < 2 ^ 256)
        (hcl : SolidCore.Refinement.Generic.argsClean ctorWidths ws = true)
        (hret : SolidCore.Refinement.Generic.CtorReturns $fuel $contract:ident ws) :
        HoldsFn (solidCoreFromArgs callerAddress $fuel ws) c (TreeLoop.loopScope $(num f.sel) $wsT (storageOf ws))
          spec SolidCore.Refinement.Shapes.ctxOfCall SolidCore.Refinement.Shapes.idStep $specId := by
      obtain ⟨d, hd, hcov⟩ := (deployed_of hc).1 ws hl ha hcl hret
      exact TreeLoop.holdsFn_of_loopSpec_args ($loopSpec hc) (by decide) hd hcov (List.getElem_mem _))

/-- `--loops --ctor-args`: `validArgs ws` (every connected function's calls from storage covering what
the constructor leaves on `ws`), `holds_args` (the whole exported spec of the deployed contract on
them, for every argument list on which the constructor returns) and `nonvac_args` (a valid call
meeting a function spec's precondition), spec_connect.py's `aggregate_block`. `fs` are the connected
functions, every function spec of the bundle in order (the caller refuses otherwise). -/
def aggregateCmds (cfg : Config) (fs : Array Fn) : CommandElabM (Array (String × Syntax)) := do
  let ns := cfg.namespace
  let contract := id' (ns ++ `contract?)
  let fuel := id' (ns ++ `fuel)
  let n := fs.size
  -- Each function's scope (a predicate on calls) and the lemma that its calls have its selector.
  let scopes ← fs.mapM fun f => do
    match f.ws with
    | some ws => do
      let sc ← `(TreeLoop.loopScope $(num f.sel) $(← numList ws) (storageOf ws))
      let lem ← `((TreeLoop.selectorOf_loopScope (sel := $(num f.sel)) (by decide)))
      pure (sc, lem)
    | none => do
      let fnId := loc s!"fn_{f.fid}"
      let sc ← `(SolidCore.Verify.VC.stageScope $fnId (storageOf ws))
      let lem ← `((TreeLoop.selectorOf_stageScope (fn := $fnId) (by decide)))
      pure (sc, lem)
  let rec disj (k : Nat) (fuelK : Nat) : CommandElabM Term := do
    match fuelK with
    | 0 => `(True)
    | fuelK + 1 =>
      let sc := scopes[k]!.1
      if k + 1 ≥ n then `($sc call) else
      let rest ← disj (k + 1) fuelK
      `($sc call ∨ ($rest))
  let own (f : Fn) : CommandElabM Term := do
    let holdsArgs := loc s!"{f.fid}_holds_args"
    if f.ws.isSome then `(($holdsArgs hc ws hl ha hcl hret))
    else if cfg.ghostFixed then `(($holdsArgs hc SolidCore.Refinement.Shapes.idStep ws hl ha hcl hret (fun _ _ _ => rfl)))
    else `(($holdsArgs hc SolidCore.Refinement.Shapes.idStep ws hl ha hcl hret))
  let rec term (j k : Nat) (fuelK : Nat) : CommandElabM Term := do
    match fuelK with
    | 0 => `(True.intro)
    | fuelK + 1 =>
      let part ← match k == j, fs[j]? with
        | true, some f => own f
        | _, _ => `((TreeLoop.holdsFn_of_sel_ne $(scopes[k]!.2) (by decide)))
      if k + 1 ≥ n then pure part else
      let sc := scopes[k]!.1
      let rest ← disj (k + 1) n
      let tail ← term j (k + 1) fuelK
      `((TreeLoop.HoldsFn.or (V₁ := $sc) (V₂ := fun call => $rest) $part $tail))
  let d0 ← disj 0 n
  -- The case of each index, then the indices past the bundle's specs.
  let rec chain (j : Nat) (fuelK : Nat) : CommandElabM (TSyntax `tactic) := do
    match fuelK with
    | 0 => `(tactic| certify_vc)
    | fuelK + 1 =>
      let some fj := fs[j]? | `(tactic| certify_vc)
      let specId := loc s!"{fj.fid}_spec"
      let t ← term j 0 n
      let rest ← chain (j + 1) fuelK
      `(tactic| cases i with
        | zero =>
          change HoldsFn (solidCoreFromArgs callerAddress $fuel ws) c (fun call => $d0)
            spec SolidCore.Refinement.Shapes.ctxOfCall SolidCore.Refinement.Shapes.idStep $specId
          exact $t
        | succ i => $rest:tactic)
  let cases ← chain 0 (n + 1)
  -- The witness: the first loop function, else the first function.
  let wj := (fs.findIdx? (·.ws.isSome)).getD 0
  let some w := fs[wj]? | throwError "certify_spec: no function to witness the premises"
  let wn := num w.arity
  let wsel := num w.sel
  let vbody : Term ← match w.ws with
    | some _ => `(⟨SolidCore.Refinement.Shapes.zeros (storageOf ws), List.replicate $wn 0, (by simp),
        (fun a ha => by rw [(List.mem_replicate.mp ha).2]; decide), (by decide),
        SolidCore.Refinement.Shapes.covers_zeros _, rfl⟩)
    | none =>
      let fnId := loc s!"fn_{w.fid}"
      `(⟨SolidCore.Refinement.Shapes.zeros (storageOf ws), SolidCore.Refinement.Shapes.covers_zeros _, $fnId,
        List.mem_singleton_self _, List.replicate $wn 0, List.length_replicate,
        (fun a ha => by rw [(List.mem_replicate.mp ha).2]; decide), rfl⟩)
  let wpath0 : Term ← if wj + 1 < n then `(Or.inl $vbody) else pure vbody
  let mut wpath := wpath0
  for _ in [0:wj] do wpath ← `(Or.inr $wpath)
  return #[
    ("validArgs", ← `(/-- **The valid calls for the argument words `ws`**: each connected function's calls (no value)
        from any storage covering what the constructor leaves on `ws`. -/
        def validArgs (ws : List Nat) : SolarTV.Call → Prop := fun call => $d0)),
    ("holds_args", ← `(/-- **The whole exported spec holds of the contract deployed with every argument list** on which
        the constructor returns, on `validArgs ws`: each function spec on its own function's calls, and
        vacuously on another selector's. -/
        theorem holds_args {c : SolidCore.Solidity.TypeCheck.CheckedContract} (hc : $contract:ident = .ok c)
            (ws : List Nat) (hl : ws.length = ctorWidths.length) (ha : ∀ a ∈ ws, a < 2 ^ 256)
            (hcl : SolidCore.Refinement.Generic.argsClean ctorWidths ws = true)
            (hret : SolidCore.Refinement.Generic.CtorReturns $fuel $contract:ident ws) :
            SolidCore.Spec.Holds (solidCoreFromArgs callerAddress $fuel ws) c (validArgs ws) spec
              SolidCore.Refinement.Shapes.ctxOfCall SolidCore.Refinement.Shapes.idStep := by
          refine SolidCore.Refinement.Shapes.holds_of_getElem ?_
          intro i hi
          $cases:tactic)),
    ("nonvac_args", ← `(/-- **Non-vacuity of the premises**: for every argument list, a function's call on zero
        words with no value, from what the constructor leaves written with 0, is a valid call meeting its
        function spec's precondition (in the fixed frame). -/
        theorem nonvac_args (ws : List Nat) :
            ∃ call, validArgs ws call ∧ ∃ fs ∈ spec.spec.specs, ∃ (args : List Int) (pre : SolidCore.Spec.State),
              SolidCore.Spec.Pre spec fs (SolidCore.Refinement.Shapes.ctxOfCall call) pre call args := by
          let wcall : SolarTV.Call := ⟨SolidCore.Refinement.Abi.calldata $wsel (List.replicate $wn 0), 0,
            SolidCore.Refinement.Shapes.zeros (storageOf ws)⟩
          have hv : validArgs ws wcall := $wpath
          have hp : SolidCore.Spec.Pre spec (spec.spec.specs[$(num w.idx)]'(by decide))
              (SolidCore.Refinement.Shapes.ctxOfCall wcall) ⟨fun _ => 0, SolidCore.Spec.Ghost.zero, 0⟩ wcall
              (List.replicate $wn 0) := by
            certify_vc
          exact ⟨wcall, hv, _, List.getElem_mem _, _, _, hp⟩))]

end

/-! ## Refutations -/

section
set_option hygiene false

/-- The storage of a proposal, as a function. -/
def storeTerm (ps : List (Nat × Nat)) : CommandElabM Term := do
  `(fun k => (($(← pairList ps) : List (Nat × Nat)).lookup k).getD 0 % 2 ^ 256)

/-- The simp set of a refutation (spec_connect.py's `refutation_block`). -/
def refuteLemmas (mod bundleRef : Name) (fid : Option String) (value : Bool) (tree : Bool) :
    CommandElabM (Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",") := do
  let mut ts : Array Syntax := #[]
  if let some fid := fid then
    if tree then ts := ts.push (loc s!"{fid}_tree")
    ts := ts.push (loc s!"{fid}_spec")
  ts := ts ++ (#[id' (mod ++ `spec), id' bundleRef, ← `(SolidCore.Spec.FnSpec.noSucc), id' (mod ++ `ctx)] : Array Syntax)
  if value then ts := ts.push (← `(SolidCore.Spec.ctxAt))
  ts := ts ++ (#[← `(decodeWords), ← `(Ty.ofWord), ← `(Post), ← `(Tree.eval), ← `(WExpr.eval), ← `(Res.obs),
    ← `(Bundle.satAll), ← `(Bundle.sat), ← `(eval), ← `(BinOp.apply), ← `(ofProp), ← `(mkEnv), ← `(Env.cur),
    ← `(SolidCore.Spec.slotOf), ← `(Ty.ofBits), ← `(toWord), ← `(List.lookup)] : Array Syntax)
  -- The constructor route's slot reader, where the module imports it (`Certify.SpecConnect.Ctor`):
  -- this module does not, so that a run on the shape's call route can import it.
  if (← getEnv).contains `SolidCore.Refinement.Generic.slotOf then
    ts := ts.push (← `(SolidCore.Refinement.Generic.slotOf))
  lemmas ts

/-- The statement and proof of the refutation of a proposal for `f` (`none`: the invariants on the
deployed storage), and its name. -/
def refutation (mod bundleRef : Name) (f : Option Fn) (p : SpecConnectSearch.Proposal) :
    CommandElabM (Name × Term × TSyntax `tactic) := do
  match f, p with
  | none, _ =>
    let ds ← refuteLemmas mod bundleRef none false false
    return (`invariants_initial_refuted,
      ← `(¬ spec.satAll spec.spec.invariants
          (mkEnv ctx [] [] ⟨fun k => (deployed.lookup k).getD 0 % 2 ^ 256, SolidCore.Spec.Ghost.zero, ctx.timestamp⟩
            ⟨fun k => (deployed.lookup k).getD 0 % 2 ^ 256, SolidCore.Spec.Ghost.zero, ctx.timestamp⟩)),
      ← `(tactic| certify_vc [deployed, $ds,*]))
  | some f, .unsat =>
    let ds ← refuteLemmas mod bundleRef f.fid false false
    let specId := loc s!"{f.fid}_spec"
    return (Name.mkSimple s!"{f.fid}_requires_unsat",
      ← `(∀ (c : Ctx) (iargs : List Int) (pre : State), ¬ spec.satAll ($specId).requires (mkEnv c iargs [] pre pre)),
      ← `(tactic| (intro c iargs pre h; certify_vc [$ds,*])))
  | some f, .value ia ps =>
    let ds ← refuteLemmas mod bundleRef f.fid true false
    let specId := loc s!"{f.fid}_spec"
    let st ← storeTerm ps
    return (Name.mkSimple s!"{f.fid}_value_refuses_refuted",
      ← `(¬ ValueRefuses spec $specId),
      ← `(tactic| (intro h; refine h 0x2000 1 $(← intList ia) ⟨$st, SolidCore.Spec.Ghost.zero, 1⟩ (by decide) (by decide) ?_ ?_; all_goals certify_vc [$ds,*])))
  | some f, .call kind a ia ps =>
    let ds ← refuteLemmas mod bundleRef f.fid false true
    let specId := loc s!"{f.fid}_spec"
    let treeId := loc s!"{f.fid}_tree"
    let st ← storeTerm ps
    let aT ← numList a
    let iaT ← intList ia
    let n := num f.arity
    if kind == "succeeds" then
      return (Name.mkSimple s!"{f.fid}_succeeds_refuted",
        ← `(¬ TreeSucceeds spec $specId ctx $n $treeId),
        ← `(tactic| (refine Certify.SpecConnect.not_treeSucceeds_of $aT $st $iaT ⟨$st, SolidCore.Spec.Ghost.zero, ctx.timestamp⟩ rfl (by decide) (fun _ => Nat.mod_lt _ (by decide)) ?_ rfl (le_refl _) ?_ ?_ ?_ ?_; all_goals certify_vc [$ds,*])))
    let specT : Term ← if f.nsi > 0 then `(($specId).noSucc) else pure specId
    let thm := if f.nsi > 0 then s!"{f.fid}_meets0_refuted" else s!"{f.fid}_meets_refuted"
    return (Name.mkSimple thm,
      ← `(¬ TreeMeetsFixed spec $specT ctx $n $treeId),
      ← `(tactic| (refine Certify.SpecConnect.not_treeMeetsFixed_of $aT $st $iaT ⟨$st, SolidCore.Spec.Ghost.zero, ctx.timestamp⟩ rfl (by decide) (fun _ => Nat.mod_lt _ (by decide)) ?_ rfl (le_refl _) ?_ ?_ ?_; all_goals certify_vc [$ds,*])))

end

/-- What a refutation refutes, as spec_connect.py named it (`refuted_name`). -/
def refutedWhat (f : Option Fn) (p : SpecConnectSearch.Proposal) : String :=
  match f, p with
  | none, _ => "invariant: the invariants fail in the initial state"
  | some f, .unsat => s!"vacuous: {f.fid}: its requires clauses admit no call"
  | some f, .value .. => s!"{f.fid}_succeeds0"
  | some f, .call "succeeds" .. => s!"{f.fid}_succeeds"
  | some f, .call .. => if f.nsi > 0 then s!"{f.fid}_meets0" else s!"{f.fid}_meets"

def proposalJson : SpecConnectSearch.Proposal → Json
  | .call k a ia ps => Json.mkObj [("kind", k), ("args", toJson a), ("decodedArgs", toJson ia), ("storage", toJson ps)]
  | .value ia ps => Json.mkObj [("kind", "value"), ("value", 1), ("decodedArgs", toJson ia), ("storage", toJson ps)]
  | .unsat => Json.mkObj [("kind", "unsat")]

/-- The kind order of spec_connect.py's verdict. -/
def proposalOrder : SpecConnectSearch.Proposal → Nat
  | .unsat => 0
  | .call "succeeds" .. => 3
  | .call .. => 2
  | .value .. => 4

/-! ## The run -/

/-- Log every failure as an error, and write the verdict where the configuration says. -/
def finish (cfg : Config) (mod : Name) (proved : Array String) (receipt : Option Json) : RunM Unit := do
  -- A run that proves no theorem is never a success: it is refused.
  if (← get).failures.isEmpty && (← get).refuted.isEmpty && proved.isEmpty then
    fail "*" "spec" "refused (unproved): the run proved no theorem"
  let s ← get
  let ok0 := s.failures.isEmpty && s.refuted.isEmpty
  modify fun s => { s with proved := if ok0 then proved else #[], finished := true }
  for f in (if s.log then s.failures else #[]) do
    let goal := f.goal.map (s!"\n" ++ ·) |>.getD ""
    logError m!"certify_spec: {f.function}: {f.obligation}: {f.reason}{goal}"
  for r in (if s.log then s.refuted else #[]) do
    logError m!"certify_spec: REJECTED: {r}"
  let ok := s.failures.isEmpty && s.refuted.isEmpty
  let pr : Array String := if ok then proved else #[]
  let v : Verdict := ⟨ok, mod.toString, pr, s.failures, s.refuted, s.unchecked, receipt⟩
  if let some out := cfg.output then
    IO.FS.writeFile out ((toJson v).pretty ++ "\n")

/-- spec_connect.py's `loop_refusal`. -/
def loopRefusal (cfg : Config) (nsi : Nat) (n : Nat) (tree : SolidCore.Refinement.Generic.Tree)
    (specSl : List Nat × List Nat) : Option String :=
  if cfg.anyCaller then some "a loop function: the loop route states the fixed caller's calls only (selCall)"
  else if n > 8 then some "a loop function with more than eight parameters"
  else if cfg.treeOnly then none
  else if nsi > 0 then some "a loop function with succeeds-if conditions, which the loop bridge does not prove"
  else match treeSlots tree with
    | some ([], []) => if specSl.1.isEmpty && specSl.2.isEmpty then none
      else some "a loop function that reads mappings, which the loop bridge does not prove"
    | _ => some "a loop function that reads mappings, which the loop bridge does not prove"

/-- spec_connect.py's `any_caller_refusal`. -/
def anyCallerRefusal (sym : Option SymProbe) (slots : List Nat × List Nat) (treeOnly : Bool) : Option String :=
  match sym with
  | none | some .missing => some "no function of its selector"
  | some .noErase => some "outside the generic source stage for every caller (eraseFnSym)"
  | some (.tree payable ws _) =>
    if treeOnly then none
    else if payable then some "payable: a call with value runs its tree, which holdsFn_of_tree_from does not cover"
    else if ws.isNone then some "its argument widths are not known (widthsOf)"
    else if !slots.1.isEmpty || !slots.2.isEmpty then some "reads mappings, which the every-caller proof does not cover yet"
    else none

def treeTy : Expr := mkConst ``SolidCore.Refinement.Generic.Tree

/-- A string literal's value. -/
def strValue? (e : Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | _ => none

set_option hygiene false in
/-- The run of `certify_spec M from cfg`. -/
def runSpecBody (mod : Name) (cfg : Config) : RunM Unit := do
  let env ← getEnv
  let ns := cfg.namespace
  let G := "*"
  let refuse (why : String) : RunM Unit := fail G "spec" why
  let ctorArgs := cfg.ctorArgs.getD (env.contains (ns ++ `ctorWidths) && env.contains (ns ++ `deployed_of))
  let whileNames := cfg.whiles.map (·.name)
  if !cfg.whiles.isEmpty && !cfg.loops then refuse "--while needs --loops"; return
  if whileNames.toList.eraseDups.length != whileNames.size then refuse "--while names a function twice"; return
  if ctorArgs && (cfg.anyCaller || cfg.treeOnly || !cfg.whiles.isEmpty) then
    refuse "refused: --ctor-args states the spec for the fixed caller only, not with --any-caller, --tree-only or --while"
    return
  let unroll := cfg.imports.contains `Verify.Generic.UnrollSpec
  if unroll && (cfg.loops || cfg.anyCaller || !cfg.whiles.isEmpty) then
    refuse "unrolled loops are connected for the fixed caller, without --loops or --while"; return
  for c in #[ns ++ `contract?, ns ++ `fuel, cfg.bundle] do
    unless env.contains c do refuse s!"unknown constant {c} (the module must import the core and spec modules)"; return
  let probeFn := if unroll then `Certify.SpecConnect.probeUnroll else ``Certify.SpecConnect.probe
  unless env.contains probeFn do refuse s!"{probeFn} is not imported (Certify.SpecConnect.ProbeUnroll)"; return
  let contractE := Lean.mkConst (ns ++ `contract?)
  let fuelE := Lean.mkConst (ns ++ `fuel)
  let bundleE := Lean.mkConst cfg.bundle
  let pr : Except String Probe ← liftM (m := CommandElabM) <| liftTermElabM <|
    evalT _ (mkAppN (Lean.mkConst probeFn) #[contractE, fuelE, bundleE])
  let pr ← match pr with
    | .error e => refuse e; return
    | .ok p => pure p
  if pr.deployed.isNone && !cfg.loops && !ctorArgs then
    refuse "the constructor does not deploy without logs: deployed none"; return
  let deployed := if ctorArgs then none else pr.deployed
  let specSl ← if cfg.specSlots || cfg.loops then liftM (m := CommandElabM) <| liftCoreM <| specSlots cfg.bundle
    else pure ([], [])
  -- --loops: the provenance gate on the data the driver gave.
  let mut srcDef : Option (Name × String) := none
  if cfg.loops then
    let some fr := cfg.fresh | refuse "the exported spec: --loops needs the provenance inputs (fresh)"; return
    let pre := "the exported spec: "
    if pr.specName != pr.contractName then
      refuse s!"{pre}the bundle is the export of `{pr.specName}`, not of the checked contract `{pr.contractName}`"; return
    let manName := cfg.bundle.getPrefix ++ `manifest
    unless env.contains manName do refuse s!"{pre}the exported spec module has no manifest with its source and SHA-256"; return
    let man : SolidCore.Spec.Manifest ← liftM (m := CommandElabM) <| liftTermElabM <| evalT _ (Lean.mkConst manName)
    let src := man.source
    if src.isEmpty || src.startsWith "/" || (src.splitOn "/").contains ".." || src.contains '\\' then
      refuse s!"{pre}the export's source {src} is not a relative path inside the checkout"; return
    let core := if cfg.coreModule.isAnonymous then none else env.getModuleIdx? cfg.coreModule
    let closure : NameSet := match core with
      | none => env.header.moduleNames.foldl (·.insert ·) {}
      | some _ => Id.run do
        let mut seen : NameSet := {}
        let mut todo := [cfg.coreModule]
        while !todo.isEmpty do
          let m := todo.head!
          todo := todo.tail!
          if seen.contains m then continue
          seen := seen.insert m
          if let some i := env.getModuleIdx? m then
            for imp in env.header.moduleData[i.toNat]!.imports do todo := imp.module :: todo
        return seen
    let sources := env.constants.toList.filterMap fun (n, ci) =>
      if n.componentsRev.head? == some `importedSourceName then
        match env.getModuleIdxFor? n with
        | some i => if closure.contains (env.header.moduleNames[i.toNat]!) then
            (ci.value?.bind strValue?).map (n, ·) else none
        | none => none
      else none
    if sources.length != 1 then
      refuse s!"{pre}the core module's imports define no single importedSourceName ({sources.length} found), so the contract's source file is not known"; return
    let (sdef, sval) := sources.head!
    if sval != src then refuse s!"{pre}the export is of {src}, but the contract was imported from {sval}"; return
    if fr.source != src then refuse s!"{pre}the driver hashed {fr.source}, not the export's {src}"; return
    if fr.sourceSha256 != man.sourceSha256 then
      refuse s!"{pre}{src} has SHA-256 {fr.sourceSha256}, not the export's {man.sourceSha256}"; return
    unless env.contains fr.exportedBundle do refuse s!"{pre}this run's export {fr.exportedBundle} is not imported"; return
    unless env.contains (fr.freshSource ++ `importedSourceUnit) do
      refuse s!"{pre}this run's AST {fr.freshSource}.importedSourceUnit is not imported"; return
    let same ← liftM (m := CommandElabM) <| liftTermElabM <| withTransparency .all <|
      isDefEq (Lean.mkConst cfg.bundle) (Lean.mkConst fr.exportedBundle)
    unless same do refuse s!"{pre}the bundle is not solar-verify's export of {src} in this run"; return
    srcDef := some (sdef, sval)
  -- The every-caller, loop and while probes.
  let syms : List (String × SymProbe) ← if cfg.anyCaller then
      liftM (m := CommandElabM) <| liftTermElabM <| evalT _ (mkAppN (Lean.mkConst ``Certify.SpecConnect.symProbe) #[contractE, fuelE, bundleE])
    else pure []
  if cfg.loops && !env.contains `Certify.SpecConnect.loopProbe then
    refuse "Certify.SpecConnect.loopProbe is not imported (Certify.SpecConnect.ProbeLoop)"; return
  -- --loops --ctor-args: the constructor's erasure, which this module states (spec_connect.py's
  -- --ctor-json, computed here by the probe loop_final.py ran).
  let mut ctorSec : Option CtorProbe := none
  if cfg.loops && ctorArgs then
    unless env.contains `Certify.SpecConnect.ctorProbe do
      refuse "Certify.SpecConnect.ctorProbe is not imported (Certify.SpecConnect.Ctor)"; return
    let r : Except String CtorProbe ← liftM (m := CommandElabM) <| liftTermElabM <|
      evalT _ (mkAppN (Lean.mkConst `Certify.SpecConnect.ctorProbe) #[contractE, fuelE])
    match r with
    | .error why => refuse s!"refused: --loops --ctor-args needs the constructor's erasure: {why}"; return
    | .ok cp => ctorSec := some cp
  let loopsP : List (String × LoopProbe) ← if cfg.loops then
      liftM (m := CommandElabM) <| liftTermElabM <| evalT _ (mkAppN (Lean.mkConst `Certify.SpecConnect.loopProbe) #[contractE, fuelE, bundleE])
    else pure []
  let mut whiled : List (String × WhileProbe) := []
  for w in cfg.whiles do
    unless env.contains `Certify.SpecConnect.whileProbe do
      refuse "Certify.SpecConnect.whileProbe is not imported (Certify.SpecConnect.ProbeLoop)"; return
    unless env.contains (w.ns ++ `wd) do refuse s!"{w.ns}.wd is not imported ({w.module})"; return
    let r : Option WhileProbe ← liftM (m := CommandElabM) <| liftTermElabM <|
      evalT _ (mkAppN (Lean.mkConst `Certify.SpecConnect.whileProbe) #[contractE, fuelE, bundleE, toExpr w.name, mkConst (w.ns ++ `wd)])
    if let some r := r then whiled := (w.name, r) :: whiled
  -- The functions, and what is refused (spec_connect.py's main loop).
  let only := cfg.only
  -- The key positions of each function spec (its address parameters), for the footprint rows.
  let keys : List (List Nat) ← liftM (m := CommandElabM) <| liftTermElabM <|
    evalT _ (mkApp (Lean.mkConst ``Certify.SpecConnect.keyPositions) bundleE)
  let names := pr.fns.map (·.1)
  -- An --only entry that names no function spec of the bundle selects nothing: refused, by name.
  if let some o := only.find? (!names.contains ·) then
    refuse s!"refused (unproved): --only names {o}, which is not a function spec of the bundle (its function specs: {names})"
    return
  let dups := if cfg.loops then (names.filter fun n => names.count n > 1).eraseDups else []
  let mut fns : Array Fn := #[]
  let mut refused : Array (String × String) := #[]
  for name in dups do
    if only.isEmpty || only.contains name then
      refused := refused.push (name, "several function specs share the name (overloads), which --loops keys by name")
  let mut k := 0
  for (name, fp) in pr.fns do
    let idx := k
    k := k + 1
    if (!only.isEmpty && !only.contains name) || dups.contains name then continue
    match fp with
    | .missing => refused := refused.push (name, "no function of its selector")
    | .noErase arity =>
      if !cfg.loops then refused := refused.push (name, "outside the generic source stage"); continue
      if let some w := cfg.whiles.find? (·.name == name) then
        match whiled.lookup name with
        | none => refused := refused.push (name, "the probe printed no while erasure")
        | some .missing => refused := refused.push (name, "no function of its selector")
        | some .noWidths => refused := refused.push (name, "outside the generic source stage, and the while route needs uint or address arguments (widthsOf)")
        | some .returns => refused := refused.push (name, "outside the generic source stage, and the while route needs word returns (wordBinding)")
        | some .noWhile => refused := refused.push (name, "outside the generic source stage, and the while erasure with the obligation module's loop data gives no tree (whileOf)")
        | some (.tree nsi sel ws n t) =>
          if n != arity then
            refused := refused.push (name, s!"the while erasure's arity {n} is not the function's {arity}")
          else match loopRefusal cfg nsi arity t specSl with
            | some why => refused := refused.push (name, why.replace "loop bridge" "while bridge")
            | none => fns := fns.push { idx, name, fid := ident name, arity, sel, tree := t, ws := some ws, whileNs := some w.ns }
        continue
      match (loopsP.lookup name : Option LoopProbe) with
      | none => refused := refused.push (name, "outside the generic source stage, and the probe printed no loop erasure")
      | some LoopProbe.noWidths => refused := refused.push (name, "outside the generic source stage, and the loop route needs uint or address arguments (widthsOf)")
      | some .returns => refused := refused.push (name, "outside the generic source stage, and the loop route needs word returns (wordBinding)")
      | some .noLoop => refused := refused.push (name, "outside the generic source stage and the loop erasure (eraseLoopStmt: not one counted loop)")
      | some (.tree nsi sel ws t) =>
        match loopRefusal cfg nsi arity t specSl with
        | some why => refused := refused.push (name, why)
        | none => fns := fns.push { idx, name, fid := ident name, arity, sel, tree := t, ws := some ws }
    | .tree arity nsi sel t =>
      if deployed.isNone && !ctorArgs then
        refused := refused.push (name, "the constructor does not deploy without logs, which _holds needs: deployed none"); continue
      if arity > 8 then refused := refused.push (name, "more than eight parameters"); continue
      let some slots := fnSlots t specSl | refused := refused.push (name, "hashes a key into a slot that is not a literal"); continue
      let row := footprintRow? sel (keys[idx]?.getD []) slots
      if row.isSome && !cfg.ghostFixed && !cfg.treeOnly then
        refused := refused.push (name, "reads mappings, which the footprint route proves only with --ghost-fixed"); continue
      if row.isSome && !cfg.treeOnly && (ctorArgs || unroll) then
        refused := refused.push (name, "reads mappings: each call's footprint premise is stated for the fixed caller, without constructor arguments or unrolled loops"); continue
      let sym := syms.lookup name
      if cfg.anyCaller then
        if let some why := anyCallerRefusal sym slots cfg.treeOnly then refused := refused.push (name, why); continue
      let symT := match sym with
        | some (.tree p ws t') => some (p, ws, t')
        | _ => none
      fns := fns.push { idx, name, fid := ident name, arity, sel, tree := t, slots, row, nsi, sym := symT }
  for w in cfg.whiles do
    if (only.isEmpty || only.contains w.name) && !(fns.any fun g => g.whileNs.isSome && g.name == w.name)
        && !(refused.any (·.1 == w.name)) then
      refused := refused.push (w.name, "--while names a function the export has no spec of, or one the generic stage erases")
  if !refused.isEmpty then
    for (n, why) in refused do fail n "refused (unproved)" why
    return
  -- No function spec selected: the run would prove nothing.
  if fns.isEmpty then refuse "refused (unproved): no function spec is selected, so the run would prove nothing"; return
  if ctorSec.isSome then
    if fns.isEmpty || (fns.map (·.idx)).toList != List.range pr.fns.length then
      refuse "refused (unproved): --ctor-args states the whole spec, and a function spec is not connected"; return
    if fns.any (fun f => !f.slots.1.isEmpty || !f.slots.2.isEmpty) then
      refuse "refused (unproved): --loops --ctor-args states no spec that reads mappings yet"; return
  -- Counterexample proposals (untrusted), where spec_connect.py searched.
  let mut props : Array (Option Fn × SpecConnectSearch.Proposal) := #[]
  if cfg.search && cfg.ghostFixed && !cfg.treeOnly && !cfg.loops && !ctorArgs then
    if let some dep := deployed then
      let b : SolidCore.Spec.Bundle ← liftM (m := CommandElabM) <| liftTermElabM <| evalT _ bundleE
      if SpecConnectSearch.initFails b SpecConnectSearch.ctx dep then props := props.push (none, .unsat)
      for f in fns do
        for p in SpecConnectSearch.proposals b f.idx f.arity f.tree dep do props := props.push (some f, p)
  -- The module.
  let bundleRef := if srcDef.isSome then mod ++ `exported else cfg.bundle
  let erase := if unroll then `eraseFnL else `eraseFn
  let run (fn ob : String) (stx : Syntax) : RunM Bool := runCmd fn ob stx
  if let (some fr, some _) := (cfg.fresh, srcDef) then
    -- This run's AST, under the module's namespace (spec_connect.py's FreshSource section): every
    -- definition of the driver's namespace, its references to each other renamed.
    let src := env.constants.toList.filterMap fun (n, ci) =>
      if fr.freshSource.isPrefixOf n && !n.isInternal then
        match ci with
        | .defnInfo d => some (n, d)
        | _ => none
      else none
    let rn (n : Name) : Name := n.replacePrefix fr.freshSource (mod ++ `FreshSource)
    let ren (e : Expr) : Expr := e.replace fun
      | .const n ls => if src.any (·.1 == n) then some (.const (rn n) ls) else none
      | _ => none
    let mut added : NameSet := {}
    let mut todo := src
    while !todo.isEmpty do
      let (ready, rest) := todo.partition fun (_, d) =>
        d.value.getUsedConstants.all fun c => !(src.any (·.1 == c)) || added.contains c
      if ready.isEmpty then break
      for (n, d) in ready do
        addData (rn n) (ren d.type) (ren d.value)
        added := added.insert n
      todo := rest
  discard <| run G "namespace" (← `(command| namespace $(id' mod):ident))
  discard <| run G "options" (← `(set_option Elab.async false))
  discard <| run G "open" (← `(open SolidCore.Spec SolidCore.Refinement SolidCore.Refinement.Generic))
  if let (some fr, some _) := (cfg.fresh, srcDef) then
    let ci ← getConstInfo fr.exportedBundle
    addData (mod ++ `exported) (Lean.mkConst ``SolidCore.Spec.Bundle) ci.value!
    for c in ← liftM (m := CommandElabM) (freshCmds cfg mod fr pr.contractName) do discard <| run G "fresh" c
  for c in (← liftM (m := CommandElabM) (headerCmds bundleRef)).extract 1 4 do discard <| run G "header" c
  if let some (sdef, _) := srcDef then
    for c in ← liftM (m := CommandElabM) (receiptCmds cfg (cfg.bundle.getPrefix ++ `manifest) sdef pr.contractName mod) do
      discard <| run G "receipt" c
  -- Each proof's heartbeat budget, which lowers the caller's limit and never raises it.
  let budget := cfg.heartbeats
  -- Refutations the kernel checks, on no axiom but the three (a refutation that needs another one
  -- is a proposal that did not check).
  let tryRefute (f : Option Fn) (p : SpecConnectSearch.Proposal) : RunM Bool := do
    let (thm, ty, tac) ← liftM (m := CommandElabM) (refutation mod bundleRef f p)
    let before := (← get).failures.size
    let ok ← proveThm (f.map (·.name) |>.getD G) "refutation" (mod ++ thm) ty tac budget (audit := true)
    let fs := (← get).failures
    modify fun s => { s with failures := fs.extract 0 before, unchecked := s.unchecked ++ fs.extract before fs.size }
    if ok then
      let what := refutedWhat f p
      let line := match f, p with
        | none, _ | some _, .unsat => s!"spec: {what}: refuted in the kernel by {mod}.{thm}"
        | some f, .value ia ps => s!"spec: {what} does not check: {f.fid} is nonpayable, so the dispatcher reverts a call with a value, but its succeeds-if conditions admit value 1 (ValueRefuses): refuted in the kernel by {mod}.{thm}, at value 1 with arguments {ia} from the storage {ps}"
        | some f, .call kind a _ ps =>
          let why := if kind == "meets0inv" then s!": an invariant is not preserved by {f.fid}" else ""
          s!"spec: {what} does not check{why}: refuted in the kernel by {mod}.{thm}, on the call with argument words {a} from the storage {ps}"
      modify fun s => { s with refuted := s.refuted.push line, refutedDecls := s.refutedDecls.push (mod ++ thm) }
    return ok
  if let some dep := deployed then
    addData (mod ++ `deployed)
      (mkApp (Lean.mkConst ``List [Level.zero]) (mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)))
      (toExpr dep)
    for c in ← liftM (m := CommandElabM) (deployCmds cfg) do discard <| run G "deploy_eq" c
    for (f, p) in props do
      if f.isNone then discard <| tryRefute none p
    discard <| run G "deploy_ok" (← liftM (m := CommandElabM) (deployOkCmd cfg))
  if let some cp := ctorSec then
    addData (mod ++ `ctorTree) (Lean.mkConst `SolidCore.Refinement.Generic.Br) (toExpr cp.tree)
    addData (mod ++ `ctorWrites) (Lean.mkConst `SolidCore.Refinement.Generic.Writes) (toExpr cp.writes)
    for (tag, c) in ← liftM (m := CommandElabM) (ctorSectionCmds cfg cp.widths) do discard <| run G tag c
  let meetsName := if cfg.ghostFixed then ``SolidCore.Spec.TreeMeetsFixed else ``SolidCore.Spec.TreeMeets
  let mut proved : Array String := #[]
  for f in fns do
    let treeId := loc s!"{f.fid}_tree"
    let specId := loc s!"{f.fid}_spec"
    let meetsId := Name.mkSimple s!"{f.fid}_meets"
    let modSpec := id' (mod ++ `spec)
    let modCtx := id' (mod ++ `ctx)
    let bref := id' bundleRef
    let meetsC := mkIdent meetsName
    let n := num f.arity
    if let some ws := f.ws then
      -- The loop and while routes.
      addData (mod ++ Name.mkSimple s!"{f.fid}_tree") treeTy (toExpr f.tree)
      let cmds ← liftM (m := CommandElabM) <| match f.whileNs with
        | some wns => whileCmds cfg f ws wns
        | none => loopCmds cfg f ws
      for (tag, c) in cmds do
        if tag == "loop_spec" then
          let ds ← liftM (m := CommandElabM) <| lemmas #[treeId, specId, modSpec, bref, modCtx, ← `(UnOp.eval)]
          let ok ← proveThm f.name "meets" (mod ++ meetsId) (← `($meetsC spec $specId ctx $n $treeId))
            (← `(tactic| certify_meets [$ds,*])) budget
          unless ok do continue
        if (← run f.name tag c) && tag == "loop_spec" then
          discard <| checkAxioms f.name (mod ++ Name.mkSimple s!"{f.fid}_loop_spec")
      if ctorSec.isSome && !cfg.treeOnly then
        if ← run f.name "holds_args" (← liftM (m := CommandElabM) (loopArgsCmd cfg f ws)) then
          discard <| checkAxioms f.name (mod ++ Name.mkSimple s!"{f.fid}_holds_args")
      proved := proved.push s!"{mod}.{f.fid}_{if cfg.treeOnly then "tree" else "loop_spec"}"
      continue
    discard <| run f.name "fn" (← liftM (m := CommandElabM) (fnCmd f))
    addData (mod ++ Name.mkSimple s!"{f.fid}_tree") treeTy (toExpr f.tree)
    for c in ← liftM (m := CommandElabM) (eraseCmds cfg f erase) do discard <| run f.name "erase_eq" c
    discard <| run f.name "spec" (← liftM (m := CommandElabM) (specCmd f))
    let mine := props.filter fun (g, _) => g.map (·.fid) == some f.fid
    if !mine.isEmpty then
      let mut any := false
      for (_, p) in mine do any := (← tryRefute (some f) p) || any
      if any then continue
    if cfg.treeOnly then
      if cfg.anyCaller then
        if let some (pay, ws, t) := f.sym then
          addData (mod ++ Name.mkSimple s!"{f.fid}_tree_from") treeTy (toExpr t)
          for (tag, c) in ← liftM (m := CommandElabM) (fromCmds cfg mod bundleRef f pay ws true) do
            discard <| run f.name tag c
      proved := proved.push s!"{mod}.{f.fid}_tree"
      if cfg.anyCaller then proved := proved.push s!"{mod}.{f.fid}_tree_from"
      continue
    -- A function that hashes keys into slots: its spec under each call's footprint premise
    -- (`TreeMeetsFixedOn`, `tree_meets_footprint2`), lifted to `HoldsFnUnder`; never a global hash
    -- premise.
    if let some row := f.row then
      let P ← liftM (m := CommandElabM) do `(fun ρ => $(← rowPremise row (← `(ρ.args))))
      let ds ← liftM (m := CommandElabM) <| lemmas #[treeId, specId, modSpec, bref, modCtx]
      let mut meetsOk := false
      if f.nsi > 0 then
        let noS : Term ← `(SolidCore.Spec.FnSpec.noSucc)
        let ds0 ← liftM (m := CommandElabM) <| lemmas #[treeId, specId, noS, modSpec, bref, modCtx]
        let ok0 ← proveThm f.name "meets0" (mod ++ Name.mkSimple s!"{f.fid}_meets0")
          (← `(SolidCore.Spec.TreeMeetsFixedOn $P spec ($specId).noSucc ctx $n $treeId))
          (← `(tactic| tree_meets_footprint2 [$ds0,*])) budget
        let okS ← proveThm f.name "succeeds" (mod ++ Name.mkSimple s!"{f.fid}_succeeds")
          (← `(TreeSucceeds spec $specId ctx $n $treeId))
          (← `(tactic| first
            | tree_succeeds_map [$ds,*] SolidCore.Spec.mapSlotsSeparated_nil
            | certify_meets [$ds,*])) budget
        if ok0 && okS then
          let m0 := loc s!"{f.fid}_meets0"
          let sc := loc s!"{f.fid}_succeeds"
          let mI := mkIdent meetsId
          meetsOk ← run f.name "meets" (← `(theorem $mI : SolidCore.Spec.TreeMeetsFixedOn $P spec $specId ctx $n $treeId :=
            SolidCore.Spec.treeMeetsFixedOn_of_succeeds $m0 $sc))
      else
        meetsOk ← proveThm f.name "meets" (mod ++ meetsId)
          (← `(SolidCore.Spec.TreeMeetsFixedOn $P spec $specId ctx $n $treeId))
          (← `(tactic| tree_meets_footprint2 [$ds,*])) budget
      unless meetsOk do continue
      if ← run f.name "holds" (← liftM (m := CommandElabM) (holdsUnderCmd cfg f row)) then
        discard <| checkAxioms f.name (mod ++ Name.mkSimple s!"{f.fid}_holds")
      proved := proved.push s!"{mod}.{f.fid}_holds"
      continue
    -- _meets (and with succeeds-if conditions _meets0 and _succeeds), through certify_meets.
    let specT0 : Term ← `(spec)
    let dsP ← liftM (m := CommandElabM) <| lemmas #[treeId, specId, specT0, bref]
    let meetsTac ← `(tactic| certify_meets [$dsP,*])
    let mut meetsOk := false
    if f.nsi > 0 then
      let ds ← liftM (m := CommandElabM) <| lemmas #[treeId, specId, modSpec, bref, modCtx]
      let noS : Term ← `(SolidCore.Spec.FnSpec.noSucc)
      let specT : Term ← `(spec)
      let ds0L : Array Syntax :=
        if !cfg.ghostFixed then #[treeId, specId, noS, specT, bref]
        else #[treeId, specId, noS, modSpec, bref, modCtx]
      let ds0 ← liftM (m := CommandElabM) (lemmas ds0L)
      let ok0 ← proveThm f.name "meets0" (mod ++ Name.mkSimple s!"{f.fid}_meets0")
        (← `($meetsC spec ($specId).noSucc ctx $n $treeId)) (← `(tactic| certify_meets [$ds0,*])) budget
      let okS ← proveThm f.name "succeeds" (mod ++ Name.mkSimple s!"{f.fid}_succeeds")
        (← `(TreeSucceeds spec $specId ctx $n $treeId)) (← `(tactic| certify_meets [$ds,*])) budget
      if ok0 && okS then
        let comb := loc (if cfg.ghostFixed then "treeMeetsFixed_of_succeeds" else "treeMeets_of_succeeds")
        let m0 := loc s!"{f.fid}_meets0"
        let sc := loc s!"{f.fid}_succeeds"
        let mI := mkIdent meetsId
        let stmt ← `(theorem $mI : $meetsC spec $specId ctx $n $treeId := $comb ($m0) ($sc))
        meetsOk ← run f.name "meets" stmt
    else
      meetsOk ← proveThm f.name "meets" (mod ++ meetsId)
        (← `($meetsC spec $specId ctx $n $treeId)) meetsTac budget
    unless meetsOk do continue
    -- _holds_in and _holds, or _holds_args.
    if ctorArgs then
      if ← run f.name "holds_args" (← liftM (m := CommandElabM) (holdsArgsCmd cfg f ctorSec.isSome)) then
        discard <| checkAxioms f.name (mod ++ Name.mkSimple s!"{f.fid}_holds_args")
      proved := proved.push s!"{mod}.{f.fid}_holds_args"
    else
      let cs ← liftM (m := CommandElabM) (holdsCmds cfg f unroll)
      if ← run f.name "holds_in" cs[0]! then discard <| checkAxioms f.name (mod ++ Name.mkSimple s!"{f.fid}_holds_in")
      if ← run f.name "holds" cs[1]! then discard <| checkAxioms f.name (mod ++ Name.mkSimple s!"{f.fid}_holds")
      proved := proved.push s!"{mod}.{f.fid}_holds"
    if cfg.anyCaller then
      if let some (_, ws, t) := f.sym then
        addData (mod ++ Name.mkSimple s!"{f.fid}_tree_from") treeTy (toExpr t)
        for (tag, c) in ← liftM (m := CommandElabM) (fromCmds cfg mod bundleRef f false ws false) do
          if ← run f.name tag c then
            if tag == "holds_from" then discard <| checkAxioms f.name (mod ++ Name.mkSimple s!"{f.fid}_holds_from")
        proved := proved.push s!"{mod}.{f.fid}_holds_from"
  if ctorSec.isSome && (← get).failures.isEmpty then
    for (tag, c) in ← liftM (m := CommandElabM) (aggregateCmds cfg fns) do
      if ← run G tag c then
        if tag != "validArgs" then discard <| checkAxioms G (mod ++ Name.mkSimple tag)
  if srcDef.isSome then
    discard <| checkAxioms G (mod ++ `receipt)
    let axs ← liftM (m := CommandElabM) <| liftCoreM <| collectAxioms (mod ++ `spec_is_fresh)
    unless axs.isEmpty do fail G "spec_is_fresh" s!"depends on axioms {axs.toList}"
  discard <| run G "end" (← `(command| end $(id' mod):ident))
  let receipt := match cfg.fresh, srcDef with
    | some fr, some _ => some (Json.mkObj [("module", toJson mod.toString), ("contract", toJson pr.contractName),
        ("source", toJson fr.source), ("sourceSha256", toJson fr.sourceSha256), ("exportedSha256", toJson fr.exportedSha256),
        ("exporterSha256", toJson fr.exporterSha256), ("astToolSha256", toJson fr.astToolSha256),
        ("astToolCacheSha256", toJson fr.astToolCacheSha256), ("solcSha256", toJson fr.solcSha256)])
    | _, _ => none
  finish cfg mod proved receipt

/-- The run of `certify_spec M from cfg`: `runSpecBody`, and when it stopped at a refusal, the
verdict with its failures (logged, and written where the configuration says). -/
def runSpec (mod : Name) (cfg : Config) : RunM Unit := do
  runSpecBody mod cfg
  unless (← get).finished do finish cfg mod #[] none

/-- `certify_spec M from cfg`: connect the exported spec the configuration `cfg : Config` names to
SolidCore's checked contract, in namespace `M` (see the module doc). A run's driver asks through
`#certify spec_connect` (Certify/SpecConnect/Part.lean), which builds the configuration from the
request. -/
syntax (name := certifySpecCmd) "certify_spec " ident " from " term : command

@[command_elab certifySpecCmd, inherit_doc certifySpecCmd]
def elabCertifySpec : CommandElab := fun stx => do
  let mod := stx[1].getId
  let src := stx[3]
  let cfg ← liftTermElabM do
      let e ← Term.elabTermEnsuringType src (Lean.mkConst ``Config)
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      evalT Config e
  let cfg := { cfg with moduleName := mod }
  discard <| (runSpec mod cfg).run {}

end Certify.SpecConnect
