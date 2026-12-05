import Certify.Shape.Common
import Certify.SpecToBytecode
import Certify.Shape.Ghost
import Certify.Data.Witness
import Certify.Rules
import Certify.SpecConnect.Footprint
import Certify.SpecToBytecode.Under
import Certify.SpecToBytecode.CtxKnown
import Verify.ShapeGeneric
import Verify.ShapeKnown
import Verify.ShapeGenericRuntime
import Verify.Generic.Unroll
import Verify.Generic.UnrollSpec
import Verify.Spec.GhostStep
import Verify.ShapeSpecExport
import Verify.ShapeSpecExportTac
import SolidCore.Refinement.Solar.AssembleCheckFast
import SolidCore.Refinement.KernelRfl

/-! # `#certify shape "<request>"`: the proof module of the published statement

What tools/certify/shape_gen.py wrote as `NAME.Shape` (`Shape.lean`), built from the request and
the declarations of the run's other modules by applying `Certify.SpecToBytecode`: in namespace
`<module>.Shape` the same declarations with the same statements:

* `code`, the loop checker's `cert`, `maxs` (and `kn`) and `check_ok`, from the request's
  `asm_cert` (`Certify.Stages`'s reader and terms), and `gas_le` with the bound the certificate
  gives;
* `ends`: the final EVM IR ends within its fuel on every call, from the backend chain's run lemmas
  (`Chain.Runs.final_ends`) or the cut-point stages' `<last>_ends_within`;
* `mutant` and `rejects`: the checker rejects the bytecode with a jump target moved, an SSTORE
  dropped and an opcode outside the fragment, each by the kernel's evaluation;
* `contract_ok` (`SpecToBytecode.source_of_shape`);
* `published`: `SpecToBytecode.compiled_of_refines` (`compiledK_of_refines` for the checker with
  known constants, `compiledXK_of_refines` and the `XK` forms of the certified theorems for the
  checker with known contexts, the route `knownContexts` (Certify/SpecToBytecode/CtxKnown.lean),
  `compiledRuntime_of_refines` for the runtime tier) on the Lowering module's
  `shape_eq` and checks, the backend in WP form (`Chain.Runs.refines` of the stage proofs' run
  lemmas, or `refines_of_certified` of the cut-point composition), `ends`, `check_ok` and `gas_le`;
  for the certified tier `certified_of_refines` with the erasure table (one `kernel_rfl`) and
  the spec connection's verification conditions (`<f>_meets`), and with a succeeds witness the
  witness clause (`certified_witness`, `wit_ok?`, `wit_ok_eq`, `wit_run`);
* `nonvacuous`, closed by `certify_vc` at the instance chosen before anything is declared
  (`vacuityPlan`), and `pre_sat_<f>` for the chosen function when that instance is its zero call;
  no other function's precondition is demanded.

The non-vacuity witness is `Certify.Data.Witness`'s decision (generic.py's `spec_witness` and
`synth_witness`): a function with succeeds-if conditions, whose call on zero words, else on words 1,
`nonvacuous` proves the spec requires to succeed, or the succeeds witness's zero call, which the
witness clause requires to succeed; the request's `succeeds_witness` only confirms it.

The chain, the erasure table and its entries are declared under `<module>.Shape._aux` (internal
names). Module plan (`lake exe certify modules`): `NAME.Shape` is `import Certify.Shape`, the
Lowering module, `NAME.Proofs.Stages`, the export's `Manifest` and `Bytecode`, and for the
certified tier the export's `Spec` and `NAME.SpecConnect`; then `#certify shape "<request>"`. -/

namespace Certify.Shape

open Lean Elab Command Meta Term Certify.Schema
open Certify.Stages (i num natList certTerm knownTerm)

/-- One function of the exported spec, as the statement's non-vacuity theorems read it. -/
structure SpecFn where
  /-- Its index in the export. -/
  idx : Nat
  /-- The spec connection's name of it (the function's name). -/
  fid : String
  sel : Nat
  arity : Nat
  /-- Whether it has succeeds-if conditions. -/
  succeeds : Bool
  deriving Inhabited

/-- The functions of the spec bundle `B`, from its value. -/
def specFns (B : Name) : CommandElabM (Array SpecFn) := do
  let b := i B
  let names : List String ← evalTermAs (List String) (listTy (mkConst ``String))
    (← `(($b).spec.specs.map fun fs => fs.name))
  let sels : List Nat ← evalTermAs (List Nat) (listTy natTy) (← `(($b).spec.specs.map fun fs => fs.selector))
  let ars : List Nat ← evalTermAs (List Nat) (listTy natTy) (← `(($b).spec.specs.map fun fs => fs.params.length))
  let sus : List Nat ← evalTermAs (List Nat) (listTy natTy)
    (← `(($b).spec.specs.map fun fs => if fs.succeedsIf.isEmpty then 0 else 1))
  let mut out := #[]
  for k in [0:names.length] do
    let full := names[k]!
    let fid := (full.splitOn ".").getLast!
    out := out.push { idx := k, fid, sel := sels[k]!, arity := ars[k]!, succeeds := sus[k]! == 1 }
  return out

/-- The head constant of a declaration's statement, under its binders. -/
def headOf (n : Name) : CommandElabM Name := do
  let some ci := (← getEnv).find? n | return .anonymous
  liftTermElabM <| forallTelescope ci.type fun _ b => do
    let b ← whnfR b
    -- A check's statement is `c ... = true`: its head is the check's.
    let b := match b.consumeMData.eq? with | some (_, l, _) => l | none => b
    return b.getAppFn.constName?.getD .anonymous

/-- A list of natural number literals. -/
partial def natList? (e : Expr) : Option (List Nat) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then do
    let a ← Certify.SpecConnect.natLit? (e.getArg! 1)
    let l ← natList? (e.getArg! 2)
    pure (a :: l)
  else none

/-- The footprint row of a connected theorem `F_meets : TreeMeetsFixedOn (fun ρ => NestedFootprintSep
8192 idx ms ns ρ.args) …` (Certify/SpecConnect/Command.lean's footprint route), with the function's
selector; `none` for a theorem of every evaluation. -/
def footprintRowOf (n : Name) (sel : Nat) : PartM (Option SolidCore.Spec.FootprintRow) := do
  let some ci := (← getEnv).find? n | return none
  let t := ci.type.consumeMData
  -- `TreeMeetsFixedOn P b fs ctx n T`: six arguments.
  unless t.isAppOfArity ``SolidCore.Spec.TreeMeetsFixedOn 6 do return none
  let bad : PartM (Option SolidCore.Spec.FootprintRow) :=
    refusePart "spec" s!"{n}: its premise is not each call's footprint premise with literal slots"
  let .lam _ _ body _ := (t.getArg! 0).consumeMData | bad
  let body := body.consumeMData
  unless body.isAppOfArity ``SolidCore.Spec.NestedFootprintSep 5 do return ← bad
  let (some a, some idx, some ms, some ns) := (Certify.SpecConnect.natLit? (body.getArg! 0),
    natList? (body.getArg! 1), natList? (body.getArg! 2), natList? (body.getArg! 3)) | bad
  unless a == Certify.SpecConnect.fixedCaller do return ← bad
  return some (sel, idx, ms, ns)

/-- The witness call on zero words with no value, from the constructor's slots written with 0. -/
def witnessTerm (L : Name) (sel n : Nat) : CommandElabM Term :=
  `(⟨SolidCore.Refinement.Abi.calldata $(num sel) (List.replicate $(num n) 0), 0,
      SolidCore.Refinement.Shapes.zeros ($(i (L ++ `storageLit)))⟩)

/-- Some function spec's precondition holds of `call` (the witness clause's domain). -/
def domainTerm (B : Name) : CommandElabM Term :=
  `(∃ fs ∈ ($(i B)).spec.specs, ∃ args pre,
      SolidCore.Spec.Pre $(i B) fs ((SolidCore.Refinement.Shapes.ctxOfCall) call) pre call args)

/-- `base` (a `Call → Observable → Prop`) with the witness clause. -/
def strengthen (base W D : Term) : CommandElabM Term := do
  `(fun call obs => ($base) call obs ∧ (call = $W → ($D) → (obs).success = true))

/-- The words of the non-vacuity witness's call. -/
inductive WitnessWords where
  /-- Zero words. -/
  | zeros
  /-- Words 1, with the Lowering's function of the witness's selector. -/
  | ones (fn : Name)
  /-- Neither meets the precondition and the succeeds-if conditions. -/
  | none
  deriving Inhabited

/-- Whether the call of `f` on the words `ws` with no value, from the constructor's slots written
with 0 and the zero pre-state, decodes (to the same words) and meets its requires, the invariants
and its succeeds-if conditions. The spec's `eval` is not computable, so this is decided as the
theorem is then proved: each condition by `certify_vc` (the exported spec's terms evaluated by
simplification), in a state that is thrown away. -/
def witnessMeets (B L : Name) (f : SpecFn) (ws : List Nat) : CommandElabM Bool := do
  let Bi := i B
  let wsT ← natList ws
  let call ← `((⟨SolidCore.Refinement.Abi.calldata $(num f.sel) $wsT, 0,
      SolidCore.Refinement.Shapes.zeros ($(i (L ++ `storageLit)))⟩ : SolarTV.Call))
  let fs ← `((($Bi).spec.specs[$(num f.idx)]'(by decide)))
  let pre ← `((⟨fun _ => 0, SolidCore.Spec.Ghost.zero, 0⟩ : SolidCore.Spec.State))
  let env ← `(SolidCore.Spec.mkEnv (SolidCore.Refinement.Shapes.ctxOfCall $call) $wsT [] $pre $pre)
  let prop ← `(SolidCore.Spec.decodeWords ($fs).params $wsT = some $wsT ∧
    SolidCore.Spec.Bundle.satAll $Bi ($fs).requires $env ∧
    SolidCore.Spec.Bundle.satAll $Bi ($Bi).spec.invariants $env ∧
    SolidCore.Spec.Bundle.satAll $Bi ($fs).succeedsIf $env)
  let pf ← `((⟨by first | rfl | decide | simp [$Bi:ident, SolidCore.Spec.decodeWords, SolidCore.Spec.Ty.ofWord],
    by certify_vc, by certify_vc, by certify_vc⟩ : $prop))
  liftTermElabM do
    let s ← saveState
    let ok ← try
        Term.withoutErrToSorry do
          let e ← Term.elabTerm (unhyg pf) none
          Term.synthesizeSyntheticMVarsNoPostponing
          let e ← instantiateMVars e
          pure (!e.hasSorry && !e.hasMVar)
      catch _ => pure false
    s.restore (restoreInfo := true)
    return ok

/-- The Lowering's function `fn<k>` of the selector `sel`. -/
def loweringFn? (L : Name) (sel : Nat) : CommandElabM (Option Name) := do
  let env ← getEnv
  let mut k := 0
  while env.contains (L ++ Name.mkSimple s!"fn{k}") do
    let n := L ++ Name.mkSimple s!"fn{k}"
    let s : Nat ← evalTermAs Nat natTy (← `(($(i n)).sel))
    if s == sel then return some n
    k := k + 1
  return none

/-- The non-vacuity witness's words, as tools/certify/shape_gen.py chose them: zero words when that
call meets the precondition and the succeeds-if conditions, else words 1 (which every bool, uint,
int and address parameter decodes), else none. -/
def witnessWords (B L : Name) (f : SpecFn) : CommandElabM WitnessWords := do
  if ← witnessMeets B L f (List.replicate f.arity 0) then return .zeros
  let some fn ← loweringFn? L f.sel | return .none
  if ← witnessMeets B L f (List.replicate f.arity 1) then return .ones fn
  return .none

/-- The concrete instance the non-vacuity theorem is proved at, chosen before anything is
declared: the succeeds witness's zero call (the witness clause fixes that call), or the function
with succeeds-if conditions on the first words whose call meets its precondition and conditions
(zero words, else words 1). Only that instance's precondition is proved: `pre_sat_<f>` for the
chosen function on zero words, when the instance is on zero words. No other function's
precondition is demanded, so a function whose precondition fails on zero words never blocks a
witness on words 1. -/
inductive VacuityPlan where
  /-- The succeeds witness's zero call, of this function of the spec. -/
  | witnessCall (f : SpecFn)
  /-- The function with succeeds-if conditions, on these words. -/
  | succeedsIf (f : SpecFn) (words : WitnessWords)
  deriving Inhabited

/-- The function whose zero call's precondition the plan proves (`pre_sat_<f>`), if any. -/
def VacuityPlan.preSat? : VacuityPlan → Option SpecFn
  | .witnessCall f => some f
  | .succeedsIf f .zeros => some f
  | .succeedsIf _ _ => none

/-- The plan for the decision `choice` on the spec's functions `fns`, with `words` deciding a
function's witness words (`witnessWords`, or a test's stand-in); a refusal is its class and
message. Nothing is declared. -/
def vacuityPlan (fns : Array SpecFn) (choice : Certify.Data.Witness.Choice)
    (words : SpecFn → CommandElabM WitnessWords) : CommandElabM (Except (String × String) VacuityPlan) := do
  match choice with
  | .zeroCall w =>
    let some wf := fns.find? (·.fid == w.name)
      | return .error ("witness", s!"the succeeds witness {w.name} is not a function of the spec")
    unless w.sel == wf.sel && w.arity == wf.arity do
      return .error ("witness", "the succeeds witness's selector or arity is not its function's")
    return .ok (.witnessCall wf)
  | .succeedsIf sf =>
    let some wf := fns.find? (·.fid == sf.name)
      | return .error ("vacuity", s!"the non-vacuity witness {sf.name} (a function with succeeds-if conditions) is not a function of the spec")
    unless wf.succeeds do
      return .error ("vacuity", s!"{sf.name} has succeeds-if conditions in the interface's NatSpec but none in the export's spec")
    match ← words wf with
    | .none => return .error ("vacuity", s!"{wf.fid}'s call on zero words and on words 1 does not meet its precondition and succeeds-if conditions: no non-vacuity witness")
    | ws => return .ok (.succeedsIf wf ws)
  | .refused why => return .error ("vacuity", why)

/-- `decodes_words`: the precondition's decoding of the stage's call data on any words below
`2 ^ 256` (the words-1 witness's), declared in the current namespace. -/
def declareDecodesWords (ns : Name) : PartM Unit := do
  declare (ns ++ `decodes_words) "vacuity" (← `(command|
    theorem $(i `decodes_words) {fs : SolidCore.Spec.FnSpec} {sel : Nat} (ws : List Nat)
        (hws : ∀ a ∈ ws, a < 2 ^ 256) (hsel : sel < 2 ^ 32) (hfs : fs.selector = sel)
        {args : List Int} (hd : SolidCore.Spec.decodeWords fs.params ws = some args)
        (v : Nat) (σ : List (Nat × Nat)) :
        SolidCore.Spec.Decodes fs { calldata := SolidCore.Refinement.Abi.calldata sel ws, callvalue := v, storage := σ } args := by
      refine ⟨?_, by rw [SolidCore.Refinement.Shapes.selectorOf_calldata hsel, hfs], ?_⟩
      · show 4 ≤ (SolidCore.Refinement.Abi.calldata sel ws).size
        have := congrArg List.length (SolidCore.Refinement.Dirty.bytes_calldata sel ws)
        simp only [List.length_map, Array.length_toList, List.length_append, EthLib.Base.natToBytes_length] at this
        rw [ByteArray.size, this]
        omega
      · show SolidCore.Spec.decodeWords fs.params (SolidCore.Spec.words
          (((SolidCore.Refinement.Abi.calldata sel ws).data.toList.map (·.toNat)).drop 4)) = some args
        rw [SolidCore.Spec.words_calldata _ hws]
        exact hd))

/-- `#certify shape`. -/
def shapePart : PartM Unit := do
  let c ← read
  let req := c.req
  let r ← readRun
  let st ← readStages r
  let (route, cd, gasDoc, ctx?) ← readAsmCert
  let env ← getEnv
  let L := r.low
  let ns := r.root ++ `Shape
  let aux := ns ++ `_aux
  let N := st.fuel
  let known := route == "K"
  -- The checker with contexts and known constants (route knownContexts).
  let ctxKnown := route == "XK"
  let value := env.contains (L ++ `checkValue_stage0)
  let runtime := !env.contains (L ++ `storageLit)
  unless env.contains (L ++ `shape_eq) do
    refusePart "input" s!"{L}.shape_eq is not in the environment (import the Lowering module)"
  unless env.contains (L ++ `check_stage0) do
    refusePart "input" s!"{L}.check_stage0 is not in the environment"
  unless value do
    refusePart "shape" "the source stage has no value check (checkValue_stage0): outside the shapes this part composes"
  if !req.constructorWidths.isEmpty then
    refusePart "shape" "constructor arguments: use Certify.Shape.Ctor's part"
  let unroll := (← headOf (L ++ `check_stage0)) == `SolidCore.Refinement.Generic.checkL
  if unroll && known then
    refusePart "shape" "the unrolled check has no composition with the checker with constants known across blocks"
  if unroll && ctxKnown then
    refusePart "shape" "the unrolled check has no composition with the checker with known contexts (route knownContexts)"
  if runtime && ctxKnown then
    refusePart "shape" "the runtime tier is composed with the loop checker only, not the checker with known contexts (route knownContexts)"
  let spec := req.tier == .certified
  if spec && (runtime || known) then
    refusePart "shape" "the certified tier is composed with the loop checker on a deployed contract only"
  let opens := #[i `SolidCore.Refinement, i `SolidCore.Refinement.Solar, i `SolarTV]
  -- The functions of the spec and its witness, checked before anything is declared.
  let B := r.bundle
  let fns ← if spec then specFns B else pure #[]
  if spec then
    unless env.contains B do refusePart "input" s!"the spec bundle {B} is not in the environment (import the export's Spec)"
    if fns.isEmpty then refusePart "spec" "the spec has no function"
    for f in fns do
      for suffix in ["_meets", "_tree"] do
        unless env.contains (r.sc ++ Name.mkSimple (f.fid ++ suffix)) do
          refusePart "spec" s!"{r.sc}.{f.fid}{suffix} is not in the environment (import the spec connection)"
  -- The non-vacuity witness (Certify.Data.Witness), decided in the interpreter on the run's source.
  let choice ← if spec then some <$> Certify.Data.Witness.choiceOfPart else pure none
  if let some (.refused why) := choice then refusePart "vacuity" why
  -- The instance the non-vacuity theorem is proved at, chosen before anything is declared.
  let plan? ← match choice with
    | some ch => match ← vacuityPlan fns ch (witnessWords B L) with
      | .ok p => pure (some p)
      | .error (cls, msg) => refusePart cls msg
    | none => pure none
  let sw : Option Certify.Data.Witness.Fn := match choice with
    | some (.zeroCall f) => some f
    | _ => none
  -- code, the certificate, check_ok, ends, the negative controls and gas_le.
  let (K, baseNames) ← declareBase ns aux st route cd gasDoc ctx? opens
  let code := i `code
  let Kt := num K
  let Lc := i (L ++ `contract?)
  let Lf := i (L ++ `fuel)
  let validT ← if runtime then `(SolidCore.Refinement.Shapes.runtimeValid ($(i (L ++ `fns))))
    else `(SolidCore.Refinement.Shapes.genericValid ($(i (L ++ `fns))) ($(i (L ++ `storageLit))))
  let gasT ← `(fun _ => $Kt)
  let mut names : Array Name := baseNames
  let er ← if unroll then `(Certify.SpecToBytecode.Erasure.unrolled) else `(Certify.SpecToBytecode.Erasure.plain)
  inNs ns opens do
    if runtime then
      -- The runtime tier's Lowering module states SolidCore's checked core, with no constructor.
      declare (ns ++ `contract_ok) "source" (← `(command|
        theorem $(i `contract_ok) : ∃ c, $Lc = .ok c := by
          have h := $(i (L ++ `shape_eq))
          unfold $(i (L ++ `shape?)):ident at h
          split at h
          · next c hc => exact ⟨c, hc⟩
          · cases h))
    else
      declare (ns ++ `contract_ok) "source" (← `(command|
        theorem $(i `contract_ok) : ∃ c, $Lc = .ok c :=
          (Certify.SpecToBytecode.source_of_shape $(i (L ++ `shape_eq))).imp fun _ h => h.1))
  names := names.push `contract_ok
  let backend ← backendTerm st.backend aux
  let c := i `c
  if !spec then
    let stmt ← if runtime then
        `(∃ c, $Lc = .ok $c ∧ SolidCore.Refinement.Shapes.Compiled (Generic.Loop.solidCoreRuntime $Lf) $c $code ($validT) ($gasT))
      else `(∃ c, $Lc = .ok $c ∧ SolidCore.Refinement.Shapes.Compiled (solidCore $Lf) $c $code ($validT) ($gasT))
    let pf ← if runtime then
        `(Certify.SpecToBytecode.compiledRuntime_of_refines (fuel := $Lf) (mirFuel := $(i (L ++ `mirFuel))) (core := $(i (L ++ `coreLit))) (m := $(i st.first)) (fns := $(i (L ++ `fns)))
            (by obtain ⟨c, hc⟩ := $(i (ns ++ `contract_ok)); simp only [Certify.SpecToBytecode.coreOf, hc, $(i (L ++ `core_of)):ident hc])
            (by decide) $(i (L ++ `check_stage0))
            $(i (L ++ `checkValue_stage0)) $backend $(i (ns ++ `ends)) $(i (ns ++ `check_ok)) $(i (ns ++ `gas_le)) (by decide))
      else if ctxKnown then
        `(Certify.SpecToBytecode.compiledXK_of_refines (fuel := $Lf) (mirFuel := $(i (L ++ `mirFuel))) (core := $(i (L ++ `coreLit))) (m := $(i st.first)) (fns := $(i (L ++ `fns))) $(i (L ++ `shape_eq)) (by decide) $(i (L ++ `check_stage0))
            $(i (L ++ `checkValue_stage0)) $backend $(i (ns ++ `ends)) $(i (ns ++ `check_ok)) $(i (ns ++ `gas_le)) (by decide))
      else if known then
        `(Certify.SpecToBytecode.compiledK_of_refines (fuel := $Lf) (mirFuel := $(i (L ++ `mirFuel))) (core := $(i (L ++ `coreLit))) (m := $(i st.first)) (fns := $(i (L ++ `fns))) $(i (L ++ `shape_eq)) (by decide) $(i (L ++ `check_stage0))
            $(i (L ++ `checkValue_stage0)) $backend $(i (ns ++ `ends)) $(i (ns ++ `check_ok)) $(i (ns ++ `gas_le)) (by decide))
      else
        `(Certify.SpecToBytecode.compiled_of_refines (fuel := $Lf) (mirFuel := $(i (L ++ `mirFuel))) (core := $(i (L ++ `coreLit))) (m := $(i st.first)) (fns := $(i (L ++ `fns))) $(i (L ++ `shape_eq)) (by decide) $er $(i (L ++ `check_stage0))
            $(i (L ++ `checkValue_stage0)) $backend $(i (ns ++ `ends)) $(i (ns ++ `check_ok)) $(i (ns ++ `gas_le)) (by decide))
    inNs ns opens do
      declare (ns ++ `published) "shape" (← `(command| theorem $(i `published) : $stmt := $pf))
    names := names.push `published
  else
    let Bi := i B
    -- The erasure table: one entry per function spec, its tree from the spec connection.
    let mut kinds : Array Name := #[]
    for f in fns do
      let h ← headOf (r.sc ++ Name.mkSimple (f.fid ++ "_meets"))
      if h == `SolidCore.Spec.TreeMeetsFixed || h == `SolidCore.Spec.TreeMeetsFixedOn then
        kinds := kinds.push `Certify.SpecToBytecode.VCKind.fixed
      else if h == `SolidCore.Spec.TreeMeets then kinds := kinds.push `Certify.SpecToBytecode.VCKind.meets
      else if h == `SolidCore.Spec.TreeMeetsGhost then kinds := kinds.push `Certify.SpecToBytecode.VCKind.ghost
      else refusePart "spec" s!"{r.sc}.{f.fid}_meets states {h}, not a tree condition"
    -- Ghost code (or a function whose condition is not fixed): the kinded table, every entry with
    -- its find?-by-index fact (Certify.Shape.Ghost).
    let ghost := kinds.any (· != `Certify.SpecToBytecode.VCKind.fixed)
    if ghost && unroll then refusePart "spec" "ghost code with the unrolled erasure is not composed"
    -- Each function's footprint row, read from its connected theorem: the published shape states
    -- the spec on the valid calls meeting each call's premise (Certify/SpecToBytecode/Under.lean).
    let rows ← fns.mapM fun f => footprintRowOf (r.sc ++ Name.mkSimple (f.fid ++ "_meets")) f.sel
    let tbl := rows.toList.filterMap id
    let under := !tbl.isEmpty
    if under && (ghost || unroll) then
      refusePart "spec" "a spec whose functions read mappings is composed under each call's footprint premise only on the plain erasure without ghost code"
    let premT : Term ← do
      let .ok stx := Parser.runParserCategory (← getEnv) `term (Certify.SpecConnect.premiseText tbl) "<premise>"
        | refusePart "spec" "the footprint premise does not parse"
      pure ⟨stx⟩
    let tblT : Term ← do
      let .ok stx := Parser.runParserCategory (← getEnv) `term (Certify.SpecConnect.tableText tbl) "<table>"
        | refusePart "spec" "the footprint table does not parse"
      pure ⟨stx⟩
    let rowT (o : Option SolidCore.Spec.FootprintRow) : PartM Term := match o with
      | none => `(none)
      | some rw => do
        let .ok stx := Parser.runParserCategory (← getEnv) `term (Certify.SpecConnect.rowText rw) "<row>"
          | refusePart "spec" "a footprint row does not parse"
        `(some $(⟨stx⟩))
    let entries ← (fns.zip (kinds.zip rows)).mapM fun (f, k, ro) => do
      if under then
        `(⟨$(i (r.sc ++ Name.mkSimple ("fn_" ++ f.fid))), $(i (r.sc ++ Name.mkSimple (f.fid ++ "_tree"))), $(← rowT ro)⟩)
      else if ghost then `(⟨$(i (r.sc ++ Name.mkSimple ("fn_" ++ f.fid))), $(i (r.sc ++ Name.mkSimple (f.fid ++ "_tree"))), $(i k)⟩)
      else `(⟨$(i (r.sc ++ Name.mkSimple ("fn_" ++ f.fid))), $(i (r.sc ++ Name.mkSimple (f.fid ++ "_tree"))), true⟩)
    let usings := #[i (L ++ `selector_eq), i `SolidCore.Verify.VC.mkIdx_eq]
    let entryTy ← if under then `(List Certify.SpecToBytecode.UFnTree)
      else if ghost then `(List Certify.SpecToBytecode.GFnTree) else `(List Certify.SpecToBytecode.FnTree)
    let tableT ← if under then `(Certify.SpecToBytecode.tableOk .plain $(i (L ++ `coreLit)) $Lf $(i (L ++ `fns)) ($Bi).spec.specs
        ($(i (aux ++ `entries)).map Certify.SpecToBytecode.UFnTree.toFnTree))
      else if ghost then `(Certify.SpecToBytecode.gtableOk $(i (L ++ `coreLit)) $Lf $(i (L ++ `fns)) ($Bi).spec.specs $(i (aux ++ `entries)))
      else `(Certify.SpecToBytecode.tableOk $er $(i (L ++ `coreLit)) $Lf $(i (L ++ `fns)) ($Bi).spec.specs $(i (aux ++ `entries)))
    inNs aux #[] do
      declare (aux ++ `entries) "spec" (← `(command| def $(i `entries) : $entryTy := [$entries,*]))
      declare (aux ++ `table?) "spec" (← `(command| def $(i `table?) : Bool := $tableT))
      declare (aux ++ `table_eq) "spec" (← `(command|
        kernel_rfl $(i `table_eq) $(i `table?) true using $usings*))
      if under then
        declare (aux ++ `rows_eq) "spec" (← `(command|
          theorem $(i `rows_eq) : Certify.SpecToBytecode.rowsOk $tblT $(i (aux ++ `entries)) = true := by decide))
    let allowedT ← `((SolidCore.Refinement.Shapes.bundleAllowed $Bi SolidCore.Refinement.Shapes.ctxOfCall))
    let postT ← `((SolidCore.Refinement.Shapes.bundlePost $Bi SolidCore.Refinement.Shapes.ctxOfCall (SolidCore.Refinement.Shapes.exportStep $Bi)))
    let vcs ← fns.mapM fun f => do
      let m := i (r.sc ++ Name.mkSimple (f.fid ++ "_meets"))
      if ghost then `(⟨$m, rfl⟩) else pure m
    let trivialT ← `(trivial)
    let vcsT ← `(⟨$(vcs.push trivialT),*⟩)
    -- Under the premise: a valid call meeting it, the first function's zero call (its footprint
    -- premise by `footprint_sep`, one kernel evaluation of keccak256 per lemma), for the shape on
    -- those calls.
    let f0 := fns[0]!
    let validU ← `(fun call => ($validT) call ∧ ($premT) call)
    let certPf ← if under then
        `($(i (if ctxKnown then `Certify.SpecToBytecode.certifiedUnderXK_of_refines else `Certify.SpecToBytecode.certifiedUnder_of_refines)) (fuel := $Lf) (mirFuel := $(i (L ++ `mirFuel))) (core := $(i (L ++ `coreLit))) (m := $(i st.first)) (fns := $(i (L ++ `fns))) (b := $Bi) (step := SolidCore.Refinement.Shapes.exportStep $Bi)
          (entries := $(i (aux ++ `entries))) (tbl := $tblT) $(i (L ++ `shape_eq)) (by decide) $(i (L ++ `check_stage0))
          $(i (L ++ `checkValue_stage0)) $backend $(i (ns ++ `ends)) $(i (ns ++ `check_ok)) $(i (ns ++ `gas_le)) (by decide)
          $(i (aux ++ `table_eq)) $(i (aux ++ `rows_eq)) $vcsT (Certify.SpecToBytecode.exportStep_id (by decide))
          ⟨_, SolidCore.Refinement.Shapes.valid_of_find (sel := $(num f0.sel)) (n := $(num f0.arity))
            (SolidCore.Refinement.Shapes.covers_zeros _) (by decide),
            (by footprint_sep)⟩)
      else if ghost then
        `($(i (if ctxKnown then `Certify.SpecToBytecode.certifiedGhostXK_of_refines else `Certify.SpecToBytecode.certifiedGhost_of_refines)) (fuel := $Lf) (mirFuel := $(i (L ++ `mirFuel))) (core := $(i (L ++ `coreLit))) (m := $(i st.first)) (fns := $(i (L ++ `fns))) (b := $Bi) (entries := $(i (aux ++ `entries)))
          $(i (L ++ `shape_eq)) (by decide) $(i (L ++ `check_stage0))
          $(i (L ++ `checkValue_stage0)) $backend $(i (ns ++ `ends)) $(i (ns ++ `check_ok)) $(i (ns ++ `gas_le)) (by decide)
          $(i (aux ++ `table_eq)) $vcsT)
      else if ctxKnown then
        `(Certify.SpecToBytecode.certifiedXK_of_refines (fuel := $Lf) (mirFuel := $(i (L ++ `mirFuel))) (core := $(i (L ++ `coreLit))) (m := $(i st.first)) (fns := $(i (L ++ `fns))) (b := $Bi) (step := SolidCore.Refinement.Shapes.exportStep $Bi)
          (entries := $(i (aux ++ `entries))) $(i (L ++ `shape_eq)) (by decide) $(i (L ++ `check_stage0))
          $(i (L ++ `checkValue_stage0)) $backend $(i (ns ++ `ends)) $(i (ns ++ `check_ok)) $(i (ns ++ `gas_le)) (by decide)
          $(i (aux ++ `table_eq)) $vcsT (fun _ _ _ => Certify.SpecToBytecode.exportStep_id (by decide)))
      else
        `(Certify.SpecToBytecode.certified_of_refines (fuel := $Lf) (mirFuel := $(i (L ++ `mirFuel))) (core := $(i (L ++ `coreLit))) (m := $(i st.first)) (fns := $(i (L ++ `fns))) (b := $Bi) (step := SolidCore.Refinement.Shapes.exportStep $Bi)
          (entries := $(i (aux ++ `entries))) $(i (L ++ `shape_eq)) (by decide) $er $(i (L ++ `check_stage0))
          $(i (L ++ `checkValue_stage0)) $backend $(i (ns ++ `ends)) $(i (ns ++ `check_ok)) $(i (ns ++ `gas_le)) (by decide)
          $(i (aux ++ `table_eq)) $vcsT (fun _ _ _ => Certify.SpecToBytecode.exportStep_id (by decide)))
    -- Under the premise the published theorem is the translation on every valid call and the
    -- certified shape on the valid calls meeting the premise (`certifiedUnder_of_refines`).
    let compiledT ← `(SolidCore.Refinement.Shapes.Compiled (solidCore $Lf) $c $code ($validT) ($gasT))
    let hcomp := i `hcomp
    match sw with
    | none =>
      let stmt ← if under then
          `(∃ c, $Lc = .ok $c ∧ $compiledT ∧ SolidCore.Refinement.Shapes.Certified (solidCore $Lf) $c $code ($validU) $allowedT $postT ($gasT))
        else `(∃ c, $Lc = .ok $c ∧ SolidCore.Refinement.Shapes.Certified (solidCore $Lf) $c $code ($validT) $allowedT $postT ($gasT))
      inNs ns opens do
        declare (ns ++ `published) "shape" (← `(command| theorem $(i `published) : $stmt := $certPf))
    | some w =>
      let some wf := fns.find? (·.fid == w.name) | refusePart "witness" s!"the succeeds witness {w.name} is not a function of the spec"
      unless w.sel == wf.sel && w.arity == wf.arity do
        refusePart "witness" "the succeeds witness's selector or arity is not its function's"
      let W ← witnessTerm L wf.sel wf.arity
      let D ← domainTerm B
      let allowedW ← strengthen allowedT W D
      let postW ← strengthen postT W D
      let stmt ← if under then
          `(∃ c, $Lc = .ok $c ∧ $compiledT ∧ SolidCore.Refinement.Shapes.Certified (solidCore $Lf) $c $code ($validU) ($allowedW) ($postW) ($gasT))
        else `(∃ c, $Lc = .ok $c ∧ SolidCore.Refinement.Shapes.Certified (solidCore $Lf) $c $code ($validT) ($allowedW) ($postW) ($gasT))
      let S' := i `S'
      let p := i `p
      let code' := i `code'
      let Valid := i `Valid
      let A := i `A
      let P := i `P
      let G := i `G
      let Wi := i `W
      let Di := i `D
      let h := i `h
      let hw := i `hw
      let hc := i `hc
      inNs ns opens do
        declare (ns ++ `certified_witness) "witness" (← `(command|
          theorem $(i `certified_witness) {$S' : SolarTV.Sem} {$p : ($S').Prog} {$code' : ByteArray}
              {$Valid : SolarTV.Call → Prop} {$A $P : SolarTV.Call → SolarTV.Observable → Prop}
              {$G : SolarTV.Call → Nat} {$Wi : SolarTV.Call} {$Di : SolarTV.Call → Prop}
              ($h : SolidCore.Refinement.Shapes.Certified $S' $p $code' $Valid $A $P $G)
              ($hw : ∃ obs, ($S').run $p $Wi = some obs ∧ (obs).success = true) :
              SolidCore.Refinement.Shapes.Certified $S' $p $code' $Valid
                (fun call obs => $A call obs ∧ (call = $Wi → $Di call → (obs).success = true))
                (fun call obs => $P call obs ∧ (call = $Wi → $Di call → (obs).success = true)) $G :=
            Certify.SpecToBytecode.certified_witness $h $hw))
        declare (ns ++ `wit_ok?) "witness" (← `(command|
          def $(i `wit_ok?) : Bool := Certify.SpecToBytecode.witOk $Lc $Lf $W))
        declare (ns ++ `wit_ok_eq) "witness" (← `(command|
          kernel_rfl $(i `wit_ok_eq) $(i `wit_ok?) true using $usings*))
        declare (ns ++ `wit_run) "witness" (← `(command|
          theorem $(i `wit_run) {$c : SolidCore.Solidity.TypeCheck.CheckedContract} ($hc : $Lc = .ok $c) :
              ∃ obs, (solidCore $Lf).run $c $W = some obs ∧ (obs).success = true :=
            Certify.SpecToBytecode.wit_run $(i (ns ++ `wit_ok_eq)) $hc))
        if under then
          declare (ns ++ `published) "shape" (← `(command| theorem $(i `published) : $stmt := by
            obtain ⟨$c, $hc, $hcomp, $h⟩ := $certPf
            exact ⟨$c, $hc, $hcomp, $(i (ns ++ `certified_witness)) (W := $W) (D := fun call => $D) $h ($(i (ns ++ `wit_run)) $hc)⟩))
        else
          declare (ns ++ `published) "shape" (← `(command| theorem $(i `published) : $stmt := by
            obtain ⟨$c, $hc, $h⟩ := $certPf
            exact ⟨$c, $hc, $(i (ns ++ `certified_witness)) (W := $W) (D := fun call => $D) $h ($(i (ns ++ `wit_run)) $hc)⟩))
      names := names ++ #[`certified_witness, `wit_ok?, `wit_ok_eq, `wit_run]
    names := names.push `published
    -- Non-vacuity, at the instance chosen before anything was declared (`plan?`): the chosen
    -- function's precondition on its zero call when the instance is that call, and the witness's
    -- success required by the statement. No other function's precondition is demanded.
    let some plan := plan? | refusePart "vacuity" "no non-vacuity witness was decided"
    inNs ns opens do
      if let some f := plan.preSat? then
        let pre := Name.mkSimple ("pre_sat_" ++ f.fid)
        declare (ns ++ pre) "vacuity" (← `(command|
          theorem $(i pre) :
              let wcall : SolarTV.Call := { calldata := SolidCore.Refinement.Abi.calldata $(num f.sel) (List.replicate $(num f.arity) 0), callvalue := 0, storage := SolidCore.Refinement.Shapes.zeros ($(i (L ++ `storageLit))) };
              SolidCore.Spec.Pre $Bi (($Bi).spec.specs[$(num f.idx)]'(by decide))
                (SolidCore.Refinement.Shapes.ctxOfCall wcall) ⟨fun _ => 0, SolidCore.Spec.Ghost.zero, 0⟩ wcall
                (List.replicate $(num f.arity) 0) := by
            intro wcall
            certify_vc))
      let h := i `h
      -- Under the premise the witness call meets it too (`footprint_sep`).
      let vN ← if under then pure validU else `(($validT))
      let pw (v : Term) : PartM Term := if under then
          `(⟨$v, (by footprint_sep)⟩) else pure v
      match plan with
      | .witnessCall wf =>
        let W ← witnessTerm L wf.sel wf.arity
        let D ← domainTerm B
        let allowedW ← strengthen allowedT W D
        let postW ← strengthen postT W D
        let hv := i `hv
        let hd := i `hd
        declare (ns ++ `nonvacuous) "vacuity" (← `(command|
          theorem $(i `nonvacuous) :
              (∃ (call : SolarTV.Call) (obs : SolarTV.Observable), ($vN) call ∧ ¬ ($postW) call obs) ∧
                (∃ (call : SolarTV.Call) (obs : SolarTV.Observable), ($vN) call ∧ (obs).success = false ∧
                  ¬ ($allowedW) call obs) := by
            have $hv : ($vN) $W :=
              $(← pw (← `(SolidCore.Refinement.Shapes.valid_of_find (sel := $(num wf.sel)) (n := $(num wf.arity))
                (SolidCore.Refinement.Shapes.covers_zeros _) (by decide))))
            have $hd : (fun call => $D) $W := ⟨_, List.getElem_mem _, _, _, $(i (ns ++ Name.mkSimple ("pre_sat_" ++ wf.fid)))⟩
            refine ⟨⟨$W, ⟨false, [], [], fun _ => 0⟩, $hv, fun $h => ?_⟩,
              ⟨$W, ⟨false, [], [], fun _ => 0⟩, $hv, rfl, fun $h => ?_⟩⟩
            · exact Bool.false_ne_true (($h).2 rfl $hd)
            · exact Bool.false_ne_true (($h).2 rfl $hd)))
      | .succeedsIf wf words =>
        let stmt ← `(term|
          (∃ (call : SolarTV.Call) (obs : SolarTV.Observable), ($vN) call ∧ ¬ $postT call obs) ∧
            (∃ (call : SolarTV.Call) (obs : SolarTV.Observable), ($vN) call ∧ (obs).success = false ∧
              ¬ $allowedT call obs))
        -- The witness's words: zero words when the call on them meets the precondition and the
        -- succeeds-if conditions, else words 1 (shape_gen's fallback, for a condition such as a
        -- bool argument that must be true), each decided by evaluating the exported spec.
        match words with
        | .zeros =>
          declare (ns ++ `nonvacuous) "vacuity" (← `(command|
            theorem $(i `nonvacuous) : $stmt := by
              refine SolidCore.Refinement.Shapes.nonvacuous_of_succeeds (Valid := $vN)
                $(← pw (← `(SolidCore.Refinement.Shapes.valid_of_find (SolidCore.Refinement.Shapes.covers_zeros _) (by decide))))
                (List.getElem_mem _) ($(i (ns ++ Name.mkSimple ("pre_sat_" ++ wf.fid)))) (by certify_vc) ?_
              certify_vc))
        | .ones efn =>
          let Wl ← natList (List.replicate wf.arity 1)
          let dw := i (ns ++ `decodes_words)
          declareDecodesWords ns
          declare (ns ++ `nonvacuous) "vacuity" (← `(command|
            theorem $(i `nonvacuous) : $stmt :=
              SolidCore.Refinement.Shapes.nonvacuous_of_succeeds (Valid := $vN)
                (call := ⟨SolidCore.Refinement.Abi.calldata $(num wf.sel) $Wl, 0,
                  SolidCore.Refinement.Shapes.zeros ($(i (L ++ `storageLit)))⟩)
                (fs := ($Bi).spec.specs[$(num wf.idx)]'(by decide)) (args := $Wl)
                (pre := ⟨fun _ => 0, SolidCore.Spec.Ghost.zero, 0⟩)
                $(← pw (← `(⟨_, 0, SolidCore.Refinement.Shapes.covers_zeros _,
                  (SolidCore.Refinement.Generic.fullScopeValue_zero _ _ _).2
                    ⟨$(i efn), by simp [$(i (L ++ `fns)):ident], $Wl, rfl, by decide, rfl⟩⟩)))
                (List.getElem_mem _)
                (by
                  refine ⟨$dw $Wl (by decide) (by decide) (by rfl)
                    (by first | rfl | decide | simp [$Bi:ident, SolidCore.Spec.decodeWords, SolidCore.Spec.Ty.ofWord]) 0 _,
                    (SolidCore.Refinement.Shapes.slotValue_zeros _).symm,
                    by simp [SolidCore.Refinement.Shapes.ctxOfCall], ?_, ?_⟩ <;>
                  certify_vc)
                (by certify_vc) (by certify_vc)))
        | .none =>
          refusePart "vacuity" s!"{wf.fid}'s call on zero words and on words 1 does not meet its precondition and succeeds-if conditions: no non-vacuity witness"
  if spec then
    names := names ++ ((plan?.bind (·.preSat?)).toArray.map fun f => Name.mkSimple ("pre_sat_" ++ f.fid))
    if (← getEnv).contains (ns ++ `decodes_words) then names := names.push `decodes_words
    names := names.push `nonvacuous
  for n in names do recordDecl (ns ++ n)
  PartM.probe "gas_bound" (toJson K)
  PartM.probe "fuel" (toJson N)

syntax "certify_shape_part " str : command
elab_rules : command
  | `(certify_shape_part $r) => runPart "shape" r.getString shapePart
macro_rules | `(#certify shape $r) => `(certify_shape_part $r)

end Certify.Shape
