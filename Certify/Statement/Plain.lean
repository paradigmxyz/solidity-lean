import Certify.Statement.Spec
import Certify.SpecConnect.Footprint

/-!
# The plain, bound and expected modes of the published statement

Each mode builds, from the run, the declarations of NAME.Statement, the proof of final, both
modules' imports and the record, as final.py's mode of the same name stated them.
-/

set_option hygiene false

namespace Certify.Statement

open Lean Elab Command

/-- The shapes of each kind. -/
def shapeOfKind (kind : String) : String :=
  match kind with
  | "certified" => "_root_.SolidCore.Refinement.Shapes.Certified"
  | "functional" => "_root_.SolidCore.Refinement.Shapes.Functional"
  | "compiled" => "_root_.SolidCore.Refinement.Shapes.Compiled"
  | _ => "_root_.SolidCore.Refinement.Shapes.OpenFunctional"

/-- spec_modules and proof_module, checked. -/
def modules (r : Run) : CommandElabM (Array String × String) := do
  let specMods := r.shape.spec_modules.getD #[]
  if let some bad := specMods.find? (!isLeanName ·) then
    refuse s!"shape.json: {(Json.str bad).compress} is not a Lean name"
  let some proofMod := r.shape.proof_module.filter isLeanName
    | refuse s!"shape.json: {(toJson r.shape.proof_module).compress} is not a Lean name"
  if specMods.contains proofMod then refuse "shape.json: the proof module cannot define the statement's inputs"
  if proofMod == s!"{r.modRoot}.Statement" || proofMod == s!"{r.modRoot}.Final" then
    refuse "shape.json: the proof module cannot be the statement or the final module"
  return (specMods, proofMod)

/-- A record's `excluded`: the shape's, else none. -/
def excludedJ (e : Option (Array String)) : Json := toJson (e.getD #[])
/-- A record's `spec`: the shape's, else null. -/
def specJ (s : Option String) : Json := toJson s

/-! ## The caller route -/

/-- shape.json's caller route: none for the fixed caller, else the any-caller module, proof and gas. -/
def callerRoute (shape : Shape) : CommandElabM (Option (String × T × T)) := do
  let g := (shape.generic.map (·.val)).getD {}
  let caller := g.caller.getD "0x2000"
  let anyc := shape.any_caller
  if caller == "0x2000" then
    if anyc.isSome then refuse "shape.json: any_caller is for generic.caller any; the fixed route claims one caller"
    return none
  if caller != "any" then refuse s!"shape.json: generic.caller must be 0x2000 or any, not {(Json.str caller).compress}"
  unless g.check_sym == some "check_sym_stage0" && g.check_value_sym == some "checkValueSym_stage0" do
    refuse "shape.json: generic.caller any needs the check for every caller (check_sym, check_value_sym)"
  let some a := anyc | refuse "shape.json: generic.caller any needs any_caller {module, proof, gas}"
  unless sameKeys a ["module", "proof", "gas"] do
    refuse "shape.json: generic.caller any needs any_caller {module, proof, gas}"
  let m := a.val.«module».getD ""
  unless isLeanName m do refuse "shape.json: any_caller.module must be a module name"
  return some (m, ← userTerm "proof" a.val.proof, ← userTerm "gas" a.val.gas)

/-- The statement's per-call premise, `shape.premise`, checked against the footprint table of the
contract (`shape.contract`, `shape.fuel`) and the run's export: present exactly when the table has
a row, and then exactly its `premiseText`. A statement that leaves the premise out of a spec whose
functions read mappings is refused, as is one that names a premise the spec does not need. -/
def footprintPremise (r : Run) (shape : Shape) : CommandElabM (Option T) := do
  let contract ← userTerm "contract" shape.contract
  let fuel ← userTerm "fuel" shape.fuel
  let unroll := (shape.generic.bind (·.val.unroll)) == some true
  let tbl ← match ← liftTermElabM (Certify.SpecConnect.tableOfTerms contract.stx fuel.stx
      (nameOf s!"{r.exportNs}.{r.contract}")) with
    | .ok t => pure t
    | .error e => refuse s!"shape.json: the footprint table of the spec does not evaluate: {e}"
  let want := Certify.SpecConnect.premiseText tbl
  if unroll && !tbl.isEmpty then
    refuse "shape.json: a spec whose functions read mappings on the unrolled stage: each call's footprint premise is not stated there"
  match shape.premise, tbl.isEmpty with
  | none, true => return none
  | none, false =>
    refuse s!"shape.json: the spec's functions read mappings, so the statement needs each call's footprint premise (premise: {want})"
  | some p, false =>
    unless p == want do refuse s!"shape.json: premise {p.quote} is not the spec's footprint premise {want}"
    some <$> userTerm "premise" (some p)
  | some p, true =>
    refuse s!"shape.json: premise {p.quote}: the spec's functions read no mapping, so the statement has no premise"

/-- final.py's expected_mode: the driver-fixed Generic.Expected src spec runtimeBytes. -/
def expectedModePlan (r : Run) (valid : T) (sp : SpecOf) (proof : T) (specMods : Array String) (proofMod export_ : String)
    (ctorArgs : Option (Array (String × Nat))) : CommandElabM Plan := do
  let shape := r.shape
  -- The environment premises (the connected theorems' storage separation), as the spec's named
  -- assumptions: the statement is conditional on them, and the published proof takes each in order.
  let env ← (shape.env.getD #[]).mapM fun e => userTerm "e" (some e)
  if ctorArgs.isSome && !env.isEmpty then
    refuse "shape.json: statement expected with constructor arguments takes no assumptions (env)"
  let envStx : Array Term := env.map (·.stx)
  let some nonvac := sp.nonvac | refuse "shape.json: statement expected needs nonvacuous (Spec.Covered's rejections)"
  let unit ← userTerm "source_unit" shape.source_unit
  let sname := shape.source_contract.getD ""
  unless isIdent sname do refuse "shape.json: source_contract must be the contract's name"
  if sname != r.contract then
    refuse s!"shape.json: source_contract {sname} is not --contract {r.contract}, whose export the statement binds"
  let entries := shape.entries.getD #[]
  if entries.isEmpty then refuse "shape.json: entries must list the external functions"
  let storage ← userTerm "storage" shape.storage
  let route ← callerRoute shape
  if ctorArgs.isSome && route.isSome then refuse "shape.json: ctor_args is stated for the fixed caller only"
  let cvars := (ctorArgs.getD #[]).map (·.1)
  let G := "_root_.SolidCore.Verify.Generic"
  let mut entT : Array Term := #[]
  let mut witnesses : Array (Nat × Nat) := #[]
  for e in entries do
    unless sameKeys e ["signature", "fn", "sel", "arity"] do
      refuse "shape.json: each entry is {signature, fn, sel, arity}"
    let sig := e.val.signature.getD ""
    let sigOk := match sig.splitOn "(" with
      | [f, rest] => isIdent f && rest.endsWith ")" &&
          rest.toList.dropLast.all fun c => (c.isLower && c.isAlpha) || c.isDigit || ",[]".contains c
      | _ => false
    let some sel := e.val.sel | refuse s!"shape.json: entry {(toJson e).compress}"
    let some ar := e.val.arity | refuse s!"shape.json: entry {(toJson e).compress}"
    unless sigOk do refuse s!"shape.json: entry {(toJson e).compress}"
    let fn ← userTerm "fn" e.val.fn
    entT := entT.push (← `(($(Syntax.mkStrLit sig), fun _ call => _root_.SolidCore.Refinement.Shapes.genericValid [$fn.stx] ($storage.stx) call)))
    witnesses := witnesses.push (sel, ar)
  -- Each call's footprint premise: the table the spec connection proves every function that reads
  -- mappings under, recomputed from the contract and the export (Certify/SpecConnect/Footprint.lean).
  -- A spec whose functions read mappings is stated under it; one that reads none has no premise.
  let premise? ← footprintPremise r shape
  if premise?.isSome && (route.isSome || ctorArgs.isSome || !env.isEmpty) then
    refuse "shape.json: a statement under each call's footprint premise is for the fixed caller, without constructor arguments or other assumptions (env)"
  let ns := r.ns
  let rbI := r.nsId "runtimeBytes"
  let srcI := r.nsId "src"
  let specI := r.nsId "spec"
  let mut decls ← runtimeDecls r
  decls := decls.push (← exportCodeDecl export_ " The freshly exported bytecode. ")
  let fuel ← userTerm "fuel" shape.fuel
  let gTy (s : String) : Ident := mkIdent (nameOf s!"{G}.{s}")
  decls := decls.push (← `($(mkDoc " The source: solc's AST of the source unit, the contract and SolidCore's fuel. "):docComment
    def src : $(gTy "Source") := ⟨$unit.stx, $(Syntax.mkStrLit sname), $fuel.stx⟩))
  let swDoc := match shape.succeeds_witness with
    | none => ""
    | some sw => " (the allowed statuses and the\npostcondition each with the driver's witness clause: the call \u0060" ++
        (sw.val.«function».getD "") ++ "\u0060 on zero words with no value, from the\nconstructor's slots written with 0, from a pre-state meeting a function spec's precondition, succeeds)"
  let specDoc := " The specification: the default context; one entry per external function; the valid calls,\nallowed statuses and postcondition solar-verify exported in this run" ++ swDoc ++ "; the gas bound. "
  let gasT ← userTerm "gas" shape.gas
  let allowed := sp.allowed.get!; let post := sp.post.get!
  let cIds : Array Ident := cvars.map (mkIdent ·.toName)
  let specCmd ← if cvars.isEmpty then
      `($(mkDoc specDoc):docComment def spec : $(gTy "Spec") where
        Contexts ctx := ctx = $(gTy "Context.default")
        entries := [$entT,*]
        Valid _ := $valid.stx
        Allowed _ := $allowed.stx
        Post _ := $post.stx
        gas _ := $gasT.stx
        assumptions := [$envStx,*])
    else
      `($(mkDoc specDoc):docComment def spec ($cIds* : Nat) : $(gTy "Spec") where
        Contexts ctx := ctx = $(gTy "Context.default")
        entries := [$entT,*]
        Valid _ := $valid.stx
        Allowed _ := $allowed.stx
        Post _ := $post.stx
        gas _ := $gasT.stx
        assumptions := [$envStx,*])
  decls := decls.push specCmd
  -- the statement
  let binding ← r.binding
  let expSrc : T ← if cvars.isEmpty then pure srcI else do
    let ws ← T.list (cvars.map T.id)
    T.paren (← T.app (T.id s!"_root_.{ns}.src.withArgs") #[ws])
  let specRef : T ← if cvars.isEmpty then pure specI else T.paren (← T.app specI (cvars.map T.id))
  let claimArgs ← match premise? with
    | none => pure #[expSrc, specRef, rbI]
    | some p => pure #[← p.paren, expSrc, specRef, rbI]
  let claimHead := if premise?.isSome then "_root_.Certify.Generic.ExpectedUnder" else s!"{G}.Expected"
  let mut claim ← T.app (T.id claimHead) claimArgs
  if let some (_, _, anyGas) := route then
    let anyStx ← `(∀ ctx : $(gTy "Context"), ctx.Ok → ∃ c, $(mkIdent (nameOf s!"_root_.{ns}.src.checked")) = .ok c ∧
        ∀ call, $(mkIdent (nameOf s!"_root_.{ns}.spec.Valid")) ctx call → ∀ gas, ($anyGas.stx) call ≤ gas →
          $(gTy "runAt") ctx gas ($(gTy "runtimeCode") $rbI.stx) call =
            ($(mkIdent (nameOf s!"_root_.{ns}.src.semAt")) ctx).run c call)
    let anyTxt := s!"∀ ctx : {G}.Context, ctx.Ok → ∃ c, _root_.{ns}.src.checked = .ok c ∧\n" ++
      s!"      ∀ call, _root_.{ns}.spec.Valid ctx call → ∀ gas, ({anyGas.txt}) call ≤ gas →\n" ++
      s!"        {G}.runAt ctx gas ({G}.runtimeCode _root_.{ns}.runtimeBytes) call =\n" ++
      s!"          (_root_.{ns}.src.semAt ctx).run c call"
    claim ← T.and claim ⟨anyStx, anyTxt⟩
  if let some cw ← ctorWitness? shape then claim ← T.and claim cw
  if let some cargs := ctorArgs then
    let c ← ctorClaim shape cargs claim
    claim := ⟨c.stx, (c.txt.replace "\n      " "")⟩
  let body ← T.and binding claim
  let anyDoc := if route.isSome then " With the check for every caller, also: in every real context\n(a caller below \u00602 ^ 160\u0060 other than the contract), every valid call and every gas from the\nbound of the checker with contexts on, the exact bytes run from that caller are the source\nrun from it." else ""
  let premDoc := if premise?.isSome then " The allowed statuses and the postcondition are stated on the valid
calls whose keccak256 footprint is separated (`CallFootprintSep`, each call's premise, in the valid
calls of the certified shape); the translation on every valid call." else ""
  decls := decls.push (← statementDecl body (" **The published statement.**" ++ anyDoc ++ premDoc ++ " "))
  decls := decls.push (← r.boundDecl)
  -- the proof
  let boundI := r.nsId "bound"
  let gI (s : String) : Term := ⟨mkIdent (nameOf s!"{G}.{s}")⟩
  let returns := shape.ctor_returns.isSome
  let hyps : Array Ident := ((List.range cvars.size).toArray.map (mkIdent s!"h{·}".toName)) ++
    (if returns then #[mkIdent `hR] else #[])
  -- The assumptions' proofs, in order, from the hypothesis `hA : spec.Assumed`.
  let memOf : Nat → CommandElabM Term := fun k => do
    let mut m : Term ← `(List.Mem.head _)
    for _ in [0:k] do m ← `(List.Mem.tail _ $m)
    pure m
  let mut envArgs : Array Term := #[]
  let hA := mkIdent `hA
  for k in [0:env.size] do envArgs := envArgs.push (← `(($hA _ $(← memOf k))))
  let assumedTac ← if env.isEmpty then `(tactic| rintro - _ rfl) else `(tactic| (intro $hA:ident; rintro _ rfl))
  let proofE : Term := if env.isEmpty then proof.stx else ⟨Syntax.mkApp proof.stx envArgs⟩
  let claimP : Term ← if cvars.isEmpty then pure proofE else do
    let p : Term ← if returns then `(($proof.stx).1) else `(($proof.stx))
    pure ⟨Syntax.mkApp p ((cIds.map (·.raw)) ++ hyps.map (·.raw) |>.map (⟨·⟩))⟩
  let nvT : Term := if cvars.isEmpty then nonvac.stx else ⟨Syntax.mkApp nonvac.stx (cIds.map (⟨·.raw⟩))⟩
  let atDefault : Term ← if cvars.isEmpty then `($(gI "certifiedAt_default") h) else `($(gI "certifiedAt_defaultArgs") h)
  let refineTac ← match route, cvars.isEmpty with
    | none, true => `(tactic| refine ⟨$boundI.stx, $(gI "all_lt_of_eq") $boundI.stx, ⟨⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩, ?_⟩)
    | some (_, anyTerm, _), _ => `(tactic| refine ⟨$boundI.stx, ⟨$(gI "all_lt_of_eq") $boundI.stx, ⟨⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩, ?_⟩,
        fun ctx hctx => by
          obtain ⟨c, hc, h⟩ := ($anyTerm.stx) ctx hctx
          refine ⟨c, hc, fun call hv gas hg => ?_⟩
          rw [$(gI "runtimeCode_eq"):term $boundI.stx]
          exact h call hv gas hg⟩)
    | none, false =>
      if returns then
        `(tactic| refine ⟨$boundI.stx, fun $cIds* $hyps* => ⟨$(gI "all_lt_of_eq") $boundI.stx, ⟨⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩, ?_⟩, ($proof.stx).2⟩)
      else
        `(tactic| refine ⟨$boundI.stx, fun $cIds* $hyps* => ⟨$(gI "all_lt_of_eq") $boundI.stx, ⟨⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩, ?_⟩⟩)
  -- the coverage witnesses: one goal per entry
  let mut witTacs : Array (TSyntax `tactic) := #[]
  for i in [0:witnesses.size] do
    let (s, n) := witnesses[i]!
    let sT : Term := ⟨Syntax.mkNumLit (toString s)⟩
    let nT : Term := ⟨Syntax.mkNumLit (toString n)⟩
    let w ← `(term| ⟨_, _root_.SolidCore.Refinement.Shapes.valid_of_find (sel := $sT) (n := $nT) (_root_.SolidCore.Refinement.Shapes.covers_zeros _) (by decide),
        _root_.SolidCore.Refinement.Shapes.valid_of_find (sel := $sT) (n := $nT) (_root_.SolidCore.Refinement.Shapes.covers_zeros _) (by decide)⟩)
    if i + 1 < witnesses.size then
      witTacs := witTacs.push (← `(tactic| rcases he with rfl | he))
      witTacs := witTacs.push (← `(tactic| · exact $w))
    else
      witTacs := witTacs.push (← `(tactic| subst he))
      witTacs := witTacs.push (← `(tactic| exact $w))
  let proofStx ← `(by
    $refineTac:tactic
    · rintro _ rfl
      exact $(gI "Context.default_ok")
    · rintro _ rfl e he
      simp only [$specI.stx:term, List.mem_cons, List.not_mem_nil, or_false] at he
      $witTacs;*
    · obtain ⟨⟨call, obs, hv, hn⟩, -⟩ := ($nvT)
      exact ⟨_, call, obs, rfl, hv, hn⟩
    · obtain ⟨-, ⟨call, obs, hv, hs, hn⟩⟩ := ($nvT)
      exact ⟨_, call, obs, rfl, hv, hs, hn⟩
    · $assumedTac:tactic
      obtain ⟨c, hc, h⟩ := ($claimP)
      refine ⟨c, hc, ?_⟩
      rw [$(gI "runtimeCode_eq"):term $boundI.stx]
      exact $atDefault)
  let stmtImports := #["Verify.Generic.Expected"] ++ (if cvars.isEmpty then #[] else #["Verify.Generic.ExpectedArgs"]) ++
    (if premise?.isSome then #["Certify.SpecConnect.Under"] else #[]) ++
    #["Verify.ShapeBundle", "Verify.ShapeSpecExport", s!"{r.modRoot}.gen.{r.contract}.Spec",
      s!"{r.modRoot}.gen.{r.contract}.Bytecode"] ++ specMods
  -- the record
  let kind := "certified"
  let mut st := statuses kind shape.spec sp.boundSpec sp.vacuity
  if let some sw := shape.succeeds_witness then
    st := stUpd st "spec" (· ++ "; the exported allowed statuses and postcondition are each strengthened by the " ++
      "witness clause (succeeds_witness.py): " ++ swDescribe sw)
    st := stUpd st "vacuity" fun _ => "proved non-vacuous (NonVacuous in the statement) by the driver's succeeds witness, " ++
      "the spec having no succeeds-if conditions: " ++ swDescribe sw
  if let some av := sp.allowedVac then
    st := stUpd st "termination" (· ++ s!" (the allowed statuses reject nothing: {av})")
    st := stUpd st "vacuity" (· ++ s!"; the allowed statuses: none rejected ({av})")
  let mut extra : List (String × Json) := []
  if let some cargs := ctorArgs then
    extra := extra ++ [("ctor_args", Json.arr (cargs.map fun (v, w) => Json.mkObj [("var", v), ("lt", s!"2 ^ {w}")]))]
    if let some cr := shape.ctor_returns then extra := extra ++ [("ctor_returns", toJson cr)]
  if let some p := premise? then extra := extra ++ [("premise", Json.str p.txt)]
  let record := Json.mkObj (([
    ("module", s!"{r.modRoot}.Final"), ("statement_module", s!"{r.modRoot}.Statement"),
    ("theorem", s!"{ns}.final"), ("kind", kind),
    ("shape", if premise?.isSome then "Certify.Generic.ExpectedUnder" else "SolidCore.Verify.Generic.Expected"),
    ("statement", collapse body.txt), ("nonvacuous", s!"{ns}.NonVacuous"),
    ("vacuity", jstr sp.vacuity), ("allowed_vacuity", jstr sp.allowedVac),
    ("spec_bound_to_export", s!"{r.exportNs}.{r.contract}"),
    ("allowed_bound_to_export", sp.boundAllowed),
    ("succeeds_witness", toJson shape.succeeds_witness),
    ("assumptions", Json.arr (env.map (Json.str ·.txt))), ("excluded", excludedJ shape.excluded), ("spec", specJ shape.spec),
    ("statuses", stObj st),
    ("strongest", sp.boundSpec && sp.vacuity.isNone && sp.allowedVac.isNone)] : List (String × Json)) ++ extra)
  -- The companion's witnesses: the default context, which is Ok; the claim at it, whose contract
  -- is the source's check; every caller's claim at it; the spec's non-vacuity; each entry's valid
  -- call (`valid_of_find`, elaborated against the leaf it closes); for constructor arguments, the
  -- constructor's run on the witness words, else the word 0. Each valid call the facts hold gives
  -- its instance (`genericValid_inst`), with its bound on the argument words, for any function.
  let mut satFacts : Array Term := #[gI "Context.default_ok"]
  if cvars.isEmpty then satFacts := satFacts ++ #[proof.stx, nvT]
  if returns then satFacts := satFacts.push (← `(($proof.stx).2))
  if let some (_, anyTerm, _) := route then
    satFacts := satFacts.push (← `(($anyTerm.stx) $(gI "Context.default") $(gI "Context.default_ok")))
  let satClosers ← witnesses.mapM fun (s, n) => do
    let sT : Term := ⟨Syntax.mkNumLit (toString s)⟩
    let nT : Term := ⟨Syntax.mkNumLit (toString n)⟩
    `(_root_.SolidCore.Refinement.Shapes.valid_of_find (sel := $sT) (n := $nT)
        (_root_.SolidCore.Refinement.Shapes.covers_zeros _) (by decide))
  let sat : SatWitnesses := {
    facts := satFacts, closers := satClosers, data := #[gI "Context.default", ⟨Syntax.mkNumLit "0"⟩],
    derive := #[mkIdent `_root_.Certify.Statement.Companion.genericValid_inst] }
  -- Under the premise: the Shape part's `published` is the translation on every valid call and the
  -- certified shape on the valid calls meeting the premise (`certifiedUnder_of_refines`), and its
  -- `nonvacuous` rejects on calls meeting it; each entry's coverage call meets it by
  -- `footprint_sep` (one kernel evaluation of keccak256 per lemma, Certify/SpecConnect/FootprintMemo.lean).
  let proofStx ← match premise? with
    | none => pure proofStx
    | some _ => do
      let mut witU : Array (TSyntax `tactic) := #[]
      for i in [0:witnesses.size] do
        let (s, n) := witnesses[i]!
        let sT : Term := ⟨Syntax.mkNumLit (toString s)⟩
        let nT : Term := ⟨Syntax.mkNumLit (toString n)⟩
        let w ← `(term| ⟨_, _root_.SolidCore.Refinement.Shapes.valid_of_find (sel := $sT) (n := $nT) (_root_.SolidCore.Refinement.Shapes.covers_zeros _) (by decide),
            (by footprint_sep),
            _root_.SolidCore.Refinement.Shapes.valid_of_find (sel := $sT) (n := $nT) (_root_.SolidCore.Refinement.Shapes.covers_zeros _) (by decide)⟩)
        if i + 1 < witnesses.size then
          witU := witU.push (← `(tactic| rcases he with rfl | he))
          witU := witU.push (← `(tactic| · exact $w))
        else
          witU := witU.push (← `(tactic| subst he))
          witU := witU.push (← `(tactic| exact $w))
      `(by
        refine ⟨$boundI.stx, $(gI "all_lt_of_eq") $boundI.stx, ⟨⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rintro _ rfl
          exact $(gI "Context.default_ok")
        · rintro _ rfl e he
          simp only [$specI.stx:term, List.mem_cons, List.not_mem_nil, or_false] at he
          $witU;*
        · obtain ⟨⟨call, obs, ⟨hv, hp⟩, hn⟩, -⟩ := ($nvT)
          exact ⟨_, call, obs, rfl, hv, hp, hn⟩
        · obtain ⟨-, ⟨call, obs, ⟨hv, hp⟩, hs, hn⟩⟩ := ($nvT)
          exact ⟨_, call, obs, rfl, hv, hp, hs, hn⟩
        · $assumedTac:tactic
          obtain ⟨c, hc, hcomp, h⟩ := ($claimP)
          refine ⟨c, hc, ?_, ?_⟩
          · rw [$(gI "runtimeCode_eq"):term $boundI.stx]
            exact ($(gI "certifiedAt_default") (hcomp.certified (Allowed := fun _ _ => True)
              (Post := fun _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial))).translation
          · rw [$(gI "runtimeCode_eq"):term $boundI.stx]
            exact $(gI "certifiedAt_default") h)
  return { decls, proof := proofStx, stmtImports := dedup stmtImports,
           finalImports := #[s!"{r.modRoot}.Statement", proofMod] ++ (match route with | some (m, _, _) => #[m] | none => #[]),
           record, statementText := body.txt, sat := .ok sat }

/-- final.py's main: the single claim, and bound_mode when pinned_bytes or iteration_bound. -/
def plainMode (r : Run) : CommandElabM Plan := do
  let shape := r.shape
  let kind := shape.kind.getD ""
  unless ["certified", "functional", "compiled", "open_functional"].contains kind do
    refuse "shape.json: kind must be certified, functional, compiled or open_functional"
  let opened := kind == "open_functional"
  if opened && shape.sem.isSome then refuse "shape.json: kind open_functional states a checked source (contract and fuel)"
  unless opened do
    for (k, present) in [("env_ok", shape.env_ok.isSome), ("wide", shape.wide.isSome), ("admit", shape.«admit».isSome)] do
      if present then refuse s!"shape.json: {k} is for kind open_functional only"
  -- the source
  let mut source : Array T := #[]
  let mut contract? : Option T := none
  if shape.sem.isSome then
    if shape.contract.isSome || shape.fuel.isSome then refuse "shape.json: sem/prog and contract/fuel exclude each other"
    source := #[← (← userTerm "sem" shape.sem).paren, ← (← userTerm "prog" shape.prog).paren]
  else
    let contract ← userTerm "contract" shape.contract
    let fuel ← userTerm "fuel" shape.fuel
    let semFn := shape.source_sem.getD "SolidCore.Refinement.solidCore"
    unless isLeanName semFn do refuse "shape.json: source_sem must be a Lean name"
    let rtSem := "SolidCore.Refinement.Generic.Loop.solidCoreRuntime"
    let gRt := (shape.generic.map (·.val)).getD {}
    let rtFlag := gRt.runtime == some true
    -- The runtime-only tier states no constructor, storage or specification.
    let statesMore := shape.spec_export.isSome || shape.allowed_export.isSome || shape.storage.isSome ||
      shape.ctor_args.isSome || shape.ctor_returns.isSome || shape.any_caller.isSome ||
      shape.post.isSome || shape.allowed.isSome
    let genericMore := gRt.ctor.isSome || gRt.storage.isSome || gRt.spec_connect.isSome ||
      gRt.triples.isSome || gRt.checks.isSome
    if (semFn == rtSem || rtFlag) && !(semFn == rtSem && kind == "compiled" && rtFlag &&
        gRt.style == some "core" && !statesMore && !genericMore &&
        gRt.caller.getD "0x2000" == "0x2000") then
      refuse "shape.json: the runtime-only tier needs kind compiled, generic.runtime with style core, source_sem SolidCore.Refinement.Generic.Loop.solidCoreRuntime, the fixed caller and no constructor, storage or specification"
    let fp ← fuel.paren
    let semApp ← (← T.app (T.id s!"_root_.{semFn}") #[fp]).paren
    source := if opened then #[fp, T.id "c"] else #[semApp, T.id "c"]
    contract? := some contract
  let ctorArgs ← ctorArgs? shape kind
  if let some cargs := ctorArgs then
    let fuel ← userTerm "fuel" shape.fuel
    let ws ← T.list (cargs.map (T.id ·.1))
    source := #[← (← T.app (T.id "_root_.SolidCore.Refinement.solidCoreFromArgs")
      #[T.id "_root_.SolidCore.Refinement.callerAddress", ← fuel.paren, ws]).paren, T.id "c"]
  let valid ← userTerm "valid" shape.valid
  let sp ← specOf r shape kind opened valid
  let env ← (shape.env.getD #[]).mapM fun e => userTerm "e" (some e)
  let (specMods, proofMod) ← modules r
  let proof ← userTerm "proof" shape.proof
  let (pinned, ib) ← pinnedAndBound shape kind proofMod specMods
  let shapeT := shapeOfKind kind
  let gas ← if kind == "certified" || kind == "compiled" then pure #[← (← userTerm "gas" shape.gas).paren] else pure #[]
  let exported ← runExport shape r.contract
  let export_ := s!"_root_.{exported}"
  let binders := (List.range env.size).toArray.map (s!"_h{·}")
  let codeT := r.nsId "code"
  let vp ← valid.paren
  let shapeArgs := source ++ #[codeT] ++ (if opened then #[] else #[vp]) ++ sp.specArgs ++ gas
  let shapeApp ← T.app (T.id shapeT) shapeArgs
  let withExists (b : T) : CommandElabM T := do
    match contract? with
    | some c => T.existsOk c b
    | none => pure b
  let withPremises (b : T) : CommandElabM T := do
    let mut acc := b
    for e in env.reverse do
      acc := ⟨← `(($e.stx) → $acc.stx), ""⟩
    let txt := String.join (env.toList.map fun e => s!"({e.txt}) →\n    ")
    return ⟨acc.stx, txt ++ b.txt⟩
  let nonvacDef? : Option Command ← match sp.nonvac with
    | some _ =>
      if opened then do
        let c := callT.stx; let o := obsT.stx
        let admit ← userTerm "admit" shape.«admit»
        let post := sp.post.get!; let allowed := sp.allowed.get!
        let specHalf ← `((∃ (call : $c) (obs : $o), ($valid.stx) call ∧ ∀ (W : _root_.SolidCore.Refinement.World), ¬ ($post.stx) W call obs))
        let body ← match sp.allowedVac with
          | some _ => pure specHalf
          | none => `($specHalf ∧
              (∃ (call : $c) (obs : $o), ($valid.stx) call ∧ obs.success = false ∧
                ∀ (W : _root_.SolidCore.Refinement.World), ($admit.stx) W → ¬ ($allowed.stx) W call obs))
        let doc := " The specification is not vacuous: some valid call has a result it rejects in every world\n" ++
          (match sp.allowedVac with
           | some av => "(the allowed statuses reject nothing: " ++ av ++ ")"
           | none => "and some valid call has a revert no admitted world allows") ++ ". "
        some <$> `($(mkDoc doc):docComment def NonVacuous : Prop := $body)
      else some <$> nonvacDecl valid sp.post.get! sp.allowed.get! sp.allowedVac (ib.map (·.1))
    | none => pure none
  let nvConst := r.nsId "NonVacuous"
  if ctorArgs.isSome && (pinned.isSome || ib.isSome || !env.isEmpty || (shape.statement.isSome && kind != "certified")) then
    refuse "shape.json: ctor_args is stated alone (no pinned_bytes, iteration_bound or env; statement expected only with kind certified)"
  let expected := shape.statement == some "expected"
  if shape.statement.isSome && !expected then refuse "shape.json: statement must be expected when present"
  if expected && (pinned.isSome || ib.isSome) then
    refuse "shape.json: statement expected binds the run's bytes itself (no pinned_bytes or iteration_bound)"
  if expected then
    unless kind == "certified" && sp.boundSpec && sp.boundAllowed && shape.contract.isSome do
      refuse "shape.json: statement expected needs kind certified, spec_export, allowed_export and a checked source"
    return ← expectedModePlan r valid sp proof specMods proofMod export_ ctorArgs
  let binding ← r.binding
  let boundId := r.nsId "bound"
  let mut decls : Array Command ← runtimeDecls r
  let mut statementTxt := ""
  let mut proofStx : Term := ⟨Syntax.missing⟩
  -- The companion's facts: the claim's proof and the spec's non-vacuity, as the final proof uses them.
  let mut satFacts : Array Term := #[]
  let pinnedMod := pinned.map (·.2)
  let stmtImports := #["Verify.Shapes"] ++ (if kind == "compiled" then #["Verify.ShapeGeneric"] else #[]) ++
    (if ctorArgs.isSome then #["SolidCore.Refinement.Generic.StageFrom"] else #[]) ++
    (if opened then #["Verify.ShapeOpen"] else #[]) ++
    (if sp.boundSpec then #["Verify.ShapeBundle", s!"{r.modRoot}.gen.{r.contract}.Spec"] else #[]) ++
    (if sp.boundAllowed then #["Verify.ShapeSpecExport"] else #[]) ++
    #[pinnedMod.getD s!"{r.modRoot}.gen.{r.contract}.Bytecode"] ++ specMods
  let ids : Array Term := binders.map fun b => ⟨mkIdent b.toName⟩
  let bIds : Array Ident := binders.map fun b => mkIdent b.toName
  if pinned.isNone && ib.isNone then
    decls := decls.push (← exportCodeDecl export_ " The freshly exported bytecode the obligations speak of. ")
    if let some d := nonvacDef? then decls := decls.push d
    let mut inner ← withExists shapeApp
    if let some cargs := ctorArgs then inner ← ctorClaim shape cargs inner
    inner ← withPremises inner
    let mut claim ← inner.paren
    if let some cw ← ctorWitness? shape then claim ← T.and claim cw
    if sp.nonvac.isSome then claim ← T.and nvConst claim (sep := " ∧\n    ")
    let body ← T.and binding claim
    let excluded := shape.excluded.getD #[]
    let doc := if opened && !excluded.isEmpty then
        let items := excluded.toList.map fun s => "\n* " ++ s.replace "-/" "- /"
        " **The published statement.**\n\nNot covered (shape.json's \u0060excluded\u0060):\n" ++ String.join items ++ "\n "
      else " **The published statement.** "
    decls := decls.push (← statementDecl body doc)
    decls := decls.push (← r.boundDecl)
    statementTxt := body.txt
    let term : Term ← if env.isEmpty then pure proof.stx else do
      let app : Term := ⟨Syntax.mkApp proof.stx ids⟩
      `(fun $bIds* => $app)
    proofStx ← match sp.nonvac with
      | some nv => `(⟨$boundId.stx, $nv.stx, $term⟩)
      | none => `(⟨$boundId.stx, $term⟩)
    satFacts := satFacts.push term ++ (sp.nonvac.map (·.stx)).toArray
  else
    -- bound_mode
    let mut claim ← withPremises (← withExists shapeApp)
    let mut nvConj := sp.nonvac.isSome
    let mut body : Term := ⟨Syntax.missing⟩
    match ib, sp.nonvac with
    | some (v, n), some nv => do
      let vI := mkIdent v.toName; let hI := mkIdent s!"h{v}".toName
      let nvApp ← T.app nvConst #[T.id v]
      let inner ← T.and nvApp (← claim.paren) (sep := " ∧ ")
      let le ← T.le (T.id v) (T.num n)
      let innerP ← inner.paren
      claim := ⟨← `(∀ ($vI : Nat), $le.stx → $innerP.stx), s!"∀ ({v} : Nat), {v} ≤ {n} →\n      {innerP.txt}"⟩
      let innerT : Term ← if env.isEmpty then `(($proof.stx) $hI) else do
        let p : Term ← `(($proof.stx) $hI)
        let app : Term := ⟨Syntax.mkApp p ids⟩
        `(fun $bIds* => $app)
      body ← `(fun $vI $hI => ⟨($nv.stx) $hI, $innerT⟩)
      nvConj := false
    | some (v, n), none => do
      let vI := mkIdent v.toName; let hI := mkIdent s!"h{v}".toName
      let le ← T.le (T.id v) (T.num n)
      let cP ← claim.paren
      claim := ⟨← `(∀ ($vI : Nat), $le.stx → $cP.stx), s!"∀ ({v} : Nat), {v} ≤ {n} →\n      {cP.txt}"⟩
      let p : Term ← `(($proof.stx) $hI)
      let app : Term := ⟨Syntax.mkApp p ids⟩
      body ← `(fun $vI $hI $bIds* => $app)
    | none, _ => do
      body ← if env.isEmpty then `(($proof.stx)) else do
        let p : Term ← `(($proof.stx))
        let app : Term := ⟨Syntax.mkApp p ids⟩
        `(fun $bIds* => $app)
    let mut first := boundId
    let mut bindingT := binding
    let mut thms : Array Command := #[]
    match pinned with
    | some (pb, _) => do
      let rb := r.nsId "runtimeBytes"
      decls := decls.push (← `($(mkDoc " The runtime bytes this run emitted, as code: what the statement's shape speaks of. "):docComment
        def code : ByteArray := ⟨($(mkIdent (nameOf s!"_root_.{r.ns}.runtimeBytes.map")) UInt8.ofNat).toArray⟩))
      bindingT := ⟨← `(($pb.stx) = $rb.stx), s!"({pb.txt}) = _root_.{r.ns}.runtimeBytes"⟩
      let codeC := r.nsId "code"
      let fresh := r.nsId "runtime_is_fresh"
      thms := #[← `(
          theorem runtime_is_fresh : ($pb.stx) = $rb.stx :=
            @of_decide_eq_true _ (instDecidableEqList _ _) (by decide +kernel)),
        ← `($(mkDoc " The proof's code is the statement's \u0060code\u0060: the byte list the proof was built on, bound to this\nrun's bytes by \u0060runtime_is_fresh\u0060 (the kernel's evaluation of the equality of the two literals). "):docComment
          theorem code_eq : (⟨(($pb.stx).map UInt8.ofNat).toArray⟩ : ByteArray) = $codeC.stx :=
            congrArg (fun l : List Nat => (⟨(l.map UInt8.ofNat).toArray⟩ : ByteArray)) $fresh.stx)]
      first := fresh
    | none => do
      decls := decls.push (← exportCodeDecl export_ " The freshly exported bytecode the obligations speak of. ")
      thms := #[← r.boundDecl]
    if let some d := nonvacDef? then decls := decls.push d
    let claimP ← claim.paren
    let stmt ← if nvConj then T.and bindingT (← T.and nvConst claimP (sep := " ∧\n    ")) else T.and bindingT claimP
    decls := decls.push (← statementDecl stmt) ++ thms
    statementTxt := stmt.txt
    let codeEq := r.nsId "code_eq"
    let carry : Array (TSyntax `tactic) ← if pinned.isSome then pure #[← `(tactic| rw [← $codeEq.stx:term])] else pure #[]
    let nvTac : Array (TSyntax `tactic) ← match sp.nonvac, ib with
      | some nv, none => pure #[← `(tactic| refine ⟨$nv.stx, ?_⟩)]
      | _, _ => pure #[]
    satFacts := satFacts.push body ++ (if ib.isNone then (sp.nonvac.map (·.stx)).toArray else #[])
    proofStx ← `(by
      refine ⟨$first.stx, ?_⟩
      $nvTac;*
      $carry;*
      exact $body)
  let mut st := statuses kind shape.spec sp.boundSpec sp.vacuity
  if let some av := sp.allowedVac then
    st := stUpd st "termination" (· ++ s!" (the allowed statuses reject nothing: {av})")
    st := stUpd st "vacuity" (· ++ s!"; the allowed statuses: none rejected ({av})")
  let mut extra : List (String × Json) := []
  if let some (pb, pm) := pinned then
    extra := extra ++ [("fresh_binding", Json.mkObj [("theorem", s!"{r.ns}.runtime_is_fresh"),
      ("pinned_bytes", pb.txt), ("pinned_module", pm)])]
  if let some (v, n) := ib then extra := extra ++ [("iteration_bound", Json.mkObj [("var", v), ("max", n)])]
  if let some cargs := ctorArgs then
    extra := extra ++ [("ctor_args", Json.arr (cargs.map fun (v, w) => Json.mkObj [("var", v), ("lt", s!"2 ^ {w}")]))]
    if let some cr := shape.ctor_returns then extra := extra ++ [("ctor_returns", toJson cr)]
  let strongest := kind == "certified" && sp.boundSpec && sp.vacuity.isNone && sp.allowedVac.isNone
  let record := Json.mkObj (([
    ("module", s!"{r.modRoot}.Final"), ("statement_module", s!"{r.modRoot}.Statement"),
    ("theorem", s!"{r.ns}.final"), ("kind", kind),
    ("shape", (shapeT.drop 7).toString), ("statement", collapse statementTxt),
    ("nonvacuous", if sp.nonvac.isSome then .str s!"{r.ns}.NonVacuous" else .null),
    ("vacuity", jstr sp.vacuity), ("allowed_vacuity", jstr sp.allowedVac),
    ("spec_bound_to_export", if sp.boundSpec then .str s!"{r.exportNs}.{r.contract}" else .null),
    ("allowed_bound_to_export", sp.boundAllowed),
    ("succeeds_witness", toJson shape.succeeds_witness),
    ("assumptions", Json.arr (env.map (Json.str ·.txt))),
    ("excluded", excludedJ shape.excluded), ("spec", specJ shape.spec),
    ("statuses", stObj st), ("strongest", strongest)] : List (String × Json)) ++ extra)
  return { decls, proof := proofStx, stmtImports := dedup stmtImports,
           finalImports := #[s!"{r.modRoot}.Statement", proofMod], record,
           statementText := statementTxt,
           sat := .ok { facts := satFacts, data := #[⟨Syntax.mkNumLit "0"⟩] } }

end Certify.Statement
