import Certify.Loop.ResourcesCore
import Verify.ShapeGeneric
import SolarTV.Composition
import Verify.LoopSource.Equiv.EraseLoopFinal
import Verify.LoopSource.Invariant.Final
import Verify.Phase3.Route.FinalW
import Verify.Spec.TreeLoopFrame
import SolidCore.Refinement.KernelRfl

/-!
# The loop route's composition commands

The command forms of solar's `loop_final.py` modules of a loop function:

* `certify_loop_valid`: `Loop/<fn>/Valid` (`LoopValid`), the published statement's valid calls, the
  same term as the resource module's `Valid`;
* `certify_loop_join`: `Loop/<fn>/Join` (`LoopJoin` for one function), the loop's published theorem:
  `EraseLoopFinal.final_of_generated` (erasure route) or `Invariant.Final.final_of_whileW`
  (while-inferred route) applied to the generator's obligations, the backend stage and the
  fixed-fuel premises; when the export specifies the function, `Phase3.Route.final_of_obl_spec`
  (erasure route) or `final_of_whileW_spec` (while route) with the spec bridge's theorem, restated
  in the fixed frame (`TreeLoop.certified_ctx0`). The call premises (`hsub`, `value`) are
  loop_final.py's `hsub_proof` and `value_proof` texts for any number of uint256 arguments
  (bounded loops: the limit is an argument);
* `certify_loop_parts`: the several-function `LoopJoin`, which only imports each function's join;
  the command checks that there is at least one, and that each is a theorem stating exactly
  `join`'s statement (`joinType`) about the run's contract, its resource module's bytecode, its
  valid calls, its `loop_fuel`'s bound and gas and its spec, closed under Lean's three axioms.

The input is JSON (`ValidInput`, `JoinInput`); the declarations have the names and statements the
Python wrote as text, and the kernel checks them as before. A declaration that does not check
refuses with `{"ok":false,"step":"join","reason":"<decl>: ..."}`.
-/

namespace Certify.Loop.Final

open Lean Elab Command
open Certify.Loop

set_option hygiene false

def num (n : Nat) : Term := Syntax.mkNumLit (toString n)

/-- `certify_loop_valid`'s input. -/
structure ValidInput where
  ns : String
  call : CallShape
  deriving FromJson, Repr, Inhabited

def runValid (j : Json) : CommandElabM Unit := do
  let v : ValidInput ← decode "valid" j
  let ns := identOf v.ns
  let body ← liftMacroM (validBody v.call)
  elabCommand (← `(command| namespace $ns))
  elabCommand (← `(command| open SolarTV SolarTV.Machine SolidCore.Refinement))
  elabDecl "valid" "valid" (← `(command| def valid (K : Nat) (call : Call) : Prop := $body))
  elabCommand (← `(command| end $ns))

syntax (name := loopValid) "certify_loop_valid " (str <|> ident) : command

@[command_elab loopValid]
def elabLoopValid : CommandElab := fun stx => do runValid (← jsonOfSource stx[1])

/-- The spec bridge of a join: the export's bundle and the bridge's theorem. -/
structure SpecIn where
  bundle : String
  loopSpec : String
  /-- `LoopCore.contract?`, which `core_eq` states is the statement's checked contract. -/
  core : String
  deriving FromJson, Repr, Inhabited

/-- `certify_loop_join`'s input. -/
structure JoinInput where
  ns : String
  /-- The contract's name in the source unit. -/
  contract : String
  /-- The statement's source unit, e.g. `Certified.x.Src.importedSourceUnit`. -/
  source : String
  call : CallShape
  /-- The generator's obligations namespace, e.g. `Certified.x.Loops.f`. -/
  loops : String
  /-- The resource module's namespace. -/
  resources : String
  /-- The valid calls, e.g. `Certified.x.Loop.f.Valid.valid`. -/
  valid : String
  /-- The backend stage, e.g. `SolarTV.Milestone.X.x_mir_to_evmir`. -/
  stage : String
  /-- `erasure` or `while`. -/
  route : String
  Kmax : Nat
  per_iteration_gas : Nat
  exit_gas : Nat
  /-- The ABI widths and word returns `sigOf` gives. -/
  widths : List Nat
  words : Bool
  spec : Option SpecIn := none
  deriving FromJson, Repr, Inhabited

/-- loop_final.py's `hsub_proof` for `n ≥ 1` ABI arguments and a bounded loop: every valid call is a
call of the selector with clean argument words. The same text the Python wrote, parsed as a term. -/
def hsubText (n : Nat) : String :=
  let args := (List.range n).map (fun i => s!"a{i}")
  let hs := (List.range n).map (fun i => s!"h{i}")
  let pat := ", ".intercalate (["σ"] ++ args ++ hs ++ ["-", "rfl"])
  let lst := "[" ++ ", ".intercalate args ++ "]"
  let alts := " | ".intercalate (List.replicate n "rfl")
  let mem := "fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; " ++
    s!"rcases hx with {alts}{if n > 1 then " <;> " else "; "}assumption"
  let bs := hs.map (fun h => s!"Nat.le_of_lt_succ {h}")
  let conj := if n == 1 then bs.headD "" else "⟨" ++ ", ".intercalate bs ++ "⟩"
  let clean := "by simp only [SolidCore.Refinement.Generic.argsClean, SolidCore.Refinement.Generic.argOk_max, " ++
    "Bool.and_true, Bool.and_eq_true, " ++ s!"decide_eq_true_eq]; exact {conj}"
  s!"(by\n      rintro call ⟨{pat}⟩\n      exact ⟨σ, {lst}, rfl, {mem}, {clean}, rfl⟩)"

/-- loop_final.py's `value_proof` for `n` ABI arguments and a bounded loop: every valid call carries
no value. -/
def valueText (n : Nat) : String :=
  let pat := ", ".intercalate (["σ"] ++ (List.range n).map (fun i => s!"a{i}") ++ List.replicate n "-" ++ ["-", "rfl"])
  s!"(by rintro call ⟨{pat}⟩; rfl)"

/-- Parses a proof term's text, refusing at `step` when it does not parse. -/
def parseTerm (step text : String) : CommandElabM Term := do
  match Parser.runParserCategory (← getEnv) `term text "<certify>" with
  | .ok stx => pure ⟨stx⟩
  | .error e => refuseRecord step s!"the proof term does not parse: {e}"

/-- The statement of a loop function's join, with `K` free: the contract `cname` of the source
unit `src` checks, and `Shapes.Certified` holds of it on `code` for the valid calls `valid K`, with the
gas `K * pi + ex`; the allowed statuses and the specification are `True`, or the bundle's
(`bundleAllowed`/`bundlePost` in the fixed frame) when the export specifies the function.
`certify_loop_join` states `join` with it and `certify_loop_parts` checks each join against it
(`joinType`). -/
def joinBody (src : Ident) (cname : StrLit) (code valid : Ident) (pi ex : Term) (bundle : Option Ident) :
    MacroM Term := do
  let (allowed, post) ← match bundle with
    | none => pure (← `(fun _ _ => True), ← `(fun _ _ => True))
    | some bd => pure (
        ← `(SolidCore.Refinement.Shapes.bundleAllowed $bd (fun _ => SolidCore.Spec.TreeLoop.ctx0)),
        ← `(SolidCore.Refinement.Shapes.bundlePost $bd (fun _ => SolidCore.Spec.TreeLoop.ctx0)
              SolidCore.Refinement.Shapes.idStep))
  `(∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract $src $cname = .ok c ∧
      SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c
        $code ($valid K) $allowed $post (fun _ => K * $pi + $ex))

/-- The whole bounded join: `∀ {K : Nat}, K ≤ Kmax → joinBody …`, the type of `join`. -/
def joinType (src : Ident) (cname : StrLit) (code valid : Ident) (kmax pi ex : Nat)
    (bundle : Option Ident) : MacroM Term := do
  let body ← joinBody src cname code valid (num pi) (num ex) bundle
  `(∀ {K : Nat}, K ≤ $(num kmax) → $body)

def runJoin (j : Json) : CommandElabM Unit := do
  let r : JoinInput ← decode "join" j
  unless r.call.nargs ≥ 1 && r.call.limit.kind == "arg" && r.call.limit.index < r.call.nargs do
    refuseRecord "join" s!"not ported: {r.call.nargs} ABI arguments, limit {r.call.limit.kind} {r.call.limit.index}"
  unless r.route == "erasure" || r.route == "while" do
    refuseRecord "join" s!"not ported: route {r.route}"
  let hsub ← parseTerm "join" (hsubText r.call.nargs)
  let value ← parseTerm "join" (valueText r.call.nargs)
  let ns := identOf r.ns
  let src := identOf r.source
  let cname := Syntax.mkStrLit r.contract
  let sel := num r.call.sel
  let L (s : String) := identOf (r.loops ++ "." ++ s)
  let R (s : String) := identOf (r.resources ++ "." ++ s)
  let valid := identOf r.valid
  let stage := identOf r.stage
  let kmax := num r.Kmax
  let pi := num r.per_iteration_gas
  let ex := num r.exit_gas
  let cmds : Array (String × Syntax) ← liftMacroM do
    let ws : Array Term := r.widths.toArray.map num
    let wb : Term ← if r.words then `(true) else `(false)
    let sigVal ← `((some ([$ws,*], $wb)))
    let mut out : Array (String × Syntax) := #[]
    out := out.push ("sigV", ← `(command| def sigV : Option (List Nat × Bool) :=
      Verify.LoopSource.Equiv.EraseLoopFinal.sigOf (SolidCore.Solidity.TypeCheck.CheckedInput.contract $src $cname) $sel))
    out := out.push ("sig_eq", ← `(command| kernel_rfl sig_eq sigV $sigVal))
    out := out.push ("sigOf_eq", ← `(command| theorem sigOf_eq :
        Verify.LoopSource.Equiv.EraseLoopFinal.sigOf (SolidCore.Solidity.TypeCheck.CheckedInput.contract $src $cname) $sel = some ([$ws,*], $wb) :=
      sig_eq))
    let stageT ← `(($stage SolidCore.Refinement.Shapes.oracle))
    let loopsT ← `((fun call hv => $(R "loops") SolidCore.Refinement.Shapes.oracle K call hv))
    match r.spec with
    | none =>
      let proof ← if r.route == "erasure" then
          `(Verify.LoopSource.Equiv.EraseLoopFinal.final_of_generated (by decide) $(L "erasedOf_eq")
              sigOf_eq $(L "leaves") $(L "seqs") $(L "valid") $(L "same")
              $stageT (fun _ => trivial) $(R "check_ok")
              $hsub
              ($(R "inhabited") K) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
              $loopsT (by decide) (by decide) (by omega))
        else
          `(Verify.LoopSource.Invariant.Final.final_of_whileW (by decide) $(L "whileOf_eq")
              sigOf_eq $(L "src_seqs") $(L "src_valid") $(L "leaves") $(L "seqs") $(L "valid") $(L "same")
              $stageT (fun _ => trivial) $(R "check_ok")
              $hsub
              ($(R "inhabited") K) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
              $loopsT (by decide) (by decide) (by omega))
      let body ← joinBody src cname (R "code") valid pi ex none
      out := out.push ("join", ← `(command| theorem join {K : Nat} (hK : K ≤ $kmax) : $body :=
        $proof))
    | some sp =>
      let bd := identOf sp.bundle
      let core := identOf sp.core
      let ls := identOf sp.loopSpec
      out := out.push ("core_eq", ← `(command| theorem core_eq : $core = SolidCore.Solidity.TypeCheck.CheckedInput.contract $src $cname := rfl))
      -- The erasure route: `final_of_obl_spec` with the bridge's `LoopSpec` of the core module's
      -- contract; the while route: `final_of_whileW_spec` with the bridge's `WhileSpec`.
      let inner ← if r.route == "erasure" then
          `(Verify.Phase3.Route.final_of_obl_spec (bd := $bd) (by decide) $(L "erasedOf_eq")
              sigOf_eq $(L "leaves") (Verify.LoopSource.Equiv.Inv.obl_of_seqs $(L "seqs") $(L "valid")) $(L "same")
              (fun c hc => $ls (core_eq.trans hc))
              $stageT (fun _ => trivial) $(R "check_ok")
              $hsub
              ($(R "inhabited") K)
              $loopsT (by decide) (by decide) (by omega))
        else
          `(Verify.LoopSource.Invariant.Final.final_of_whileW_spec (bd := $bd) (by decide) $(L "whileOf_eq")
              sigOf_eq $(L "src_seqs") $(L "src_valid") $(L "leaves") $(L "seqs") $(L "valid") $(L "same")
              (by rw [← core_eq]; exact $ls)
              $stageT (fun _ => trivial) $(R "check_ok")
              $hsub
              ($(R "inhabited") K)
              $loopsT (by decide) (by decide) (by omega))
      let body ← joinBody src cname (R "code") valid pi ex (some bd)
      out := out.push ("join", ← `(command| theorem join {K : Nat} (hK : K ≤ $kmax) : $body := by
        have h0 : ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract $src $cname = .ok c ∧
            SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c
              $(R "code") ($valid K) (SolidCore.Refinement.Shapes.bundleAllowed $bd SolidCore.Refinement.Shapes.ctxOfCall)
              (SolidCore.Refinement.Shapes.bundlePost $bd SolidCore.Refinement.Shapes.ctxOfCall SolidCore.Refinement.Shapes.idStep)
              (fun _ => K * $pi + $ex) ∧ SolidCore.Spec.TreeLoop.ExportedFor c $bd $sel :=
          $inner
        obtain ⟨c, hc, h, -⟩ := h0
        exact ⟨c, hc, SolidCore.Spec.TreeLoop.certified_ctx0 $value h⟩))
    pure out
  elabCommand (← `(command| namespace $ns))
  for (d, stx) in cmds do
    elabDecl "join" d stx
  checkAxioms "join" (nameOf r.ns ++ `join)
  elabCommand (← `(command| end $ns))

syntax (name := loopJoin) "certify_loop_join " (str <|> ident) : command

@[command_elab loopJoin]
def elabLoopJoin : CommandElab := fun stx => do runJoin (← jsonOfSource stx[1])

/-- One loop function's join in `certify_loop_parts`'s input: the theorem, the resource module's
bytecode and the valid calls its statement names. -/
structure PartJoin where
  join : String
  /-- The resource module's `code`, e.g. `Certified.x.Loop.f.Resources.code`. -/
  code : String
  /-- The valid calls, e.g. `Certified.x.Loop.f.Valid.valid`. -/
  valid : String
  /-- The iteration bound and gas of the function's `loop_fuel`, as `certify_loop_join` reads them. -/
  Kmax : Nat
  per_iteration_gas : Nat
  exit_gas : Nat
  /-- The export's bundle, when the function's join states its spec (`certify_loop_join`'s `spec`). -/
  bundle : Option String := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- `certify_loop_parts`'s input: the run's contract, its source unit and each loop function's
join. -/
structure PartsInput where
  /-- The contract's name in the source unit. -/
  contract : String
  /-- The statement's source unit, e.g. `Certified.x.Src.importedSourceUnit`. -/
  source : String
  joins : List PartJoin
  deriving FromJson, Repr, Inhabited

/-- The type `runJoin` gives the join `jn` of the contract `contract` of the source unit `src`
(`joinType`), elaborated. -/
def expectedJoin (src : Name) (contract : String) (jn : PartJoin) : TermElabM Expr := do
  let stx ← liftMacroM <| joinType (mkIdent src) (Syntax.mkStrLit contract) (identOf jn.code)
    (identOf jn.valid) jn.Kmax jn.per_iteration_gas jn.exit_gas (jn.bundle.map identOf)
  Term.withoutErrToSorry do
    let e ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

/-- Whether `ty` is exactly the statement `runJoin` gives the join `jn` (`expectedJoin`), up to
binder names: `∀ {K : Nat}, K ≤ Kmax → ∃ c, CheckedInput.contract src contract = .ok c ∧
Shapes.Certified S c code (valid K) Allowed Post gas`, every binder type, the bound, the semantics,
the allowed statuses, the specification and the gas included; or why the expected statement does
not elaborate. -/
def isJoinStatement (src : Name) (contract : String) (jn : PartJoin) (ty : Expr) :
    TermElabM (Except String Bool) := do
  let e ← try expectedJoin src contract jn
    catch ex => return .error (← ex.toMessageData.toString)
  if e.hasMVar || e.hasSorry then return .error "the expected statement has metavariables or sorry"
  return .ok (ty == e)

/-- The several-function join: at least one join, each a theorem with exactly `runJoin`'s statement
about the run's contract (`isJoinStatement`), closed under Lean's three axioms. A declaration that only
has a join's name, or no join at all, is refused. -/
def runParts (j : Json) : CommandElabM Unit := do
  let p : PartsInput ← decode "parts" j
  if p.joins.isEmpty then
    refuseRecord "parts" "no loop function's join: the run has no loop route"
  for jn in p.joins do
    let some ci := (← getEnv).find? (nameOf jn.join)
      | refuseRecord "parts" s!"{jn.join}: no such join"
    unless ci.isThm do
      refuseRecord "parts" s!"{jn.join}: not a theorem"
    match ← liftTermElabM (isJoinStatement (nameOf p.source) p.contract jn ci.type) with
    | .error e => refuseRecord "parts" s!"{jn.join}: the expected join does not elaborate: {e}"
    | .ok false =>
      refuseRecord "parts" s!"{jn.join}: not the join of {p.contract} on {jn.code} and {jn.valid} with Kmax {jn.Kmax}, gas K * {jn.per_iteration_gas} + {jn.exit_gas}{(jn.bundle.map (s!" and the spec of " ++ ·)).getD ""}"
    | .ok true => pure ()
    checkAxioms "parts" (nameOf jn.join)

syntax (name := loopParts) "certify_loop_parts " (str <|> ident) : command

@[command_elab loopParts]
def elabLoopParts : CommandElab := fun stx => do runParts (← jsonOfSource stx[1])

end Certify.Loop.Final
