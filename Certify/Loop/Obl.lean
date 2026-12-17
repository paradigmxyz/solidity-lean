import Certify.Loop.OblTerm
import Verify.LoopSource.Equiv.Emit
import SolidCore.Refinement.KernelRfl
import Verify.Phase3.Infer.SeqW
import Certify.Rules.Seq

/-!
# `certify_loop_obligations`: a loop's obligation modules, as a command (erasure route)

For a function whose body `eraseLoopStmt` erases (one counted `for` loop), the loop route states
the leaves of its cut-point check, the source tree, an invariant and a measure inferred from
traced runs, the sequents and their proofs, and the theorems `leaves`, `tree`, `seqs`, `valid` and
`obl`. They are split over modules that build in parallel:

* `certify_loop_obligations NS data (stage0 := …) (cut := …) (contract := …) (sel := …) (nargs := …)`
  declares `le`, `li`, `T`, `I`, `μ`, the unique sequents `q0`, `q1`, … and `ss` in `NS`;
* `certify_loop_obligations NS valid J of K` (importing the data module) proves `v_i : Seq.Valid q_i`
  for the `J`-th of `K` chunks of the unique sequents;
* `certify_loop_obligations NS obl (…the data module's arguments…)` (importing the data and every
  valid module) declares `leaves`, the erasure's `br`, `erasedV`, `Te`, `erased_eq` (`kernel_rfl`),
  `erasedOf_eq`, `erased`, `loop_tree`, `same`, `tree`, `seqs`, `valid` and `obl`.

`plan` is `Verify.LoopSource.Equiv.GenObl.run`'s computation, without its text: the same checks in
the same order, refusing with the same reasons. The command evaluates it in the interpreter; every
fact the declarations state is checked by the kernel, so nothing here is trusted. A refusal is the
error `{"ok":false,"step":"obligations","reason":…}`.
-/

namespace Certify.Loop.Obl

open Lean Meta Elab Term Command
open SolidCore.Refinement.Generic Verify.LoopSource.Equiv Verify.LoopSource.Equiv.Inv
open Verify.LoopSource.Equiv.GenObl (Config srcOfErasure erasedOf slots)

/-- What the obligation modules state, as values. -/
structure Plan where
  le : List (Facts × Out)
  li : List (Facts × Out)
  T : Tree
  I : List F
  μ : WExpr
  /-- The sequents without repeats, in first-occurrence order (`q_i`). -/
  uniq : List Seq
  /-- The sequents, as indices into `uniq` (`ss`). -/
  idx : List Nat
  nargs : Nat
  /-- The erasure and its tree. -/
  b : Br
  Te : Tree

/-- A configuration with the values only (the names are the command's syntax). -/
def cfgOf (stage0 : SolarTV.MIR.Lowered.Module) (cut : Cut) (c? : GenObl.Checked) (sel nargs fuel : Nat) : Verify.LoopSource.Equiv.GenObl.Config :=
  { stage0, stage0Name := "", cut, cutName := "", contract? := c?, contractName := "", sel, nargs,
    imports := [], pre := "", ns := "", root := "", files := 1, fuel }

/-- Infer MIR obligations for a source tree computed by any of the erasures.
New candidates can change search but not the sequents the kernel checks.
The calls are only a filter for proposals, never the domain of the proof. -/
def planFor (nargs : Nat) (cut : Cut) (le li : List (Facts × Out)) (b : Br) (Te T : Tree)
    (calls : List Val) (extras : List F := []) (ranks : List WExpr := []) : Except String Plan := do
  let vals := traceVals nargs le li calls 20
  let I := (inferT nargs cut.nhw le li vals ++ extras.filter fun f => vals.all (holdsB · f)).eraseDups
  let ms := measures nargs li ++ ranks
  let accepted? := ms.findSome? fun μ =>
    if vals.all (fun σ => match leafAt σ li with
        | some (.back hs) => decide ((Inv.sub nargs hs μ).eval σ < μ.eval σ)
        | _ => true) then
      (allSeqs nargs cut.cases T le li I μ).map (μ, ·)
    else none
  let some (μ, ss) := accepted?
    | throw s!"no accepted measure among {ms.length} candidates"
  let probe := calls ++ vals
  if let some (_, i) := (ss.zipIdx.filter fun (q, _) => probe.any fun σ =>
      q.1.all (holdsB σ) && match q.2 with | some goal => !holdsB σ goal | none => true).head? then
    throw s!"the source tree disagrees with the MIR: sequent {i} has a counterexample"
  let uniq := ss.eraseDups
  return { le, li, T, I, μ, uniq, idx := ss.map uniq.idxOf, nargs, b, Te }

/-- One measured loop before choosing an invariant. In particular no
candidate can set the target of the comparison or choose the leaves. -/
structure Goal where
  le : List (Facts × Out)
  li : List (Facts × Out)
  b : Br
  Te : Tree
  T : Tree

def erasedGoal (stage0 : SolarTV.MIR.Lowered.Module) (cut : Cut) (c? : GenObl.Checked)
    (sel nargs fuel : Nat) : Except String Goal := do
  let cfg := cfgOf stage0 cut c? sel nargs fuel
  let some (le, li) := cut.check .off stage0 sel nargs
    | throw "cut.check is none: the certificate does not match the MIR"
  let src ← srcOfErasure cfg
  let some (_, b, Te) := erasedOf c? sel fuel
    | throw "erasedOf disagrees with the erasure computed here"
  return ⟨le, li, b, Te, src.T⟩

/-- **The plan**: `GenObl.run`'s checks and inference on the erasure route. -/
def plan (stage0 : SolarTV.MIR.Lowered.Module) (cut : Cut) (c? : GenObl.Checked) (sel nargs fuel : Nat) :
    Except String Plan := do
  let g ← erasedGoal stage0 cut c? sel nargs fuel
  planFor nargs cut g.le g.li g.b g.Te g.T (callsOf nargs slots)

@[implemented_by Certify.Loop.evalUnsafe]
opaque evalPlan' (α : Type) [Inhabited α] (ty e : Expr) : MetaM α

/-- The plan's type. -/
def planTy : Expr := mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) (mkConst ``Plan)

/-! ## The command -/

declare_syntax_cat oblPart (behavior := both)
syntax (name := partData) &"data" : oblPart
syntax (name := partValid) &"valid " num &" of " num : oblPart
syntax (name := partObl) &"obl" : oblPart

/-- An argument: `(name := term)`. -/
syntax oblArg := "(" ident " := " term ")"

/-- **The loop's obligation modules** (erasure route); see the module documentation. -/
syntax (name := loopObl) "certify_loop_obligations " ident ppSpace oblPart (ppSpace oblArg)* : command

/-- The arguments by name. -/
def argsOf (stx : Array Syntax) : CommandElabM (Std.HashMap Name Term) := do
  let mut m : Std.HashMap Name Term := {}
  for a in stx do
    match a with
    | `(oblArg| ($n:ident := $t)) =>
      if m.contains n.getId then throwErrorAt n "duplicate argument {n.getId}"
      m := m.insert n.getId t
    | _ => throwErrorAt a "bad argument"
  return m

def arg (m : Std.HashMap Name Term) (n : Name) : CommandElabM Term := do
  let some t := m[n]? | throwError "certify_loop_obligations: missing argument ({n} := …)"
  return t

/-- A closed natural number argument, evaluated. -/
def natArg (t : Term) : CommandElabM Nat := liftTermElabM do
  let e ← elabTermEnsuringType t (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  evalPlan' Nat (mkConst ``Nat) e

/-- The common inputs: the cut's and the stage's names, the contract term, the selector, the
argument count and the statement fuel, as numerals. -/
structure Inputs where
  stage0 : Ident
  cut : Ident
  contract : Term
  sel : Nat
  nargs : Nat
  fuel : Nat

def inputsOf (m : Std.HashMap Name Term) : CommandElabM Inputs := do
  let identArg (n : Name) : CommandElabM Ident := do
    let t ← arg m n
    unless t.raw.isIdent do throwErrorAt t "({n} := …) takes a constant's name"
    return ⟨t.raw⟩
  let stage0 ← identArg `stage0
  let cut ← identArg `cut
  let contract ← arg m `contract
  let sel ← natArg (← arg m `sel)
  let nargs ← natArg (← arg m `nargs)
  let fuel ← match m[`fuel]? with
    | some t => natArg t
    | none => pure (2 ^ 256 + 8)
  -- The constants by their full names, as the statements name them.
  let full (i : Ident) : CommandElabM Ident := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
    return mkIdent n
  return { stage0 := ← full stage0, cut := ← full cut, contract, sel, nargs, fuel }

/-- Evaluate the plan, or refuse at `step`. -/
def runPlan (inp : Inputs) (step : String) : CommandElabM Plan := do
  let r ← liftTermElabM do
    let t ← `(Certify.Loop.Obl.plan $(inp.stage0) $(inp.cut) ($(inp.contract)) $(numTerm inp.sel)
      $(numTerm inp.nargs) $(numTerm inp.fuel))
    let e ← elabTermEnsuringType t planTy
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    evalPlan' (Except String Plan) planTy e
  match r with
  | .ok p => return p
  | .error why => Certify.Loop.refuse step why

def qName (i : Nat) : Ident := mkIdent (Name.mkSimple s!"q{i}")
def vName (i : Nat) : Ident := mkIdent (Name.mkSimple s!"v{i}")

/-- Deduplicated sequents and the ordered list the kernel must rederive. -/
def seqTerms (uniq : List Seq) (idx : List Nat) : TermElabM (Array (TSyntax `command)) := do
  let mut cs : Array (TSyntax `command) := #[]
  for (s, i) in uniq.zipIdx do
    cs := cs.push (← `(command| def $(qName i) : Verify.LoopSource.Equiv.Inv.Seq := $(← valTerm s)))
  let refs : Array Term := (idx.map fun i => (qName i : Term)).toArray
  cs := cs.push (← `(command| def $(mkIdent `ss) : List Verify.LoopSource.Equiv.Inv.Seq := [$refs,*]))
  return cs

/-- The data module's declarations. -/
def dataCmds (p : Plan) : CommandElabM (Array (TSyntax `command)) := liftTermElabM do
  let mut cs : Array (TSyntax `command) := #[]
  cs := cs.push (← `(command| def $(mkIdent `le) : List (SolidCore.Refinement.Generic.Facts × Verify.LoopSource.Equiv.Out) := $(← valTerm p.le)))
  cs := cs.push (← `(command| def $(mkIdent `li) : List (SolidCore.Refinement.Generic.Facts × Verify.LoopSource.Equiv.Out) := $(← valTerm p.li)))
  cs := cs.push (← `(command| def $(mkIdent `T) : SolidCore.Refinement.Generic.Tree := $(← valTerm p.T)))
  cs := cs.push (← `(command| def $(mkIdent `I) : List Verify.LoopSource.Equiv.Inv.F := $(← valTerm p.I)))
  cs := cs.push (← `(command| def $(mkIdent `μ) : SolidCore.Refinement.Generic.WExpr := $(← valTerm p.μ)))
  return cs ++ (← seqTerms p.uniq p.idx)

/-- The proof of a unique sequent: `certify_vc`, whose sequent generator (`Certify/Rules/Seq.lean`)
unfolds the sequent and runs the word normalizer (the cascade `first | wordnormW | wordnorm | simp
[F.Holds]` the generators printed). `wide` (the while route) is kept for the callers; the generator
is the same on both routes. -/
def validCmd (i : Nat) (_wide : Bool) : CommandElabM (TSyntax `command) := do
  let q := qName i
  `(command| theorem $(vName i) : Verify.LoopSource.Equiv.Inv.Seq.Valid $q := by
      certify_vc)

/-- The `J`-th of `K` chunks of the unique sequents `ns.q_i` (`Inv.chunks`, as the data's split). -/
def validCmds (ns : Name) (j k : Nat) (wide : Bool) : CommandElabM (Array (TSyntax `command)) := do
  let n ← liftCoreM <| countDecls ns "q"
  if n == 0 then throwError "certify_loop_obligations: {ns} declares no sequents q0, q1, …"
  let groups := chunks k (List.range n)
  let some g := groups[j]? | throwError "certify_loop_obligations: there are {groups.length} chunks of the {n} sequents, not {j + 1}"
  g.toArray.mapM (validCmd · wide)

/-- The `ss` of the data module, as indices, and the proof `valid` from the `v_i`. -/
def validOf (ns : Name) (vstem : String) : CommandElabM (TSyntax `command) := do
  let idx ← liftCoreM <| listedIndices ns "q" (ns ++ `ss)
  let lit : Array Term := (idx.map fun i => (qName i : Term)).toArray
  let pf ← liftTermElabM <| conjTerm (idx.map fun i => mkIdent (Name.mkSimple s!"{vstem}{i}"))
  let s := mkIdent `s
  `(command| theorem $(mkIdent `valid) : ∀ $s:ident ∈ $(mkIdent `ss), $(mkIdent `s.Valid) :=
      show ∀ $s:ident ∈ [$lit,*], Verify.LoopSource.Equiv.Inv.Seq.Valid $s from
      $pf)

/-- `leaves`: the cut check's result is the data's leaves. -/
def leavesCmd (inp : Inputs) : CommandElabM (TSyntax `command) := do
  let chk := mkIdent (inp.cut.getId ++ `check)
  `(command| theorem $(mkIdent `leaves) : $chk .off $(inp.stage0) $(numTerm inp.sel) $(numTerm inp.nargs) = some ($(mkIdent `le), $(mkIdent `li)) :=
      Verify.LoopSource.Equiv.Inv.resBeq_eq (by decide +kernel))

/-- Close the loop invariant from the checked sequents. The translation
checker shares this step, but connects the tree to its own all-caller erasure. -/
def invariantCmds (ns cut : Name) (arity : Nat) : CommandElabM (Array (TSyntax `command)) := do
  let n := numTerm arity
  let cases := mkIdent (cut ++ `cases)
  let (T, le, li, I, μ, ss) := (mkIdent `T, mkIdent `le, mkIdent `li, mkIdent `I, mkIdent `μ, mkIdent `ss)
  let mut cs : Array (TSyntax `command) := #[]
  cs := cs.push (← `(command| theorem $(mkIdent `seqs) : Verify.LoopSource.Equiv.Inv.allSeqs $n $cases $T $le $li $I $μ = some $ss := by decide +kernel))
  cs := cs.push (← validOf ns "v")
  cs := cs.push (← `(command|
    /-- **The loop's obligations hold.** -/
    theorem $(mkIdent `obl) : Verify.LoopSource.Equiv.Obl (fun _ => Verify.LoopSource.Equiv.Inv.recOf $I $μ) id (fun _ => True) (fun _ => True) $n $cases $T $le $li :=
      Verify.LoopSource.Equiv.Inv.obl_of_seqs $(mkIdent `seqs) $(mkIdent `valid)))
  return cs

/-- The obligation module's declarations. -/
def oblCmds (inp : Inputs) (p : Plan) (ns : Name) : CommandElabM (Array (TSyntax `command)) := do
  let c := inp.contract
  let sel := numTerm inp.sel
  let fuel := numTerm inp.fuel
  let n := numTerm p.nargs
  let (br, Te, T) := (mkIdent `br, mkIdent `Te, mkIdent `T)
  let ρ := mkIdent `ρ
  let brT ← liftTermElabM <| valTerm p.b
  let TeT ← liftTermElabM <| valTerm p.Te
  let mut cs : Array (TSyntax `command) := #[← leavesCmd inp]
  cs := cs.push (← `(command|
    /-- The function's body, erased by `eraseLoopStmt` at the statement fuel: the loop's closed form. -/
    def $br : SolidCore.Refinement.Generic.Br := $brT))
  cs := cs.push (← `(command|
    /-- The arity, erasure and source tree of the function at the selector, as the kernel computes them by conversion. -/
    def $(mkIdent `erasedV) : Option (Nat × SolidCore.Refinement.Generic.Br × SolidCore.Refinement.Generic.Tree) :=
      Verify.LoopSource.Equiv.GenObl.erasedOf ($c) $sel $fuel))
  cs := cs.push (← `(command|
    /-- The erased body's tree. -/
    def $Te : SolidCore.Refinement.Generic.Tree := $TeT))
  cs := cs.push (← `(command| kernel_rfl $(mkIdent `erased_eq) $(mkIdent `erasedV) (some ($n, $br, $Te))))
  cs := cs.push (← `(command| theorem $(mkIdent `erasedOf_eq) : Verify.LoopSource.Equiv.GenObl.erasedOf ($c) $sel $fuel = some ($n, $br, $Te) := $(mkIdent `erased_eq)))
  cs := cs.push (← `(command|
    /-- **The source premises of the join**: the imported function's arity, its body's erasure `br` and
    its tree `Te` (`Erased.runs` gives `BodyRuns` of it, by `bodyRuns_of_eraseLoop`). -/
    theorem $(mkIdent `erased) : Verify.LoopSource.Equiv.GenObl.Erased ($c) $sel $fuel $n $br $Te :=
      Verify.LoopSource.Equiv.GenObl.erased_of $(mkIdent `erasedOf_eq)))
  cs := cs.push (← `(command|
    /-- The sequents' tree `T` is the erased tree simplified. -/
    theorem $(mkIdent `loop_tree) : Verify.LoopSource.Equiv.GenObl.loopTree $Te = $T :=
      Option.some.inj (Verify.LoopSource.Equiv.Inv.treeBeq_eq (by decide +kernel))))
  cs := cs.push (← `(command|
    /-- **The erased tree and the sequents' tree observe alike on every call.** -/
    theorem $(mkIdent `same) : ∀ $ρ:ident : SolidCore.Refinement.Generic.Val, $(mkIdent `ρ.Ok) → ($(mkIdent `Te.eval) $ρ).obs = ($(mkIdent `T.eval) $ρ).obs :=
      fun $ρ:ident _ => $(mkIdent `loop_tree) ▸ Verify.LoopSource.Equiv.GenObl.obs_loopTree $Te $ρ))
  cs := cs.push (← `(command|
    theorem $(mkIdent `tree) : (Verify.LoopSource.Equiv.GenObl.treeOf ($c) $sel $br).map Verify.LoopSource.Equiv.GenObl.loopTree = some $T := by
      rw [Verify.LoopSource.Equiv.GenObl.treeOf_of_erasedOf $(mkIdent `erasedOf_eq)]
      exact congrArg some $(mkIdent `loop_tree)))
  return cs ++ (← invariantCmds ns inp.cut.getId p.nargs)

@[command_elab loopObl]
def elabLoopObl : CommandElab := fun stx => do
  let ns : Ident := ⟨stx[1]⟩
  let part := stx[2]
  let m ← argsOf stx[3].getArgs
  if part.isOfKind ``partData then
    let inp ← inputsOf m
    let p ← runPlan inp "obligations"
    inNamespace ns (← dataCmds p)
  else if part.isOfKind ``partValid then
    inNamespace ns (← validCmds ns.getId part[1].isNatLit?.get! part[3].isNatLit?.get! false)
  else if part.isOfKind ``partObl then
    let inp ← inputsOf m
    let p ← runPlan inp "obligations"
    inNamespace ns (← oblCmds inp p ns.getId)
  else throwUnsupportedSyntax

end Certify.Loop.Obl
