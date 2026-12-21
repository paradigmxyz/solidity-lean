import Certify.Loop.Obl
import Certify.Loop.InferJson
import Verify.LoopSource.Invariant.GenWhile

/-!
# `certify_loop_while`: a `while` loop's obligation modules, as a command (while-inferred route)

For a function whose loop is a `while` loop, `Verify.LoopSource.Invariant.GenWhile.emit` states the
loop's data (`wd`), its erasure (`whileOf_eq`), the source loop's invariant `Is`, measure `μs`,
sequents and proofs (`src_seqs`, `src_valid`), and the MIR side's sequents over `allSeqsW`. This is
that step as a command, split like the erasure route's (`Certify/Loop/Obl.lean`):

* `certify_loop_while NS data (stage0 := …) (cut := …) (contract := …) (sel := …) (nargs := …)
  (candidate := "…")`: `le`, `li`, `T`, `I`, `μ`, `q_i`, `ss`;
* `certify_loop_while NS valid J of K`: `v_i` by `certify_vc` (its sequent generator);
* `certify_loop_while NS obl (…the data module's arguments…)`: `leaves`, `wd`, `br`, `Te`,
  `whileV`, `while_eq`, `whileOf_eq`, `Is`, `μs`, `sq_i`, `srcSeqs`, `srcV`, `src_eq`,
  `src_seqs`, `sv_i`, `src_valid`, `loop_tree`, `same`, `tree`, `seqs`, `valid`, `obl`.

The invariants are a `loop_candidate` document's (`candidate`: the document's path, or its text,
as a string literal): its `source_invariant` for the source loop and its `invariant` for the MIR
loop, untrusted: every fact the declarations state is checked by the kernel. A refusal is the error
`{"ok":false,"step":"while","reason":…}` with `GenWhile`'s reason.
-/

namespace Certify.Loop.While

open Lean Meta Elab Term Command
open SolidCore.Refinement.Generic Verify.LoopSource.Equiv Verify.LoopSource.Equiv.Inv SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant (WhileData whileSeqs)
open Verify.LoopSource.Invariant.GenWhile (whileData smallCalls stepN initsOf refutedAt)
open Certify.Loop.Obl (Inputs inputsOf argsOf arg qName vName dataCmds validCmds validOf leavesCmd evalPlan')

/-- What the while route's modules state, as values. -/
structure Plan where
  data : Certify.Loop.Obl.Plan
  wd : WhileData
  Is : List F
  μs : WExpr
  ss0 : List Seq

/-- **The plan**: `GenWhile.emit`'s checks, in its order, with its reasons. -/
def plan (stage0 : SolarTV.MIR.Lowered.Module) (cut : Cut) (c? : GenObl.Checked) (sel nargs fuel : Nat)
    (Is : List F) (μs : WExpr) (I : List F) (μ : WExpr) : Except String Plan := do
  let cfg := Certify.Loop.Obl.cfgOf stage0 cut c? sel nargs fuel
  let (E, _, wd, b, Te) ← whileData cfg
  let some ss0 := whileSeqs E wd Is μs
    | throw "whileSeqs is none: a fact or an exit word mentions a header word"
  if (Verify.LoopSource.Invariant.Final.srcSeqsOf c? sel wd Is μs) != some ss0 then
    throw "srcSeqsOf disagrees with the sequents computed here"
  let srcProbe := (smallCalls (wd.base E)).flatMap fun ρ =>
    (List.range 8).map fun m =>
      let v := stepN E wd ρ m (initsOf wd |>.map (·.eval ρ))
      extV ρ (wd.base E) wd.len (fun j => v.getD j 0)
  if let some i := refutedAt ss0 srcProbe then
    throw s!"source sequent {i} of the proposed source invariant has a concrete counterexample"
  let some (le, li) := cut.check .off stage0 sel nargs
    | throw "cut.check is none: the certificate does not match the MIR"
  let T := GenObl.loopTree Te
  let some ss := Verify.Phase3.Infer.allSeqsW nargs cut.cases T le li I μ
    | throw "allSeqsW is none for the proposed MIR invariant and measure"
  let calls := callsOf nargs GenObl.slots
  let vals := traceVals nargs le li calls 20
  if let some i := refutedAt ss (calls ++ vals) then
    throw s!"sequent {i} of the proposed MIR invariant has a traced counterexample"
  let uniq := ss.eraseDups
  return { data := { le, li, T, I, μ, uniq, idx := ss.map uniq.idxOf, nargs, b, Te }, wd, Is, μs, ss0 }

def planTy : Expr := mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) (mkConst ``Plan)

/-- **A `while` loop's obligation modules**; see the module documentation. -/
syntax (name := loopWhile) "certify_loop_while " ident ppSpace oblPart (ppSpace Certify.Loop.Obl.oblArg)* : command

/-- The `loop_candidate` document argument (its path, or its text): the source loop's invariant
and measure, and the MIR loop's. -/
def candArg (m : Std.HashMap Name Term) (n : Name) : CommandElabM ((List F × WExpr) × (List F × WExpr)) := do
  let t ← arg m n
  let some s := t.raw.isStrLit? | throwErrorAt t "({n} := …) takes a loop_candidate document as a string literal"
  let text ← if (s.toList.dropWhile Char.isWhitespace).head? == some '{' then pure s
    else (IO.FS.readFile s : IO String)
  match Certify.Loop.InferJson.candidateOfText text with
  | .ok (some src, mir) => return (src, mir)
  | .ok (none, _) => throwErrorAt t "({n} := …): the while route needs the source loop's invariant"
  | .error e => throwErrorAt t "({n} := …): {e}"

def runPlan (inp : Inputs) (Is : List F) (μs : WExpr) (I : List F) (μ : WExpr) : CommandElabM Plan := do
  let r ← liftTermElabM do
    let t ← `(Certify.Loop.While.plan $(inp.stage0) $(inp.cut) ($(inp.contract)) $(numTerm inp.sel)
      $(numTerm inp.nargs) $(numTerm inp.fuel) $(← valTerm Is) $(← valTerm μs) $(← valTerm I) $(← valTerm μ))
    let e ← elabTermEnsuringType t planTy
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    evalPlan' (Except String Plan) planTy e
  match r with
  | .ok p => return p
  | .error why => Certify.Loop.refuse "while" why

def sqName (i : Nat) : Ident := mkIdent (Name.mkSimple s!"sq{i}")
def svName (i : Nat) : Ident := mkIdent (Name.mkSimple s!"sv{i}")

/-- The obligation module's declarations. -/
def oblCmds (inp : Inputs) (p : Plan) (ns : Name) : CommandElabM (Array (TSyntax `command)) := do
  let c := inp.contract
  let sel := numTerm inp.sel
  let fuel := numTerm inp.fuel
  let n := numTerm p.data.nargs
  let cases := mkIdent (inp.cut.getId ++ `cases)
  let (wd, br, Te, T, le, li, I, μ, ss) := (mkIdent `wd, mkIdent `br, mkIdent `Te, mkIdent `T, mkIdent `le,
    mkIdent `li, mkIdent `I, mkIdent `μ, mkIdent `ss)
  let (Is, μs, srcSeqs) := (mkIdent `Is, mkIdent `μs, mkIdent `srcSeqs)
  let ρ := mkIdent `ρ
  let s := mkIdent `s
  let (wdT, brT, TeT, IsT, μsT) ← liftTermElabM do
    return (← valTerm p.wd, ← valTerm p.data.b, ← valTerm p.data.Te, ← valTerm p.Is, ← valTerm p.μs)
  let mut cs : Array (TSyntax `command) := #[← leavesCmd inp]
  cs := cs.push (← `(command|
    /-- The loop's data (proposed: `S1`, `slots`, `k`, `exit`; recomputed by `check` inside `eraseWhile`: `c`, `gs`, `S2`). -/
    def $wd : Verify.LoopSource.Invariant.WhileData := $wdT))
  cs := cs.push (← `(command|
    /-- The function's body, erased by `eraseWhile` with the loop's data at the statement fuel. -/
    def $br : SolidCore.Refinement.Generic.Br := $brT))
  cs := cs.push (← `(command|
    /-- The erased body's tree. -/
    def $Te : SolidCore.Refinement.Generic.Tree := $TeT))
  cs := cs.push (← `(command|
    def $(mkIdent `whileV) : Option (Nat × SolidCore.Refinement.Generic.Br × SolidCore.Refinement.Generic.Tree) :=
      Verify.LoopSource.Invariant.Final.whileOf ($c) $sel $fuel $wd))
  cs := cs.push (← `(command| kernel_rfl $(mkIdent `while_eq) $(mkIdent `whileV) (some ($n, $br, $Te))))
  cs := cs.push (← `(command|
    /-- **The source premise of the join**: the imported function's arity, its body's `eraseWhile` erasure and its tree. -/
    theorem $(mkIdent `whileOf_eq) : Verify.LoopSource.Invariant.Final.whileOf ($c) $sel $fuel $wd = some ($n, $br, $Te) := $(mkIdent `while_eq)))
  cs := cs.push (← `(command|
    /-- The source loop's invariant and measure over the source header's words (untrusted until `src_valid`). -/
    def $Is : List Verify.LoopSource.Equiv.Inv.F := $IsT))
  cs := cs.push (← `(command| def $μs : SolidCore.Refinement.Generic.WExpr := $μsT))
  for (q, i) in p.ss0.zipIdx do
    let qt ← liftTermElabM <| valTerm q
    cs := cs.push (← `(command| def $(sqName i) : Verify.LoopSource.Equiv.Inv.Seq := $qt))
  let lit : Array Term := ((List.range p.ss0.length).map fun i => (sqName i : Term)).toArray
  cs := cs.push (← `(command| def $srcSeqs : List Verify.LoopSource.Equiv.Inv.Seq := [$lit,*]))
  cs := cs.push (← `(command|
    def $(mkIdent `srcV) : Option (List Verify.LoopSource.Equiv.Inv.Seq) :=
      Verify.LoopSource.Invariant.Final.srcSeqsOf ($c) $sel $wd $Is $μs))
  cs := cs.push (← `(command| kernel_rfl $(mkIdent `src_eq) $(mkIdent `srcV) (some $srcSeqs)))
  cs := cs.push (← `(command|
    /-- **The source loop's sequents** (`whileSeqs`: initiation, exit, guards, preservation, descent). -/
    theorem $(mkIdent `src_seqs) : Verify.LoopSource.Invariant.Final.srcSeqsOf ($c) $sel $wd $Is $μs = some $srcSeqs := $(mkIdent `src_eq)))
  for i in List.range p.ss0.length do
    let q := sqName i
    cs := cs.push (← `(command|
      theorem $(svName i) : Verify.LoopSource.Equiv.Inv.Seq.Valid $q := by
        certify_vc))
  let pf ← liftTermElabM <| Certify.Loop.conjTerm ((List.range p.ss0.length).map svName)
  cs := cs.push (← `(command|
    theorem $(mkIdent `src_valid) : ∀ $s:ident ∈ $srcSeqs, Verify.LoopSource.Equiv.Inv.Seq.Valid $s :=
      show ∀ $s:ident ∈ [$lit,*], Verify.LoopSource.Equiv.Inv.Seq.Valid $s from
      $pf))
  cs := cs.push (← `(command|
    /-- The sequents' tree `T` is the erased tree simplified. -/
    theorem $(mkIdent `loop_tree) : Verify.LoopSource.Equiv.GenObl.loopTree $Te = $T :=
      Option.some.inj (Verify.LoopSource.Equiv.Inv.treeBeq_eq (by decide +kernel))))
  cs := cs.push (← `(command|
    /-- **The erased tree and the sequents' tree observe alike on every call.** -/
    theorem $(mkIdent `same) : ∀ $ρ:ident : SolidCore.Refinement.Generic.Val, $(mkIdent `ρ.Ok) → ($(mkIdent `Te.eval) $ρ).obs = ($(mkIdent `T.eval) $ρ).obs :=
      fun $ρ:ident _ => $(mkIdent `loop_tree) ▸ Verify.LoopSource.Equiv.GenObl.obs_loopTree $Te $ρ))
  cs := cs.push (← `(command|
    theorem $(mkIdent `tree) : some (Verify.LoopSource.Equiv.GenObl.loopTree $Te) = some $T :=
      congrArg some $(mkIdent `loop_tree)))
  cs := cs.push (← `(command| theorem $(mkIdent `seqs) : Verify.Phase3.Infer.allSeqsW $n $cases $T $le $li $I $μ = some $ss := by decide +kernel))
  cs := cs.push (← validOf ns "v")
  cs := cs.push (← `(command|
    /-- **The loop's obligations hold.** -/
    theorem $(mkIdent `obl) : Verify.LoopSource.Equiv.Obl (fun _ => Verify.LoopSource.Equiv.Inv.recOf $I $μ) id (fun _ => True) (fun _ => True) $n $cases $T $le $li :=
      Verify.Phase3.Infer.obl_of_seqsW $(mkIdent `seqs) $(mkIdent `valid)))
  return cs

@[command_elab loopWhile]
def elabLoopWhile : CommandElab := fun stx => do
  let ns : Ident := ⟨stx[1]⟩
  let part := stx[2]
  let m ← argsOf stx[3].getArgs
  if part.isOfKind ``Certify.Loop.Obl.partValid then
    inNamespace ns (← validCmds ns.getId part[1].isNatLit?.get! part[3].isNatLit?.get! true)
  else
    let inp ← inputsOf m
    let ((Is, μs), (I, μ)) ← candArg m `candidate
    let p ← runPlan inp Is μs I μ
    if part.isOfKind ``Certify.Loop.Obl.partData then inNamespace ns (← dataCmds p.data)
    else if part.isOfKind ``Certify.Loop.Obl.partObl then inNamespace ns (← oblCmds inp p ns.getId)
    else throwUnsupportedSyntax

end Certify.Loop.While
