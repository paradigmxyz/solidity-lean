import Certify.Translation.WhileProof
import Certify.Stages.Cut.Emit
import Certify.Loop.Cut
import Certify.Loop.Obl

/-!
# Data-dependent loops on the translation path

Reuse the existing verified source erasure, loop-cut solver, sequent tactic and
bidirectional stage simulations. They receive data from the checked request,
not generated Lean text. The stage definitions are literal copies of the
programs in the final statement. Every proposal is untrusted. An unprovable
invariant, missing edge, failed tactic or out-of-scope selector is a refusal.

A translation proved this way is not advertised as having a uniform block
or gas bound. In particular, the gas guarantee of a bounded program is not
obtained by truncating a loop at the largest representable gas value.
-/

namespace Certify.Translation.Cyclic
open Lean Elab Command Meta
open SolidCore.Refinement.Universal
open Certify.Stages.Cut

set_option hygiene false

/-- Source inference is called only for non-recursive code. This is a witness
for the source interpreter (the loop erasure counts over a word), never a block
limit or a precondition on the value of an argument. -/
def sourceBudget : Nat := 2 ^ 256 + 512

/-- A summary compares both computations to an exit tree. A coupling
checks the two computations against each other at every iteration. -/
inductive Recipe where
  | summary (obligations : Certify.Loop.Obl.Plan) (source : Option Induction)
  | paired (plan : Paired.Plan)

structure Pending where
  key : Subject.Key
  cut : Verify.LoopSource.Equiv.Cut
  recipe : Recipe

structure Work where
  subject : Subject
  pending : List Pending

def loweredCut (i : Input) (c : SolidCore.Solidity.TypeCheck.CheckedContract) (k : Subject.Key) :
    Except String (String × Verify.LoopSource.Equiv.Cut) := do
  let some f := c.core.findFunctionBySelector? k.1 | throw s!"missing selector {k.1}"
  let m := i.path.first
  let names := i.marks.head?.map (·.names.toList) |>.getD []
  let fn ← match Certify.Loop.fnOfSelector? m k.1 with
    | some idx => pure idx
    | none =>
      match names.zipIdx.filter (·.1 == f.name) with
      | [(_, idx)] => pure idx
      | _ => throw s!"no unique lowered function for {f.name}"
  let cut ← (Certify.Loop.cutOfFn m fn f.name k.2).mapError (·.reason)
  return (f.name, cut)

def findCut (i : Input) (s : Subject) (c : SolidCore.Solidity.TypeCheck.CheckedContract)
    (k : Subject.Key) : Except String Pending := do
  let (name, cut) ← loweredCut i c k
  let m := i.path.first
  match Certify.Loop.Obl.plan m cut (.ok c) k.1 k.2 sourceBudget with
  | .ok p => return ⟨k, cut, .summary p none⟩
  | .error why =>
    match planWhile m cut c k sourceBudget with
    | .ok (p, induction) => return ⟨k, cut, .summary p (some induction)⟩
    | .error reason =>
      let pair ← (Paired.plan s c k cut).mapError
        fun e => s!"{name}: {why}; while: {reason}; paired: {e}"
      return ⟨k, cut, .paired pair⟩

def start (i : Input) : Except String (Subject × SolidCore.Solidity.TypeCheck.CheckedContract) := do
  let .ok c := SolidCore.Solidity.TypeCheck.CheckedInput.contract i.unit i.contract | throw "source type check"
  unless mirLoops i.path.first && !recursive i.path.first do throw "no nonrecursive loop"
  unless i.schedule.isSome do throw "missing sealed schedule map"
  let s : Subject := ⟨i.unit, i.contract, i.interface, ⟨sourceBudget, 64, none, i.path, i.assembly⟩,
    i.bytes, none⟩
  unless s.ready do throw "interface, transaction environment or assembly"
  return (s, c)

/-- No selector may be dropped. Prove a direct match where possible, otherwise
infer one cut and a complete set of obligations for the selector. -/
def prepareWith (s : Subject) (choose : Subject.Key → Except String Pending) :
    Except String Work := do
  let mut loops := #[]
  for k in s.abi do
    unless s.lowering k do
      let job ← choose k
      unless job.key == k do throw s!"wrong cut selector: {k.1}"
      let same := match job.recipe with
        | .summary q none => s.describes k q.T
        | .summary q (some p) => s.describeWhile k p.wd p.I p.μ q.T == some p.ss
        | .paired p => s.describePair k job.cut p.path p.loop p.hint == some p.ss
      unless same do throw s!"loop erasure mismatch: {k.1}"
      loops := loops.push job
  return ⟨s, loops.toList⟩

def prepare (i : Input) : Except String Work := do
  let (s, c) ← start i
  prepareWith s (findCut i s c)

private def rowSide (name : Name) (prog : Prog) : CommandElabM Side := do
  let (type, value) := match prog with
    | .mir m _ => (mkConst ``SolarTV.MIR.Lowered.Module, toExpr m)
    | .evm p => (mkConst ``SolarTV.EVM.Program.Program, toExpr (SolarTV.EVM.Program.Program.mk p.blocks.toList))
  liftTermElabM <| Data.addDataDef name type value
  match prog with
  | .mir m _ => return {
      mir := true, defn := mkIdent name, value,
      fn := fun i => m.functions[i]?.getD default }
  | .evm _ => return { mir := false, defn := mkIdent name }

private def rowName (root : Name) (i : Nat) : Name := root ++ Name.mkSimple s!"row{i}"
private def stageName (root : Name) (i : Nat) (suffix : String) : Name :=
  root ++ `Passes ++ Name.mkSimple s!"p{i}_{suffix}"

private def generate (root : Name) (i : Input) (first : Side) : CommandElabM Unit := do
  let mut prev : Option (Prog × Side) := none
  let rs := Row.mir i.path.first :: i.path.tail
  unless rs.length == i.marks.length && rs.length == i.manifest.stages.length do
    throwError "stage count mismatch"
  elabCommand (← `(command| section))
  elabCommand (← `(command| open SolarTV))
  let ns := root ++ `Passes
  elabCommand (← `(command| namespace $(mkIdent ns)))
  elabCommand (← `(command| open SolarTV.Machine SolarTV.Milestone.W1))
  elabCommand (← `(command| open SolarTV.CutPoint (seg SegRel)))
  try
    for row in rs, e in i.manifest.stages, info in i.marks, j in [0:rs.length] do
      let prog : Prog := match row with
      | .mir x => .mir x info.names.toList
      | .evm x => .evm ⟨x.blocks.toArray, info.labels⟩
      let side ← if j == 0 then pure first else rowSide (rowName root j) prog
      if let some (prior, before) := prev then
        let p ← IO.ofExcept (plan e.pass prior prog i.schedule)
        let some _ ← Certify.Stages.Cut.emit s!"p{j}" before side p 2500000
          | throwError "failed stage {e.file} ({e.pass})"
      prev := some (prog, side)
  finally
    elabCommand (← `(command| end $(mkIdent ns)))
    elabCommand (← `(command| end))

/-- Reuse the loop solver's proof commands, but connect the cut directly to
the independent all-caller tree. Proof generation does not consult a user spec. -/
private def obligations (root ns : Name) (job : Pending) (p : Certify.Loop.Obl.Plan) :
    CommandElabM Unit := do
  let cut := ns ++ `cut
  Certify.Loop.addDef cut (mkConst ``Verify.LoopSource.Equiv.Cut) (Certify.Loop.cutExpr job.cut)
  let id := mkIdent ns
  let subject := mkIdent (root ++ `input)
  let inp : Certify.Loop.Obl.Inputs := {
    cut := mkIdent cut, stage0 := mkIdent (rowName root 0), sel := job.key.1, nargs := job.key.2,
    contract := ← `(SolidCore.Solidity.TypeCheck.CheckedInput.contract
      (Certify.Translation.Subject.unit $subject) (Certify.Translation.Subject.contract $subject))
    fuel := sourceBudget }
  Certify.Loop.inNamespace id (← Certify.Loop.Obl.dataCmds p)
  Certify.Loop.inNamespace id (← Certify.Loop.Obl.validCmds ns 0 1 false)
  let cmds ← Certify.Loop.Obl.invariantCmds ns cut p.nargs
  Certify.Loop.inNamespace id (#[← Certify.Loop.Obl.leavesCmd inp] ++ cmds)

/-- Proof over *this* list of program literals. Leaving out an intervening proof
cannot establish the list that occurs in the subject. -/
private def linkRows (root : Name) (path : SolidCore.Refinement.Universal.Path) : Expr := Id.run do
  let typ := mkConst ``Row
  let mut rest := mkApp (mkConst ``List.nil [0]) typ
  let mut next := toExpr (Row.evm path.last)
  let mut link := mkApp (mkConst ``lastRow) next
  let prior := Row.mir path.first :: path.middle
  for row in prior.reverse, j in [0:prior.length] do
    let k := prior.length - j
    let prev := toExpr row
    link := mkApp6 (mkConst ``consEdge) prev next rest
      (mkConst (stageName root k "certified")) (mkConst (stageName root k "certified_back")) link
    rest := mkApp3 (mkConst ``List.cons [0]) typ next rest
    next := prev
  return link

private def proveEntry (root ns : Name) (hashes subject : Expr) (k : Subject.Key)
    (job : Option Pending) : MetaM Expr := do
  let key := toExpr k
  match job with
  | none =>
    let ok ← viaChecks ns hashes (mkApp2 (mkConst ``Subject.lowering) subject key)
    return mkApp3 (mkConst ``Subject.directEntry) subject key ok
  | some ⟨_, cut, .paired p⟩ => provePair hashes ns subject key cut p
  | some (pending@⟨_, _, .summary q source⟩) =>
    liftM <| liftCommandElabM (obligations root ns pending q)
    let t := mkConst (ns ++ `T)
    let (thm, ok) ← match source with
      | none => do
        let ok ← viaChecks (ns ++ `source) hashes (mkApp3 (mkConst ``Subject.describes) subject key t)
        pure (``Subject.cutEntry, ok)
      | some p => do
        let proof ← proveWhile hashes ns subject key t p
        pure (``Subject.cutEntryOf, proof)
    let atName (n : Name) := mkConst (ns ++ n)
    return mkAppN (mkConst thm)
      #[subject, key, atName `cut, t, atName `le, atName `li, atName `I, atName `μ, ok,
        atName `leaves, atName `obl]

/-- The corresponding policy can reuse the exact same cut proof. -/
def entryName (root : Name) (j : Nat) := (root ++ `entry).appendIndexAfter (j + 1)

/-- Synthesize a proof of the fixed statement. Declarations derived from the
untrusted plan are in the replay closure just like direct conversions. -/
def emit (root : Name) (i : Input) (work : Work) (hashes : Expr) : MetaM Unit := withOptions
    (fun opts => (Elab.async.set opts false).set `maxHeartbeats (2500000 : Nat)) do
  let s := work.subject
  let literal := subjectExpr s
  let input := root ++ `input
  addDecl (.defnDecl {
    name := input, levelParams := [], type := mkConst ``Subject, value := literal,
    hints := .regular (getMaxHeight (← getEnv) literal + 1), safety := .safe })
  let v := mkConst input
  let ready ← viaChecks (root ++ `ready) hashes (mkApp (mkConst ``Subject.ready) v)
  let first ← liftM <| liftCommandElabM (rowSide (rowName root 0) (.mir i.path.first []))
  let mut entries := mkApp (mkConst ``Subject.nilEntries) v
  let mut tail := toExpr ([] : List (Nat × Nat))
  for k in s.abi.reverse, j in [0:s.abi.length] do
    let ns := entryName root j
    let h ← proveEntry root ns hashes v k (work.pending.find? (·.key == k))
    entries := mkApp5 (mkConst ``Subject.consEntry) v (toExpr k) tail h entries
    tail := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Subject.Key) (toExpr k) tail
  liftM <| liftCommandElabM (generate root i first)
  emitProof root literal (mkApp4 (mkConst ``Subject.finish) v ready entries (linkRows root s.w.path))
    i.creation hashes

end Certify.Translation.Cyclic
