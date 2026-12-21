import Certify.Translation.PairSpecProof
import Certify.Translation.SpecLoop
import Certify.Translation.SpecInput
import Certify.Translation.SpecSearch
import Certify.Translation.InitializeProof
import Certify.SpecConnect.Command

/-!
# Discharge runtime policies

Prove the independent translation first. The proof of a policy exploits
the simulation of the first exported row, not any trust in its origin.
A fixed set of proof commands handles the tree obligations. No identifiers,
commands, premises or proof terms are taken from a policy document.
-/

namespace Certify.Translation.Policy
open Lean Meta Elab Command
open SolidCore.Spec SolidCore.Refinement.Generic

/-- `ofProp` in spec evaluation uses classical decidability. Apply its
proved truth rules before closing the remaining concrete arithmetic. -/
macro "certify_policy_witness" w:ident f:ident b:ident : tactic =>
  `(tactic| set_option linter.unusedSimpArgs false in
      simp [Witness.check, allTrue, $w:ident, $b:ident, $f:ident,
        decodeWords, Ty.ofWord, Ty.ofBits, SolidCore.Spec.slotOf, ctxAt, mkEnv, Env.cur,
        SolidCore.Spec.eval, SolidCore.Spec.evalList, SolidCore.Spec.Env.bind,
        List.lookup, List.zip,
        SolidCore.Spec.BinOp.apply, ofProp_ne_zero, ofProp_eq_zero, wordMod, SolarTV.slotValue,
        SolidCore.Refinement.callerAddress, toWord] <;> decide +kernel)

private def define (name : Name) (type value : Expr) : MetaM Unit := do
  addDecl (.defnDecl
    { name, levelParams := [], type, value, safety := .safe,
      hints := .regular (getMaxHeight (← getEnv) value + 1) })
  enableRealizationsForConst name

private def closeBool (root ns : Name) (value : Expr) : MetaM Expr :=
  byConversion root ns (mkConst ``Bool) value (mkConst ``Bool.true)

/-- Ordinals refer to the translation entry proof in reverse ABI order. -/
inductive Method where
  | direct
  | summary (ordinal : Nat)
  | relational (ordinal : Nat) (data : Assertions)

/-- Discovery happens on the fixed source and bundle. The identifiers used
in the proof are local ordinals, not any of the strings in the request. -/
structure Plan where
  job : SpecConnect.Fn
  fn : FnSpec
  witness : Witness
  method : Method

set_option hygiene false in

private def obligations (ns bundle : Name) (jobs : Array Plan) : CommandElabM Unit := do
  elabCommand (← `(command| namespace $(mkIdent ns)))
  try
    elabCommand (← `(command| open SolidCore.Spec SolidCore.Refinement SolidCore.Refinement.Generic))
    for p in jobs do
      let job := p.job
      let id := fun (label : String) => mkIdent (Name.mkSimple s!"{job.fid}_{label}")
      let w := id "candidate"
      let f := id "spec"
      let b := mkIdent bundle
      let live ← `(command| theorem $(id "live") : Certify.Translation.Policy.Witness.check
          $w $b $f = true := by certify_policy_witness $w $f $b)
      let checks ← match p.method with
        | .relational .. => exitCmds ns bundle job
        | _ => SpecConnect.fromTreeCmds ns bundle job
      let steps := #[("witness", live.raw)] ++ checks
      for (label, cmd) in steps do
        elabCommand cmd
        let errs := (← get).messages.toList.filter (·.severity == .error)
        unless errs.isEmpty do
          throwError "policy {job.name} ({label}): {errs.head!.data}"
  finally
    elabCommand (← `(command| end $(mkIdent ns)))

private def treePlan (b : Bundle) (f : FnSpec) (t : SolidCore.Refinement.Generic.Tree)
    (method : Method) : Except String (SolidCore.Refinement.Generic.Tree × Witness × Method) := do
  let some w := suggest b f t | throw s!"policy {f.name}: no joint success and nontriviality witness found"
  return (t, w, method)

def plan (s : Subject) (b : Bundle) (pending : List Cyclic.Pending) :
    Except String (Array Plan) := do
  let mut jobs : Array Plan := #[]
  for f in b.spec.specs, i in [:b.spec.specs.length] do
    -- Active requires an ABI-typed result falsifying at least one
    -- postcondition. Reject an empty list explicitly; never drop a
    -- method just because it has only invariant or success obligations.
    if f.ensures.isEmpty then
      throw s!"policy {f.name}: positive certification requires a nonempty ensures clause"
    unless identifies s f do throw s!"policy {f.name}: selector or arity mismatch"
    let key := (f.selector, f.params.length)
    let (t, w, method) ← match pending.find? (·.key == key) with
      | none => do
        let some t := inspect s f
          | throw s!"policy {f.name}: no finite symbolic tree or value refusal"
        treePlan b f t .direct
      | some job => do
        unless rejectsValue s f do throw s!"policy {f.name}: missing value refusal"
        let j := s.abi.reverse.idxOf key
        match job.recipe with
        | .summary q _ => treePlan b f (SolidCore.Refinement.Universal.onCaller q.T) (.summary j)
        | .paired p =>
          let (t, w, data) ← (fit s b f job.cut p).mapError fun e => s!"policy {f.name}: {e}"
          pure (t, w, .relational j data)
    jobs := jobs.push ⟨
      { idx := i, fid := s!"fn{i}", name := f.name, arity := f.params.length,
        sel := f.selector, tree := t, nsi := f.succeedsIf.length }, f, w, method⟩
  return jobs

private def localName (root : Name) (j : SpecConnect.Fn) (tag : String) : Name :=
  root ++ Name.mkSimple s!"{j.fid}_{tag}"

private def checkEntry (root : Name) (s b : Expr) (p : Plan) : MetaM (Expr × Expr) := do
  let id := localName root p.job
  let f := mkConst (id "spec")
  let t := mkConst (id "tree_from")
  let w := mkConst (id "candidate")
  let key ← closeBool root (id "key") (mkApp2 (mkConst ``identifies) s f)
  let live := mkConst (id "live")
  let meets := mkConst (id "meets_from")
  let paid := mkConst (id "value_refuses")
  if let .relational j data := p.method then
    return (f, ← checkPaired root (id "pair") s b f t w key live meets paid p.fn j data)
  let reached ← closeBool root (id "success") (mkApp2 (mkConst ``Witness.succeeds) w t)
  if let .summary j := p.method then
    let ns := Cyclic.entryName (root ++ `runtime) j
    let get := fun (name : Name) => mkConst (ns ++ name)
    let check ← closeBool root (id "exit") (mkApp4 (mkConst ``checkExit) s f t (get `T))
    return (f, mkAppN (mkConst ``loopEntry)
      #[s, b, f, w, t, get `cut, get `T, get `le, get `li, get `I, get `μ, key, live, reached, check,
        get `leaves, get `obl, meets, paid])
  let tree := mkConst ``SolidCore.Refinement.Generic.Tree
  let read ← byConversion root (id "inspect") (mkApp (mkConst ``Option [0]) tree)
    (mkApp2 (mkConst ``inspect) s f) (mkApp2 (mkConst ``some [0]) tree t)
  return (f, mkAppN (mkConst ``entry) #[s, b, f, w, t, key, live, reached, read, meets, paid])

/-- Attach the policy to the existing translation. Both the theorem and
its companion include the exact literal bundle, not a producer alias. -/
def emit (root : Name) (hashes : Expr) (s : Subject) (creation : Option CreationInput)
    (b : Bundle) (jobs : Array Plan) : MetaM Unit := withOptions
    (fun opts =>
      let opts := (Elab.async.set opts false).set `maxHeartbeats (2500000 : Nat)
      maxRecDepth.set opts (max (maxRecDepth.get opts) 16000)) do
  let literal := subjectExpr s
  let input := creationOptionExpr creation
  let bundle := root ++ `bundle
  let data := toExpr b
  let spec := mkConst bundle
  define bundle (mkConst ``Bundle) data
  -- The elaborator's ordinary abbrev command would try to compile this
  -- alias even though its underlying literal is intentionally data only.
  define (root ++ `spec) (mkConst ``Bundle) spec
  for p in jobs do
    let id := localName root p.job
    define (id "spec") (mkConst ``FnSpec) (toExpr p.fn)
    define (id "candidate") (mkConst ``Witness) (toExpr p.witness)
    define (id "tree_from") (mkConst ``SolidCore.Refinement.Generic.Tree) (toExpr p.job.tree)
    if let .relational _ data := p.method then
      let facts := Paired.stopped data.pair.loop :: data.facts
      define (id "exit_facts") (toTypeExpr (List Verify.LoopSource.Equiv.Inv.F)) (toExpr facts)
  liftM <| liftCommandElabM (obligations root bundle jobs)
  let ok ← closeBool root (root ++ `supported) (mkApp (mkConst ``supported) spec)
  let init ← proveInitial root hashes literal input spec s creation b
  let mut proof := mkApp2 (mkConst ``nil) literal spec
  let mut tail := toExpr ([] : List FnSpec)
  let mut nonempty := none
  for p in jobs.reverse do
    let (f, h) ← checkEntry root literal spec p
    proof := mkApp6 (mkConst ``cons) literal spec f tail h proof
    nonempty := some (mkApp3 (mkConst ``List.cons_ne_nil [0]) (mkConst ``FnSpec) f tail)
    tail := mkApp3 (mkConst ``List.cons [0]) (mkConst ``FnSpec) f tail
  let some live := nonempty | throwError "empty policy"
  define (root ++ `Statement) (mkSort .zero) (mkApp3 (mkConst ``Statement) literal input data)
  define (root ++ `Satisfiable) (mkSort .zero) (mkApp3 (mkConst ``Scope) literal input data)
  addDecl (.thmDecl
    { name := root ++ `final, levelParams := [], type := mkConst (root ++ `Statement),
      value := mkAppN (mkConst ``compose)
        #[literal, input, spec, mkConst (root ++ `runtime.final), ok, init, live, proof] })
  addDecl (.thmDecl
    { name := root ++ `satisfiable, levelParams := [], type := mkConst (root ++ `Satisfiable),
      value := mkApp4 (mkConst ``covered) literal spec input (mkConst (root ++ `final)) })

end Certify.Translation.Policy
