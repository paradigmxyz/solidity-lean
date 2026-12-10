import Certify.Loop.Part.Common
import Certify.Loop.While

/-!
# `#certify loop_obligations "<request>"`

A loop function's obligation modules, `<name>.Loops.<fn>.Data`, `<name>.Loops.<fn>.V<j>` and
`<name>.Loops.<fn>.Obl`, as `certify_loop_obligations` (route `loopErasure`) or
`certify_loop_while` (route `while`) states them, in namespace `<module>.Loops.<fn>`:

* the module's last name selects the part: `Data` the data, `V<j>` the `j`-th of `chunks` (8,
  the module plan's split of the unique sequents) proved by `certify_vc`, `Obl` the obligations;
* the stage is the export's `stage0`, the cut `<module>.Loops.<fn>.CutCert.cut` (the `loop_cut`
  part's), the contract `CheckedInput.contract <module>.Src.importedSourceUnit "<C>"`, the selector
  the route's, the argument count the `interface` document's words, the statement fuel
  `2 ^ 256 + 8`;
* a `while` route's invariants (source loop and MIR loop) are the function's `loop_candidate`
  document's, untrusted: the kernel checks every sequent they give.

Imports of the generated modules (the module plan's): `Data`: this module, the export's
`Stage0`, `<name>.Loops.<fn>.Cut`, `<name>.Source`; `V<j>`: this module and
`<name>.Loops.<fn>.Data`; `Obl`: this module, the export's `Stage0`, `Cut`, `Source` and every
`V<j>`.
-/

namespace Certify.Loop.Part

open Lean Elab Command Certify Schema
open Verify.LoopSource.Equiv.Inv (F)
open SolidCore.Refinement.Generic (WExpr)

/-- Evaluates a closed term of type `ty` in the interpreter. -/
def evalTerm (α : Type) [Inhabited α] (tyStx t : Term) : PartM α := liftTermElabM do
  let ty ← Term.elabType tyStx
  let e ← Term.elabTermEnsuringType t ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let e ← instantiateMVars e
  Certify.Loop.Obl.evalPlan' α ty e

/-- The number of `V<j>` modules the unique sequents are split into (`Inv.chunks`). -/
def validChunks : Nat := 8

/-- The obligation commands' inputs, from the request. -/
def oblInputs (f : LoopFn) : PartM Certify.Loop.Obl.Inputs := do
  let ns ← runNs
  let stage0 ← needConst ((← exportNs) ++ `stage0)
  let cut ← needConst (ns ++ `Loops ++ Name.mkSimple f.fn ++ `CutCert ++ `cut)
  let src ← needConst (ns ++ `Src ++ `importedSourceUnit)
  let contract ← `(SolidCore.Solidity.TypeCheck.CheckedInput.contract $(mkIdent src) $(Syntax.mkStrLit (← read).req.contract))
  return { stage0 := mkIdent stage0, cut := mkIdent cut, contract, sel := f.selector,
           nargs := ← argWords f.selector, fuel := 2 ^ 256 + 8 }

/-- The function's candidates: the source loop's invariant and the MIR loop's. -/
def candidates (f : LoopFn) : PartM ((List F × WExpr) × (List F × WExpr)) := do
  let some loop := f.route.loop? | refusePart "input" s!"{f.qualified}: not a loop route"
  let d ← candidateFor f.qualified loop
  let some src := d.source_invariant
    | refusePart "input" s!"loop_candidate: {f.qualified}'s while route needs the source loop's invariant"
  match src.toInv, d.invariant.toInv with
  | .ok s, .ok m => return (s, m)
  | .error e, _ | _, .error e => refusePart "input" s!"loop_candidate: {e}"

/-- The part a module is: its last name. -/
inductive OblModule where
  | data
  | valid (j : Nat)
  | obl

def oblModule : PartM OblModule := do
  let m := (← getEnv).mainModule
  match m.components.getLast?.map (·.toString) with
  | some "Data" => return .data
  | some "Obl" => return .obl
  | some s =>
    if s.startsWith "V" then
      if let some j := (s.drop 1).toString.toNat? then return .valid j
    refusePart "input" s!"{m}: not a Data, V<j> or Obl module"
  | none => refusePart "input" "no module name"

syntax (name := certifyLoopOblPart) "certify_loop_obligations_part " str : command

elab_rules : command
  | `(certify_loop_obligations_part $r) => loopPart "loop_obligations" r.getString do
    let f ← loopFn
    let ns := (← runNs) ++ `Loops ++ Name.mkSimple f.fn
    let nsI := mkIdent ns
    let part ← oblModule
    match f.route, part with
    | .loopErasure _, .data =>
      let p ← Certify.Loop.Obl.runPlan (← oblInputs f) "obligations"
      Certify.Loop.inNamespace nsI (← Certify.Loop.Obl.dataCmds p)
      for n in [`ss, `T, `I, `μ] do recordDecl (ns ++ n)
    | .while _, .data =>
      let ((Is, μs), (I, μ)) ← candidates f
      let p ← Certify.Loop.While.runPlan (← oblInputs f) Is μs I μ
      Certify.Loop.inNamespace nsI (← Certify.Loop.Obl.dataCmds p.data)
      for n in [`ss, `T, `I, `μ] do recordDecl (ns ++ n)
    | .loopErasure _, .valid j | .while _, .valid j =>
      let wide := match f.route with | .while _ => true | _ => false
      let had := (← getEnv).constants.map₂.toList.map (·.1)
      let cmds ← Certify.Loop.Obl.validCmds ns j validChunks wide
      Certify.Loop.inNamespace nsI cmds
      let n ← liftCoreM <| Certify.Loop.countDecls ns "q"
      for i in List.range n do
        let v := ns ++ Name.mkSimple s!"v{i}"
        if (← getEnv).contains v && !had.contains v then recordDecl v
    | .loopErasure _, .obl =>
      let inp ← oblInputs f
      let p ← Certify.Loop.Obl.runPlan inp "obligations"
      Certify.Loop.inNamespace nsI (← Certify.Loop.Obl.oblCmds inp p ns)
      for n in [`obl, `certified] do
        if (← getEnv).contains (ns ++ n) then recordDecl (ns ++ n)
    | .while _, .obl =>
      let inp ← oblInputs f
      let ((Is, μs), (I, μ)) ← candidates f
      let p ← Certify.Loop.While.runPlan inp Is μs I μ
      Certify.Loop.inNamespace nsI (← Certify.Loop.While.oblCmds inp p ns)
      for n in [`obl, `certified, `src_valid] do
        if (← getEnv).contains (ns ++ n) then recordDecl (ns ++ n)
    | _, _ => refusePart "input" s!"{f.qualified}: not a loop route"

macro_rules | `(#certify loop_obligations $r) => `(certify_loop_obligations_part $r)

end Certify.Loop.Part
