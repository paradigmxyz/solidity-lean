import Certify.Loop.ResourcesCore
import Verify.Spec.TreeLoop
import Verify.ShapeBundle
import Certify.Rules

/-!
# `certify_loop_nonvac`: the exported postcondition rejects something on the loop's valid calls

The command form of solar's `loop_final.py` `Loop/<fn>/NonVac` module: `decodes` (the witness's
return data decodes as the function's returns, `decide +kernel`) and `post_rejects`: for every
iteration bound `K ≤ Kmax`, the loop function's call with zero arguments from the witness storage
is valid, and a success that writes 1 to every slot and returns `nrets` words `word` does not meet
the export's postcondition in the fixed frame `SolidCore.Spec.TreeLoop.ctx0`. Same names and
statements as the Python's text. The proof's script is built by quotation; its three verification
conditions (the witness's validity, the precondition of the witness call and the rejection of the
success by the ensures) are `certify_vc`'s (Certify/Rules.lean: `certify_leaf`, the `Pre`
generator's witness form `certify_pre_witness`, and `certify_leaf` with the spec's equations).
-/

namespace Certify.Loop.NonVac

open Lean Elab Command
open Certify.Loop

set_option hygiene false

def num (n : Nat) : Term := Syntax.mkNumLit (toString n)

/-- `certify_loop_nonvac`'s input. -/
structure NonVacInput where
  ns : String
  /-- The export's bundle, e.g. `Certified.x.gen.C.Spec.C`. -/
  bundle : String
  /-- The valid calls, e.g. `Certified.x.Loop.f.Valid.valid`. -/
  valid : String
  sel : Nat
  nargs : Nat
  /-- The loop function's spec in the bundle. -/
  index : Nat
  nrets : Nat
  word : Nat
  Kmax : Nat
  /-- The witness storage (loop_final's `WITNESS_STORAGE`). -/
  storage : List (Nat × Nat)
  deriving FromJson, Repr, Inhabited

def runNonVac (j : Json) : CommandElabM Unit := do
  let r : NonVacInput ← decode "nonvacuous" j
  unless r.word < 256 do refuseRecord "nonvacuous" "the witness word is not below 256"
  let ns := identOf r.ns
  let bd := identOf r.bundle
  let specs := identOf (r.bundle ++ ".spec.specs")
  let valid := identOf r.valid
  let sel := num r.sel
  let idx := num r.index
  let kmax := num r.Kmax
  let cmds : Array (String × Syntax) ← liftMacroM do
    let outWords : Array Term := ((List.range r.nrets).flatMap fun _ => List.replicate 31 0 ++ [r.word]).toArray.map num
    let rets : Array Term := (List.replicate r.nrets r.word).toArray.map num
    let zeros : Array Term := (List.replicate r.nargs 0).toArray.map num
    let stItems ← r.storage.toArray.mapM fun (a, b) => `(($(num a), $(num b)))
    let st ← `([$stItems,*])
    let call ← `({ calldata := Abi.calldata $sel [$zeros,*], callvalue := 0, storage := $st })
    let out ← `([$outWords,*])
    let retsT ← `([$rets,*])
    let spec ← `($specs[$idx]'(by decide))
    let mut wit : Array Term := #[st]
    wit := wit ++ zeros
    wit := wit.push (← `(by certify_vc))
    let witT ← `(⟨$wit,*⟩)
    let post ← `(SolidCore.Refinement.Shapes.bundlePost $bd (fun _ => SolidCore.Spec.TreeLoop.ctx0) SolidCore.Refinement.Shapes.idStep)
    let mut out' : Array (String × Syntax) := #[]
    out' := out'.push ("decodes", ← `(command|
      theorem decodes : decodeWords ($spec).rets (words $out) = some $retsT := by
        decide +kernel))
    out' := out'.push ("post_rejects", ← `(command|
      theorem post_rejects {K : Nat} (_hK : K ≤ $kmax) :
          ∃ (call : SolarTV.Call) (obs : SolarTV.Observable), ($valid K) call ∧
            (∃ s ∈ $specs, s.selector = $sel ∧
              ∃ vs, SolidCore.Spec.decodeWords s.rets (SolidCore.Spec.words obs.output) = some vs) ∧
            ¬ ($post) call obs := by
        refine ⟨$call, ⟨true, $out, [], fun _ => 1⟩, $witT,
          ⟨$spec, List.getElem_mem _, by decide, $retsT, decodes⟩, fun h => ?_⟩
        have hpre : Pre $bd ($spec) SolidCore.Spec.TreeLoop.ctx0
            ⟨SolidCore.Refinement.slotValue $st, Ghost.zero, 1⟩ $call [$zeros,*] := by
          certify_vc
        obtain ⟨rets, hdec, hens, -⟩ := (h _ (List.getElem_mem _) _ _ hpre).1 rfl
        have hr := Option.some.inj (hdec.symm.trans decodes)
        subst hr
        certify_vc))
    pure out'
  elabCommand (← `(command| namespace $ns))
  elabCommand (← `(command| open SolarTV SolidCore.Refinement SolidCore.Spec))
  for (d, stx) in cmds do
    elabDecl "nonvacuous" d stx
  checkAxioms "nonvacuous" (nameOf r.ns ++ `post_rejects)
  elabCommand (← `(command| end $ns))

syntax (name := loopNonVac) "certify_loop_nonvac " (str <|> ident) : command

@[command_elab loopNonVac]
def elabLoopNonVac : CommandElab := fun stx => do runNonVac (← jsonOfSource stx[1])

end Certify.Loop.NonVac
