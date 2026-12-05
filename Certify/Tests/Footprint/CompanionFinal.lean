import Certify.Tests.Footprint.Satisfiable
import Certify.Statement.Companion
import Certify.Audit.Premises

open Lean Meta Elab Command Certify.Statement

/-! # The final proof under the premise (Companion.lean's last check), for `TokFlat`

The statement part's proof of each footprint statement, elaborated against `Statement` itself from
the Shape part's `published` (the translation on every valid call, and the certified shape on the
valid calls meeting the premise, as `certifiedUnder_of_refines` concludes) and `nonvacuous`
(rejections on calls meeting the premise), taken as the hypotheses `hpub` and `hnv`. -/

namespace Certify.Tests.Footprint

open Lean Meta Elab Term

/-- The proof the statement part generates for `cfgS`, checked against `ns.Statement` under
`hpub : pub` and `hnv : nv`; an error when it does not check or leaves a hole. -/
def finalUnder (cfgS : String) (ns : Name) (pub nv : Lean.Term) : CommandElabM Unit := do
  let cfg ← readConfig cfgS
  let (_, p) ← plan cfg
  liftTermElabM do
    let pubT ← elabType pub
    let nvT ← elabType nv
    withLocalDeclD `hpub pubT fun hp => withLocalDeclD `hnv nvT fun hn => do
      let v ← withoutErrToSorry <| elabTermEnsuringType p.proof (mkConst (ns ++ `Statement))
      synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars v
      if v.hasMVar || v.hasSyntheticSorry then throwError "{ns}: the final proof has holes"
      let f ← mkLambdaFVars #[hp, hn] v
      check f

/-- What the Shape part publishes for the run whose final namespace is `ns`, export bundle `B` and
premise `P`: `published` and `nonvacuous`'s types (without a succeeds witness). -/
def shapeTypes (ns B : Name) (P : Lean.Term) : CommandElabM (Lean.Term × Lean.Term) := do
  let code := mkIdent (ns ++ `code)
  let b := mkIdent B
  let valid ← `(SolidCore.Refinement.Shapes.genericValid Certify.Tests.Footprint.Tok.fns Certify.Tests.Footprint.Tok.storageLit)
  let validU ← `(fun call => $valid call ∧ $P call)
  let allowed ← `(SolidCore.Refinement.Shapes.bundleAllowed $b SolidCore.Refinement.Shapes.ctxOfCall)
  let post ← `(SolidCore.Refinement.Shapes.bundlePost $b SolidCore.Refinement.Shapes.ctxOfCall
    (SolidCore.Refinement.Shapes.exportStep $b))
  let sem ← `(SolidCore.Refinement.solidCore Certify.Tests.Footprint.Tok.fuel)
  let pub ← `(∃ c, Certify.Tests.Footprint.Tok.contract? = .ok c ∧
    SolidCore.Refinement.Shapes.Compiled $sem c $code $valid (fun _ => 100) ∧
    SolidCore.Refinement.Shapes.Certified $sem c $code $validU $allowed $post (fun _ => 100))
  let nv ← `((∃ (call : SolarTV.Call) (obs : SolarTV.Observable), $validU call ∧ ¬ $post call obs) ∧
    (∃ (call : SolarTV.Call) (obs : SolarTV.Observable), $validU call ∧ obs.success = false ∧ ¬ $allowed call obs))
  return (pub, nv)

set_option maxHeartbeats 4000000 in
run_cmd do
  let (pub, nv) ← shapeTypes `Certified.TokFlat.Final `Certified.TokFlat.gen.Tok.Spec.Tok
    (← `(SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])]))
  finalUnder flatCfg `Certified.TokFlat.Final pub nv

end Certify.Tests.Footprint
