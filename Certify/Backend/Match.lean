import Lean
import Certify.Command
import Certify.Backend.Output
import Certify.Backend.Retarget
import Certify.Backend.PathTactic

/-!
# `#certify backend_match "<request>"`: the backend's MIR path proofs at the driver's `stage0`

The backend proves what its first lowered MIR module (`<ns>.stage`, translated from the solar-tv
capture of the compile) returns on every call: one theorem per path (`<ns>.mirPath<i>`), the
module layer's result from a run (`<ns>.result_of_checked`), and their case split
(`<ns>.mir_adapter`), all about `<ns>.sourceResult`. This part states and proves the same
declarations for the module the certification driver exported (`SolarTV.Export.<run>.<contract>.stage0`),
reading the backend's declarations from the environment:

* `sourceResultS0`, `resultOfCheckedS0` and `mirAdapterS0` are the backend's declarations with
  `stage` replaced by `stage0` (and every retargeted declaration by its copy), as terms: the kernel
  checks each copy;
* `mirPathS0_<i>` states `mirPath<i>`'s statement about `stage0` and proves it with the backend's
  method (`Certify.Backend.pathTactic`), since the backend's proof evaluates its own module;
* `stage_match`: both modules give the same result view on every call,
  `mirAdapterS0.trans mir_adapter.symm`.

The adapter namespace `<ns>` is the namespace of the one `mir_adapter` the backend modules
(`backend_output`) declare. Every module `backend_output` names must be imported, and its file must
have the digest the document names.
-/

namespace Certify.Backend

open Lean Elab Command Meta Term Schema

/-- The driver's first lowered MIR for the request: `SolarTV.Export.<run>.<contract>.stage0`. -/
def stage0Name (req : CertifyRequest) : Name :=
  ((`SolarTV.Export).str req.name |>.str req.contract) |>.str "stage0"

/-- The modules of the environment whose constants retargeting follows: the backend's and the one
being elaborated. -/
def localModules (out : BackendOutput) : CommandElabM (Name → CoreM Bool) := do
  let env ← getEnv
  let mut idxs : Array Nat := #[]
  for m in out.modules do
    match env.getModuleIdx? m.name.toName with
    | some i => idxs := idxs.push i.toNat
    | none => throwError "backend_match: the backend module {m.name} is not imported"
  let fixed := idxs
  return fun c => do
    let env ← getEnv
    match env.getModuleIdxFor? c with
    | some i => return fixed.contains i.toNat
    | none => return env.contains c

/-- The adapter namespace: the namespace of the one `mir_adapter` the backend modules declare. -/
def adapterNamespace (isLocal : Name → CoreM Bool) : CommandElabM Name := do
  let env ← getEnv
  let mut found : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if let .str p "mir_adapter" := n then
      if ← liftCoreM (isLocal n) then found := found.push p
  match found with
  | #[ns] => return ns
  | #[] => throwError "backend_match: no backend module declares a mir_adapter"
  | _ => throwError "backend_match: several backend namespaces declare a mir_adapter: {found}"

/-- The EVM forks a type names (constructors of an inductive named `…Fork`). -/
def forksOf (env : Environment) (e : Expr) : Array String :=
  e.getUsedConstants.filterMap fun c =>
    match env.find? c, c with
    | some (.ctorInfo v), .str _ s => if v.induct matches .str _ "Fork" then some s else none
    | _, _ => none

/-- The axioms a constant depends on, as names. -/
def axiomsOf (n : Name) : CoreM (Array String) := do
  return (← collectAxioms n).map (·.toString)

/-- Records a theorem the part added, with its axioms and statement. -/
def recordTheorem (n : Name) : PartM Unit := do
  let ax ← liftCoreM (axiomsOf n)
  let ty ← liftCoreM do return (← getConstInfo n).type
  let stmt ← liftTermElabM do return toString (← ppExpr ty)
  PartM.record { name := n.toString, status := .checked, axioms := ax, statement := some stmt }

/-- Runs `k` with the kernel checking every declaration before `addDecl` returns (`Elab.async`
off), so a declaration the kernel refuses fails the part instead of only logging an error. -/
def withSyncKernel {α} (k : PartM α) : PartM α := fun ctx =>
  withScope (fun sc => { sc with opts := sc.opts.setBool `Elab.async false }) (k ctx)

/-- The part. -/
def backendMatch : PartM Unit := do
  let c ← read
  let some (out, _) ← (readBackendOutput c.req c.dir : IO _)
    | throwError "backend_match: the request names no backend_output document"
  for d in c.req.documents.filter (·.kind == "backend_output") do PartM.noteDocument d
  let isLocal ← localModules out
  let ns ← adapterNamespace isLocal
  let env ← getEnv
  let stage0 := stage0Name c.req
  let stage := ns ++ `stage
  let sourceResult := ns ++ `sourceResult
  let resultOfChecked := ns ++ `result_of_checked
  let mirAdapter := ns ++ `mir_adapter
  for n in [stage0, stage, sourceResult, resultOfChecked, mirAdapter] do
    unless env.contains n do throwError "backend_match: {n} is not declared"
  -- The two modules have one type, the module layer's program.
  liftTermElabM do
    let t0 ← inferType (mkConst stage0)
    let t ← inferType (mkConst stage)
    unless ← isDefEq t0 t do
      throwError "backend_match: {stage0} : {t0} and {stage} : {t} differ in type"
  -- The backend is stated for the fork the document names.
  let adapterType := (← getConstInfo mirAdapter).type
  let forks := forksOf env adapterType
  unless forks.all (· == out.fork) do
    throwError "backend_match: the backend_output names fork {out.fork}, {mirAdapter} is stated for {forks}"
  let paths := Id.run do
    let mut ps : Array Name := #[]
    let mut i := 0
    while env.contains (ns.str s!"mirPath{i}") do
      ps := ps.push (ns.str s!"mirPath{i}")
      i := i + 1
    return ps
  if paths.isEmpty then throwError "backend_match: {ns} declares no mirPath0"
  let st0 : RetargetState := { subst := ({} : NameMap Name).insert stage stage0 }
  let stRef ← IO.mkRef st0
  let run {α} (k : RetargetM α) : CommandElabM α := liftCoreM do
    let (a, s) ← k.run (← stRef.get)
    stRef.set s
    return a
  let _ ← run <| retargetConst isLocal "s0" sourceResult (some (ns ++ `sourceResultS0))
  let _ ← run <| retargetConst isLocal "s0" resultOfChecked (some (ns ++ `resultOfCheckedS0))
  -- Each path theorem's statement about stage0, proved with the backend's method in its scope.
  let roots : BackendRoots := {}
  for (p, i) in paths.zipIdx do
    let name := ns.str s!"mirPathS0_{i}"
    let info ← getConstInfo p
    let type ← run <| retargetExpr isLocal "s0" info.type
    let value ← withScope (fun sc => { sc with currNamespace := ns, openDecls := backendOpens roots })
      <| liftTermElabM do
        let mvar ← mkFreshExprSyntheticOpaqueMVar type
        let binders ← forallTelescope type fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
        let hyps ← forallTelescope type fun xs _ => xs.filterMapM fun x => do
          if ← isProp (← inferType x) then return some (← x.fvarId!.getUserName) else return none
        let (_, g) ← mvar.mvarId!.introN binders.size binders.toList
        let rest ← Tactic.run g (pathTactic roots stage0 hyps)
        unless rest.isEmpty do
          throwError "backend_match: {name}: the path is not proved, {rest.length} goals remain"
        let v ← instantiateMVars mvar
        if v.hasMVar || v.hasSorry then throwError "backend_match: {name}: incomplete proof"
        return v
    liftCoreM <| addDecl (.thmDecl { name := name, levelParams := info.levelParams, type := type, value := value })
    run <| bindConst p name
  let adapterS0 ← run <| retargetConst isLocal "s0" mirAdapter (some (ns ++ `mirAdapterS0))
  -- stage_match: stage0's result view is the backend's, on every call.
  let srcInfo ← getConstInfo (ns ++ `sourceResultS0)
  let matchName := ns ++ `stage_match
  let (type, value) ← liftTermElabM do
    forallTelescope adapterType fun xs body => do
      let some (_, lhs, _) := body.eq? | throwError "backend_match: {mirAdapter} is not an equation"
      -- lhs is (sourceResult a b c).map view
      let lhs' := lhs.replace fun e =>
        if e.isAppOf sourceResult then
          some ((srcInfo.value!.instantiateLevelParams srcInfo.levelParams
            e.getAppFn.constLevels!).beta e.getAppArgs)
        else none
      let lhs' := substConsts ((({} : NameMap Name).insert stage stage0)) lhs'
      let type ← mkForallFVars xs (← mkEq lhs' lhs)
      let us := (← getConstInfo mirAdapter).levelParams.map mkLevelParam
      let pf ← mkEqTrans (mkAppN (Lean.mkConst adapterS0 us) xs)
        (← mkEqSymm (mkAppN (Lean.mkConst mirAdapter us) xs))
      let value ← mkLambdaFVars xs pf
      return (type, value)
  let lps := (← getConstInfo mirAdapter).levelParams
  liftCoreM <| addDecl (.thmDecl { name := matchName, levelParams := lps, type := type, value := value })
  let st ← stRef.get
  for n in [ns ++ `resultOfCheckedS0] ++ (List.range paths.size).map (fun i => ns.str s!"mirPathS0_{i}") ++
      [adapterS0, matchName] do
    recordTheorem n
  PartM.probe "namespace" (toJson ns.toString)
  PartM.probe "stage0" (toJson stage0.toString)
  PartM.probe "fork" (toJson out.fork)
  PartM.probe "paths" (toJson paths.size)
  PartM.probe "auxiliary_copies" (toJson (st.copies.map (·.toString)))

syntax (name := certifyBackendMatch) "certify_backend_match " str : command

elab_rules : command
  | `(certify_backend_match $r) => runPart "backend_match" r.getString (withSyncKernel backendMatch)

macro_rules | `(#certify backend_match $r) => `(certify_backend_match $r)

end Certify.Backend
