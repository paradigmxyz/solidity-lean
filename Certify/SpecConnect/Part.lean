import Certify.Command
import Certify.SpecConnect.Command
import Certify.SpecConnect.SpecExport

/-!
# `#certify spec_connect "<request>"`

The spec connection as a part of `#certify` (Certify/Command.lean): the configuration comes from the
`certify_request` and its documents, and the outcome is the part's `lean_report`.

* The core module's namespace is `<request.module>.Lowering`, the connection's `<request.name>.SpecConnect`.
* The bundle is the `spec_export` document's contract `request.contract` (a document with several
  contracts never yields one by default). The document is decoded once and checked whole first
  (`PartM.document?`: its form, then the decoders `decodeSpecExport` uses), its closure included:
  a closure that lists a source twice, or whose `source_closure_sha256` is not the digest of its
  sources and remappings, is refused (`SpecClosureJ.ofWire`) before the bundle is bound or any spec
  connected. One rule binds it before anything is proved
  (`bindContractExport`), whether the run's exported spec module (`<module>.gen.<C>.Spec.<C>`) is
  imported or not. When the bundle is not defined, none of the constants beside it (`<C>_ghostSets`,
  `<C>_ghostRefused`, `<C>_ctor`, `<C>_ctorRefused`, `<C>_ctorGhostSets`) may be defined either,
  and this part defines them all from the document. Then, either way, the bundle must be the
  document's, and the constants beside it exactly those the document states, each with its value,
  and none it says is absent (`importedMismatch?`: the elaborator's definitional equality, the
  kernel's when the module checks).
* `any_caller` and the routes come from the request (`configOfRequest`: a `loopErasure` or `while` route
  selects `--loops` and the core module `<module>.LoopCore`, a `while` route its obligation module
  `<name>.Loops.<F>.Obl`, an `unrolled` one the unrolled stage); the constructor's arguments from the
  request's widths under `--loops`, else by the core module (`ctorWidths`, `deployed_of`); the ghost
  state fixed, as the driver connects the certified tier; `<ns>.digest_eq` joins the kernel checks'
  equations when the core module has it. Every proof runs within the part's budget (`partBudget`:
  the module's entry in the request's `lean.budgets`, else its `lean` limits; `maxHeartbeats`,
  `maxRecDepth`): a proof's own budget lowers them and never raises them.
* The part succeeds only when it publishes at least one theorem and each is declared: a run that
  selects or proves no function spec is refused (`refused (unproved)`), never a success.
* Each published theorem is reported `checked` with its statement and axioms; each refusal `refused`,
  each failed obligation `failed` (with its unsolved goal), each kernel-checked counterexample `refuted`
  under the name of its declaration, with its statement and axioms (a refutation that needs an axiom
  but the three is no refutation), with class `spec refused`, `spec failed` or `spec refuted`.
-/

namespace Certify.SpecConnect

open Lean Elab Command Certify Schema

/-- The while route's obligation module of the spec function `fn` of a run, as the driver lays it
out (loop_cuts.py's step 3w): module `<name>.Loops.<F>.Obl`, whose namespace `<module>.Loops.<F>`
defines the loop data `wd` and the erased tree `Te`. -/
def whileInputOf (req : CertifyRequest) (fn : String) : WhileInput :=
  let fid := Name.mkSimple (ident fn)
  { name := fn, module := req.moduleRoot.toName ++ `Loops ++ fid ++ `Obl, ns := req.module.toName ++ `Loops ++ fid }

/-- The configuration of the spec connection of a request, with the bundle `bundle`. The request's
routes select spec_connect.py's options: a `loopErasure` or `while` route `--loops` (the core module is
then `<module>.LoopCore`), each `while` route a `--while` input (`whileInputOf`), an `unrolled` one the
unrolled stage; `generic` routes none. The constructor's arguments: with `--loops`, the request's
constructor widths (`--ctor-args` when it has any); otherwise the core module decides (`ctorWidths` and
`deployed_of`). The proofs' heartbeats are `heartbeats`, the part's budget. -/
def configOfRequest (env : Environment) (req : CertifyRequest) (bundle : Name) (heartbeats : Nat) : Config :=
  let run := req.module.toName
  let isLoop (r : FunctionRoute) : Bool := match r.route with
    | .loopErasure _ | .while _ => true
    | _ => false
  let loops := req.routes.any isLoop
  let ns := run ++ (if loops then `LoopCore else `Lowering)
  { coreModule := ns, «namespace» := ns, bundle, moduleName := req.name.toName ++ `SpecConnect,
    ghostFixed := true, anyCaller := req.anyCaller,
    «using» := if env.contains (ns ++ `digest_eq) then #[ns ++ `digest_eq] else #[],
    imports := if req.routes.any (fun r => match r.route with | .unrolled .. => true | _ => false)
        || env.header.moduleNames.contains `Verify.Generic.UnrollSpec then #[`Verify.Generic.UnrollSpec] else #[],
    loops,
    whiles := req.routes.filterMap fun r => match r.route with
      | .while _ => some (whileInputOf req r.function)
      | _ => none,
    ctorArgs := if loops then some !req.constructorWidths.isEmpty else none,
    specSlots := requestSpecSlots, heartbeats }

/-- The theorems of a run's report: each failure `failed` or `refused` (under `mod`), each refutation
`refuted` under its declaration's name with its statement and axioms, and each published theorem
`checked` with its statement and axioms. -/
def reportOf (mod : Name) (s : RunState) : CommandElabM (Array TheoremResult) := do
  let mut ts : Array TheoremResult := #[]
  for f in s.failures do
    let (status, cls) := if f.obligation == "refused (unproved)" || f.function == "*" then
        (TheoremStatus.refused, "spec refused") else (.failed, "spec failed")
    ts := ts.push
      { name := s!"{mod}.{f.function}.{f.obligation}", status := status, why := some f.reason,
        statement := f.goal, failureClass := some cls }
  let decl (n : Name) : CommandElabM (Option (Array String × String)) := do
    let some ci := (← getEnv).find? n | return none
    let axs ← liftCoreM <| collectAxioms n
    let stmt ← liftTermElabM <| do return toString (← Meta.ppExpr ci.type)
    return some (axs.map toString, stmt)
  for (n, why) in s.refutedDecls.zip s.refuted do
    let d ← decl n
    ts := ts.push
      { name := n.toString, status := .refuted, why := some why, axioms := (d.map (·.1)).getD #[],
        statement := d.map (·.2), failureClass := some "spec refuted" }
  for n in s.proved do
    let some (axs, stmt) ← decl n.toName | continue
    ts := ts.push { name := n, status := .checked, axioms := axs, statement := some stmt }
  return ts

/-- `#certify spec_connect "<request>"`. -/
syntax (name := certifySpecConnect) "certify_spec_connect " str : command

elab_rules : command
  | `(certify_spec_connect $r) => runPart "spec_connect" r.getString do
    let c ← read
    let req := c.req
    -- Decoded once and checked whole, its closure included (`FromJson SpecClosureJ`), before
    -- the bundle is bound.
    let some doc ← PartM.document? SpecJson.SpecExportJ "spec_export"
      | throwError "spec_connect: the request names no spec_export document"
    let ce ← match doc.contract req.contract with
      | .ok ce => pure ce
      | .error e => throwError "spec_connect: {e}"
    let C := req.contract.toName
    let bundle := req.module.toName ++ `gen ++ C ++ `Spec ++ C
    -- One rule binds the bundle and the constants beside it, imported or defined here, before
    -- anything is proved of it.
    let bound ← liftTermElabM (bindContractExport bundle ce)
    let imported ← match bound with
      | .ok imported => pure imported
      | .error why => throwError "spec_connect: {why}"
    PartM.probe "bundle" (Json.mkObj [("constant", toJson bundle.toString),
      ("from", if imported then "imported module" else "spec_export")])
    let cfg := configOfRequest (← getEnv) req bundle c.budget.heartbeats
    let mod := cfg.moduleName
    let (_, s) ← liftM (m := CommandElabM) ((runSpec mod cfg).run { log := false })
    let ts ← liftM (m := CommandElabM) (reportOf mod s)
    for t in ts do PartM.record t
    PartM.probe "proved" (toJson s.proved)
    unless s.failures.isEmpty && s.refuted.isEmpty do
      throwError "spec_connect: {s.failures.size} failures, {s.refuted.size} refutations (see the report)"
    -- Success needs at least one published theorem, each declared and reported checked.
    let checked := ts.filter (·.status == .checked)
    if checked.isEmpty || checked.size != s.proved.size then
      throwError "spec_connect: {s.proved.size} theorems published, {checked.size} declared and checked, so the run proves nothing it reports"

macro_rules | `(#certify spec_connect $r) => `(certify_spec_connect $r)

end Certify.SpecConnect
