import Certify.Statement.Plain
import Certify.Statement.Loop
import Certify.Statement.Request
import Certify.Command
import Certify.Audit.Canon
import Certify.Audit.NonVacuity
import Certify.Statement.Refusal

/-!
# certify_statement and certify_final

The generated statement module of a run is its imports and one command,

    #certify statement "<request>"

and its final module is its imports and

    #certify final "<request>"

where the run's `Config` is derived from the request and its documents
(`Certify.Statement.Request`); `certify_statement r#"{CONFIG}"#` takes a `Config` as JSON
directly, for the tests and the committed trees outside a run's conventions. `certify_statement` elaborates, inside
`namespace Certified.NAME.Final`, the declarations the mode builds (`runtimeHex`, `runtimeBytes`,
`code`, `NonVacuous`, `Statement`, `bound` …) and records the run's record (statuses, statement,
excluded, assumptions) in the module's environment, where `lake exe certify statement-record NAME`
reads it back. `certify_final` elaborates the mode's proof against the constant
`Certified.NAME.Final.Statement` itself (no name is resolved, so nothing the proof module declares,
aliases or rewrites by a macro can change the theorem's type) and adds `Certified.NAME.Final.final`
with exactly that type, only once the headline's non-vacuity companion holds in the module's
environment (`Certify.Audit.NonVacuity.holds`): `Certified.NAME.Final.Satisfiable`, from a module
apart, is the instance of every hypothesis of the statement, recomputed from its value, and
`Certified.NAME.Final.satisfiable` proves exactly it with the three axioms. A headline whose
hypotheses cannot all hold has no such companion, so no final is declared (the classes
`nonvacuity_missing` and `nonvacuity_failed`).
-/

set_option hygiene false

namespace Certify.Statement

open Lean Elab Command

/-- Records of the statement modules of this environment: (namespace, record as JSON). -/
initialize recordExt : SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[] }

/-- The plan of a run: the mode its shape names. -/
def plan (cfg : Config) : CommandElabM (Run × Plan) := do
  let r ← Run.mk' cfg
  let p ← if r.shape.parts.isSome && r.shape.statement == some "expected" then loopExpectedMode r
    else if r.shape.parts.isSome then partsMode r
    else plainMode r
  return (r, p)

def readConfig (s : String) : CommandElabM Config := do
  match Json.parse s >>= fromJson? with
  | .ok c => return c
  | .error e => refuse s!"the run's config does not read: {e}"

syntax (name := certifyStatement) "certify_statement " str : command
syntax (name := certifyFinal) "certify_final " str : command
macro_rules | `(#certify statement $r) => `(certify_statement $r)
macro_rules | `(#certify final $r) => `(certify_final $r)

/-- The statement's declarations of a run's plan, and the record stored with the module. -/
def statementOfPlan (rp : Run × Plan) : CommandElabM Json := do
  let (r, p) := rp
  let ns := mkIdent (nameOf r.ns)
  elabCommand (← `(namespace $ns))
  -- Each declaration's errors are its own in the part's report (`withDecl`).
  for d in p.decls do elabDeclCommand d
  elabCommand (← `(end $ns))
  modifyEnv (recordExt.addEntry · (nameOf r.ns, p.record.compress))
  return p.record

/-- The statement's declarations, and the record stored with the module. -/
def statementOf (cfg : Config) : CommandElabM Json := do
  statementOfPlan (← plan cfg)

/-- The step of `finalOf` a run is at: what refused it when it throws (`finalRun`). -/
inductive FinalStep where
  | plan
  | statement
  | companion (cls : String)
  | proof
  | declare
  deriving Inhabited

/-- The step of the running `finalOf`. -/
initialize finalStep : IO.Ref FinalStep ← IO.mkRef .plan

/-- The range of message indices the running `finalOf`'s elaboration of the proof logged. -/
initialize proofSpan : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)

/-- The final theorem, elaborated against the constant Statement; returns its name and axioms. -/
def finalOf (cfg : Config) : CommandElabM (Name × Array Name) := do
  finalStep.set .plan
  let (r, p) ← plan cfg
  let ns := nameOf r.ns
  let stmt := ns ++ `Statement
  let fin := ns ++ `final
  finalStep.set .statement
  unless (← getEnv).contains stmt do refuse s!"{stmt} is not in the environment (import {r.modRoot}.Statement)"
  -- The headline's companion first (Certify/Audit/NonVacuity.lean): no final for a headline whose
  -- hypotheses are not shown satisfiable together by its own linked instance.
  if let .error (cls, why) ← liftTermElabM (Certify.Audit.NonVacuity.holds ns) then
    finalStep.set (.companion cls)
    throwError (Json.compress (Json.mkObj [("ok", false), ("kind", cls),
      ("message", s!"certify_final: {why}")]))
  -- The proof against the constant Statement, then the theorem (a step of its own: a clash of
  -- names or the kernel refusing the value is not the proof failing to elaborate).
  finalStep.set .proof
  proofSpan.set ((← messageCount), (← messageCount) + 1000000)
  let ty := mkConst stmt
  let v ← liftTermElabM do
    Term.withDeclName fin do
    Term.withoutErrToSorry do
      let v ← Term.elabTermEnsuringType p.proof ty
      Term.synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars v
      if v.hasMVar || v.hasSyntheticSorry then
        throwError "certify_final: the proof of {stmt} has holes"
      return v
  proofSpan.set ((← proofSpan.get).1, (← messageCount))
  finalStep.set .declare
  liftCoreM (addDecl (.thmDecl { name := fin, levelParams := [], type := ty, value := v }))
  return (fin, ← liftCoreM (collectAxioms fin))

/-! ## The refusal record of an inline run (`Certify.Statement.Refusal`) -/

/-- The first node of kind K in STX. -/
partial def findKind? (k : SyntaxNodeKind) (stx : Syntax) : Option Syntax :=
  if stx.getKind == k then some stx else stx.getArgs.findSome? (findKind? k)

open FinalNeg

/-- Whether the kernel decides the proposition of DECL, one of DECLS elaborated in namespace NS
(`theorem D : P := …`), false: P's `Decidable` instance applied by `decide` is definitionally
`false` to the kernel, as `decide +kernel` evaluates it. False when DECL is not among them, or its
proposition does not elaborate or decide. -/
def decidedFalse (ns : Name) (decls : Array Syntax) (decl : Name) : CommandElabM Bool := do
  let some d := decls.find? (fun d => (declIdOf? d).map (ns ++ ·.eraseMacroScopes) == some decl) | return false
  let some sig := findKind? ``Lean.Parser.Command.declSig d | return false
  let tyStx := sig[1][1]
  try
    withNamespace ns <| liftTermElabM do
      let ty ← Term.elabType tyStx
      Term.synthesizeSyntheticMVarsNoPostponing
      let ty ← instantiateMVars ty
      if ty.hasMVar || ty.hasSyntheticSorry then return false
      let inst ← Meta.synthInstance (mkApp (mkConst ``Decidable) ty)
      let e := mkApp2 (mkConst ``Decidable.decide) ty inst
      return (Kernel.isDefEq (← getEnv) {} e (mkConst ``Bool.false)) matches .ok true
  catch _ => return false

/-- The errors logged from message N0 on by the declarations DECLS elaborated in namespace NS
(through `Certify.elabDeclCommand`), each with the declaration whose elaboration logged it
(`Certify.withDecl`'s innermost span; none for one logged outside them) and its check: a tagged
one's (`tagCheck`); `bytecode_decide` for an error of `bound` or `runtime_is_fresh` whose
proposition the kernel decides false; `other` for the rest. -/
def statementErrors (ns : Name) (decls : Array Syntax) (n0 : Nat) : CommandElabM (Array RefusalEntry) := do
  let spans ← declSpans.get
  let msgs := (← get).messages.toList.toArray
  let mut out := #[]
  for i in [n0:msgs.size] do
    let m := msgs[i]!
    unless m.severity == .error do continue
    let decl := ((spans.findRev? fun (a, b, _) => a ≤ i && i < b).map (·.2.2)).getD .anonymous
    let c ← match tagCheck m.data.kind with
      | some c => pure c
      | none =>
        if (decl == ns ++ `bound || decl == ns ++ `runtime_is_fresh) && (← decidedFalse ns decls decl) then
          pure .bytecodeDecide
        else pure .other
    out := out.push (.of decl c m.pos)
  return out

/-- The errors logged from message N0 on, outside every declaration: a tagged one's check, else
`other`. -/
def loggedErrors (n0 : Nat) : CommandElabM (Array RefusalEntry) := do
  let msgs := (← get).messages.toList.toArray
  let mut out := #[]
  for i in [n0:msgs.size] do
    let m := msgs[i]!
    if m.severity == .error then out := out.push (.of .anonymous ((tagCheck m.data.kind).getD .other) m.pos)
  return out

/-- The check of an exception a stage's run threw: a resource limit, a tagged one's, the
generator's refusal record (`{"ok": false, "refused": "statement", ..}`, decoded), or `other`. -/
def thrownCheck (e : Exception) : CommandElabM Check := do
  if e.isRuntime then return .resource
  if let some c := tagCheck e.toMessageData.kind then return c
  match (Json.parse (← e.toMessageData.toString) >>= fromJson? : Except String RefusalRecord) with
  | .ok { refused := some "statement", .. } => return .generator
  | _ => return .other

/-- Where an exception was thrown. -/
def excPos (e : Exception) : CommandElabM Position :=
  return (← getFileMap).toPosition (e.getRef.getPos?.getD 0)

/-- The environment variable that asks a stage's run for its refusal record: `1`, which
`statement-final-neg` sets for every module it compiles. Without it the run prints only its own
errors, as every other compile of these commands (tests that check their messages, committed trees)
expects. -/
def refusalRecordVar : String := "CERTIFY_STAGE_REFUSAL"

/-- Logs the refusal record of STAGE's run with ENTRIES (`StageRefusal`), one error of the module,
when asked (`refusalRecordVar`); nothing when the run logged no error and threw none. -/
def logRefusal (stage : Stage) (entries : Array RefusalEntry) : CommandElabM Unit := do
  unless (← IO.getEnv refusalRecordVar) == some "1" do return
  unless entries.isEmpty do
    logError (toMessageData (toJson ({ stage_refusal := stage.id, errors := entries } : StageRefusal)).compress)

/-- K elaborated synchronously (`Elab.async` off, as `Certify.runPart` elaborates a part), so
every error a declaration logs is in the log, inside its span, before the record is written. -/
def synchronously {α} (k : CommandElabM α) : CommandElabM α :=
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) k

/-- `certify_statement` on an inline config: `statementOf`, then its refusal record (every error
it logged, by `statementErrors`, and the exception it threw, an error of `Statement`: the
generator's refusal before any declaration), then that exception again. -/
def statementRun (cfg : Config) : CommandElabM Unit := synchronously do
  let ns := finalNs cfg.name
  let n0 ← messageCount
  declSpans.set #[]
  let mut decls : Array Syntax := #[]
  let mut thrown : Option Exception := none
  try
    let rp ← plan cfg
    decls := rp.2.decls.map (·.raw)
    discard (statementOfPlan rp)
  catch e => thrown := some e
  let mut entries ← statementErrors ns decls n0
  if let some e := thrown then entries := entries.push (.of (ns ++ `Statement) (← thrownCheck e) (← excPos e))
  logRefusal .statement entries
  if let some e := thrown then throw e

/-- `certify_final` on an inline config: `finalOf`, then its refusal record (every error it logged,
an error of `final` while it elaborated the proof, and the exception it threw, by the step it threw
at: the plan's on `Statement` (the generator's refusal, `thrownCheck`), a missing statement
`other` on `Statement`, the companion's class on `satisfiable`, the proof's `proof` on `final` (a
tagged one's check, a resource limit's), the declaration's `other` on `final`), then that exception
again. -/
def finalRun (cfg : Config) : CommandElabM Unit := synchronously do
  let ns := finalNs cfg.name
  let n0 ← messageCount
  finalStep.set .plan
  proofSpan.set (0, 0)
  let thrown ← try discard (finalOf cfg); pure none catch e => pure (some e)
  let (a, b) ← proofSpan.get
  let msgs := (← get).messages.toList.toArray
  let mut entries : Array RefusalEntry := #[]
  for i in [n0:msgs.size] do
    let m := msgs[i]!
    unless m.severity == .error do continue
    entries := entries.push <| if a ≤ i && i < b then .of (ns ++ `final) ((tagCheck m.data.kind).getD .proof) m.pos
      else .of .anonymous ((tagCheck m.data.kind).getD .other) m.pos
  if let some e := thrown then
    let pos ← excPos e
    let c ← match ← finalStep.get with
      | .plan => do pure (ns ++ `Statement, ← thrownCheck e)
      | .statement => pure (ns ++ `Statement, .other)
      | .companion cls => pure (ns ++ `satisfiable, nonvacCheck cls)
      | .proof =>
        if e.isRuntime then pure (ns ++ `final, .resource)
        else pure (ns ++ `final, (tagCheck e.toMessageData.kind).getD .proof)
      | .declare => pure (ns ++ `final, .other)
    entries := entries.push (.of c.1 c.2 pos)
  logRefusal .final entries
  if let some e := thrown then throw e

/-- The record's lines the driver lifts into its own record unchanged, decoded once from the
record (a line the record lacks is `null`). -/
structure RecordProbes where
  statuses : Option Json := none
  excluded : Option Json := none
  assumptions : Option Json := none
  statement : Option Json := none
  deriving FromJson

/-- The record's lines the driver lifts into its own record unchanged. -/
def probesOf (record : Json) : List (String × Json) :=
  let p : RecordProbes := (fromJson? record).toOption.getD {}
  [("statuses", p.statuses.getD .null), ("excluded", p.excluded.getD .null),
    ("assumptions", p.assumptions.getD .null), ("statement", p.statement.getD .null)]

/-- The digest of the statement of the run whose final namespace is `ns`, in `env`: the digest of
the canonical printing of `Statement`'s value (`Certify.Audit.statementSha256?`), the one the replay
receipt's and check-final's `statement_sha256` carry. -/
def statementSha256 (env : Environment) (ns : Name) : Except String String :=
  match Certify.Audit.statementSha256? env (ns ++ `Statement) with
  | some d => .ok d
  | none => .error s!"{ns ++ `Statement} is not a definition of the environment"

/-- The argument is the run's config itself (a JSON object: the form the tests and the committed
trees outside the driver's conventions use), or the path of a certify request, from which
`Certify.Statement.Request` derives the config. -/
def isInline (s : String) : Bool := s.trimAsciiStart.startsWith "{"

@[command_elab certifyStatement] def elabCertifyStatement : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  if isInline s then
    statementRun (← readConfig s)
  else
    runPart "certify_statement" s do
      let cfg ← configOfRequest
      -- The derived config, for the reader of the report (and the negative controls, which mutate it).
      PartM.probe "config" (toJson cfg)
      let record ← statementOf cfg
      for (k, v) in probesOf record do PartM.probe k v
      PartM.probe "record" record
      -- The statement's digest, the one the replay receipt and check-final write.
      match statementSha256 (← getEnv) (nameOf s!"Certified.{cfg.name}.Final") with
      | .ok d => PartM.probe "statement_sha256" (.str d)
      | .error e => throwError "certify_statement: {e}"

@[command_elab certifyFinal] def elabCertifyFinal : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  if isInline s then
    finalRun (← readConfig s)
  else
    runPart "certify_final" s do
      let (fin, axs) ← finalOf (← configOfRequest)
      PartM.record { name := toString fin, status := .checked, axioms := axs.map toString,
                     statement := some s!"{fin.getPrefix}.Statement" }

/-- The record a statement module recorded, read from an environment that imports it. -/
def recordOf? (env : Environment) (ns : Name) : Option Json := Id.run do
  for i in [0:env.header.moduleNames.size] do
    for (n, j) in recordExt.getModuleEntries env i do
      if n == ns then return (Json.parse j).toOption
  return none

end Certify.Statement
