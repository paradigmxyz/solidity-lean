import Lean
import Certify.Rec.Final
import Certify.Schema.Sha256

/-!
# `rec_final_check`

`rec_final_check "CONTRACT" "FUNCTION"`, in a module that imports the program's modules, checks the
program table against them: every module the program lists is imported, every constant the shape
names exists, the AST module's recorded source name carries the source digest the table names, the joined theorem `proof` proves the statement the shape names on the pinned bytes,
`∃ c, contract = .ok c ∧ Shapes.Certified (sourceSem fuel) c code valid allowed post gasFn` with
`code` the bytes of `pinnedBytes`, and `nonvacuous` is a theorem that the specification and the
allowed statuses are not vacuous: a valid call with an observable `post` rejects, and one with a
failure `allowed` rejects. A function without a program refuses at step
`program` with the route's reason. `rec_final_check_program P` checks the `Program` constant `P` the
same way (a program not yet in the table).
-/

namespace Certify.Rec.Final

open Lean Meta Elab Command Term

private def refuseProgram (reason : String) : CommandElabM α :=
  throwError (Refusal.render { step := "program", reason })

private unsafe def evalUnsafe (α : Type) [Inhabited α] (ty : Expr) (n : Name) : CommandElabM α :=
  liftTermElabM (Meta.evalExpr α ty (mkConst n))

@[implemented_by evalUnsafe]
private opaque evalConstAs (α : Type) [Inhabited α] (ty : Expr) (n : Name) : CommandElabM α

/-- The program's pinned bytes, evaluated. -/
def pinnedBytesOf (p : Program) : CommandElabM (List Nat) :=
  evalConstAs (List Nat) (mkApp (mkConst ``List [levelZero]) (mkConst ``Nat)) p.pinnedBytes

/-- The SHA-256 of the program's pinned bytes: the bytecode a request for it must name. -/
def pinnedSha256 (p : Program) : CommandElabM String := do
  return Certify.Sha256.hexDigest ⟨((← pinnedBytesOf p).map UInt8.ofNat).toArray⟩

/-- The check of one program against the environment; logs its record when it holds. -/
def checkProgram (p : Program) : CommandElabM Unit := do
  let env ← getEnv
  for m in p.sourceModules ++ p.stageModules ++ p.specModules ++
      [p.proofModule, p.pinnedModule, p.astModule] do
    unless (env.getModuleIdx? m).isSome do refuseProgram s!"{m} is not imported"
  let s := p.shape
  for n in [s.contract, s.fuel, s.sourceSem, s.valid, s.allowed, s.post, s.nonvacuous, s.gasFn,
      s.proof, p.pinnedBytes] do
    unless env.contains n do refuseProgram s!"{n} is not declared"
  -- The AST module is the front end's AST of the source the table names: its recorded source name
  -- carries that source's digest.
  let srcName := p.astModule ++ `importedSourceName
  unless env.contains srcName do refuseProgram s!"{srcName} is not declared"
  let recorded ← evalConstAs String (mkConst ``String) srcName
  unless (recorded.splitOn "/").contains p.sourceSha256 do
    refuseProgram s!"{p.astModule} is not the AST of the source {p.sourceSha256}: its source is {recorded}"
  -- The statement, on the pinned bytes: `code` is the bytecode the table pins, byte by byte.
  let ok ← liftTermElabM <| withoutErrToSorry do
    try
      let code ← `(ByteArray.mk (List.toArray (List.map UInt8.ofNat ($(mkCIdent p.pinnedBytes) : List Nat))))
      let stmt ← `(∃ c, $(mkCIdent s.contract) = .ok c ∧
        $(mkCIdent `SolidCore.Refinement.Shapes.Certified) ($(mkCIdent s.sourceSem) $(mkCIdent s.fuel))
          c $code $(mkCIdent s.valid) $(mkCIdent s.allowed) $(mkCIdent s.post) $(mkCIdent s.gasFn))
      let t ← elabTerm stmt (some (mkSort .zero))
      isDefEq t (← getConstInfo s.proof).type
    catch _ => pure false
  unless ok do refuseProgram s!"{s.proof} does not prove the shape's statement on the pinned bytes {p.pinnedBytes}"
  -- The specification and the allowed statuses are not vacuous: a theorem of exactly that
  -- proposition about the shape's `valid`, `post` and `allowed`.
  unless (← getConstInfo s.nonvacuous) matches .thmInfo _ do
    refuseProgram s!"{s.nonvacuous} is not a theorem"
  let ok ← liftTermElabM <| withoutErrToSorry do
    try
      let valid := mkCIdent s.valid
      let post := mkCIdent s.post
      let allowed := mkCIdent s.allowed
      -- The machine's names as global identifiers: this module does not import them.
      let callT := mkCIdent `SolarTV.Call
      let obsT := mkCIdent `SolarTV.Observable
      let success := mkCIdent `SolarTV.Observable.success
      let nv ← `((∃ (call : $callT) (obs : $obsT), $valid call ∧ ¬ $post call obs) ∧
        (∃ (call : $callT) (obs : $obsT), $valid call ∧ $success obs = false ∧ ¬ $allowed call obs))
      let t ← elabTermAndSynthesize nv (some (mkSort .zero))
      let t ← instantiateMVars t
      isDefEq t (← getConstInfo s.nonvacuous).type
    catch _ => pure false
  unless ok do
    refuseProgram s!"{s.nonvacuous} does not state that {s.valid}, {s.post} and {s.allowed} are not vacuous"
  logInfo (Json.mkObj [("ok", true), ("program", programJson p)]).compress

syntax (name := recFinalCheck) "rec_final_check " str ppSpace str : command

@[command_elab recFinalCheck] def elabRecFinalCheck : CommandElab := fun stx => do
  match stx with
  | `(rec_final_check $c:str $f:str) =>
    match program c.getString f.getString with
    | .error r => throwError r.render
    | .ok p => checkProgram p
  | _ => throwUnsupportedSyntax

private unsafe def evalProgramUnsafe (n : Name) : CommandElabM Program := do
  match (← getEnv).evalConstCheck Program (← getOptions) ``Certify.Rec.Final.Program n with
  | .ok p => pure p
  | .error e => throwError e

@[implemented_by evalProgramUnsafe]
private opaque evalProgram (n : Name) : CommandElabM Program

syntax (name := recFinalCheckProgram) "rec_final_check_program " ident : command

@[command_elab recFinalCheckProgram] def elabRecFinalCheckProgram : CommandElab := fun stx => do
  match stx with
  | `(rec_final_check_program $p:ident) =>
    checkProgram (← evalProgram (← liftCoreM (realizeGlobalConstNoOverload p)))
  | _ => throwUnsupportedSyntax

end Certify.Rec.Final
