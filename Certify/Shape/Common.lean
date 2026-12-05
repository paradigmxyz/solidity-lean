import Lean
import Certify.Command
import Certify.Stages.Run
import Certify.Stages.Part
import Certify.Stages.AsmCert
import SolidCore.Refinement.Solar.AssembleGasLoop
import SolidCore.Refinement.Solar.AssembleCtxGas
import SolidCore.Refinement.Solar.AssembleCtxKnown
import Verify.Spec.Syntax
import Certify.Data.Documents

/-! # What the shape parts share

`#certify shape` and `#certify any_caller` (Certify/Shape/Part.lean, Certify/Shape/AnyCaller.lean)
read the run from its request: the export's namespace and stages (`stage_manifest`), the loop
checker's certificate or the checker with known contexts' (`asm_cert`, `readAsmCert`), whether there is a specification (`spec_export`) and the
succeeds witness, and from the environment the declarations the other parts' modules added (the
Lowering module's checks, the stage run proofs, the spec connection's trees and conditions, the
checker with contexts). Every declaration is a syntax quotation of fixed shape over that data,
elaborated where it is declared; identifiers carry no macro scopes, so a declaration's statement
is the term the driver's text elaborated to. A refusal is an error whose message is one JSON record
(`Certify.Stages.Failure`), recorded in the part's report with its class. -/

namespace Certify.Shape

open Lean Elab Command Meta Term Certify.Schema
open Certify.Stages (Failure refuse liftFailure evalIn programStages i num natList)

/-- Every identifier of `stx` without macro scopes: the declarations read as written, binders
included, as the driver's text did. -/
partial def unhyg : Syntax → Syntax
  | .ident info raw n pre => .ident info raw n.eraseMacroScopes pre
  | .node info k args => .node info k (args.map unhyg)
  | s => s

/-- Elaborates a command without hygiene and fails when it logs an error. -/
def elabDecl (c : Syntax) : CommandElabM Unit := do
  let before := (← get).messages.hasErrors
  let n := (← get).messages.toList.length
  elabCommand (unhyg c)
  if !before && (← get).messages.hasErrors then
    let msgs := (← get).messages.toList.drop n
    let why ← match msgs.find? (·.severity == .error) with
      | some m => m.data.toString
      | none => pure "the declaration logged an error"
    throwError "{why}"

/-- Elaborates commands in a namespace with opens, without hygiene. -/
def inNs (ns : Name) (opens : Array Ident) (k : PartM Unit) : PartM Unit := do
  elabCommand (← `(command|namespace $(mkIdent ns)))
  try
    unless opens.isEmpty do elabCommand (← `(command|open $opens*))
    k
  finally
    elabCommand (← `(command|end $(mkIdent ns)))

/-- A refusal of the part, recorded with its class before it fails the module. -/
def refusePart {α} (cls : String) (msg : String) : PartM α := do
  PartM.record { name := s!"{(← getEnv).mainModule}", status := .refused, why := some msg, failureClass := some cls }
  throwError "{(Failure.json { kind := cls, message := msg }).compress}"

/-- Records a declaration the part added: its statement and axioms. -/
def recordDecl (n : Name) : PartM Unit := do
  let some ci := (← getEnv).find? n
    | PartM.record { name := toString n, status := .failed, why := some "not declared", failureClass := some "missing" }
  let axs ← liftCoreM <| collectAxioms n
  let stmt ← liftTermElabM <| return toString (← Meta.ppExpr ci.type)
  let bad := axs.filter fun a => !Certify.Stages.allowedAxioms.contains a
  if bad.isEmpty then
    PartM.record { name := toString n, status := .checked, axioms := axs.map toString, statement := some stmt }
  else
    -- An error inside a proof (elaborated in a task of its own) leaves sorryAx: the proof failed.
    let cls := if bad.contains `sorryAx then "proof" else "axioms"
    let why := s!"axioms outside the allowed three: {bad}"
    PartM.record { name := toString n, status := .failed, axioms := axs.map toString, statement := some stmt, why := some why, failureClass := some cls }

/-- Elaborates one declaration of the part; a failure is recorded under its name with its class,
then fails the part. -/
def declare (n : Name) (cls : String) (cmd : Syntax) : PartM Unit := do
  try
    elabDecl cmd
  catch e =>
    PartM.record { name := toString n, status := .failed, why := some (← e.toMessageData.toString), failureClass := some cls }
    throw e

/-! ## The run -/

/-- The names a run's modules use. -/
structure Run where
  /-- The request's name (`counter_6ed83fe1`). -/
  name : String
  /-- The run's root namespace (`Certified.counter_6ed83fe1`, the request's module). -/
  root : Name
  /-- The export's namespace (the `stage_manifest`'s). -/
  gen : Name
  /-- The contract. -/
  contract : String
  /-- The stage proofs' namespace (`SolarTV.Milestone.<Name>`). -/
  proofs : Name
  /-- The Lowering module's namespace. -/
  low : Name
  /-- The spec connection's namespace (`<name>.SpecConnect`). -/
  sc : Name
  /-- The exported spec bundle (`<root>.gen.<C>.Spec.<C>`). -/
  bundle : Name
  deriving Inhabited

/-- The run the request describes. -/
def readRun : PartM Run := do
  let c ← read
  let some m ← PartM.document? Certify.Data.StageManifest "stage_manifest"
    | refusePart "input" "the request names no stage_manifest"
  let gen := m.ns.toName
  let root := c.req.module.toName
  let C := Name.mkSimple c.req.contract
  return { name := c.req.name, root, gen, contract := c.req.contract,
           proofs := Certify.Stages.proofNamespace c.req.name, low := root ++ `Lowering,
           sc := Name.mkSimple c.req.name ++ `SpecConnect,
           bundle := root ++ `gen ++ C ++ `Spec ++ C }

/-- The natural number a literal denotes. -/
partial def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity `OfNat.ofNat 3 then natLit? (e.getArg! 1) else none

/-- The fuel (the last argument) of a run `Layer.run o p call n`, possibly under `isSome`. -/
def runFuel? (e : Expr) : Option Nat := do
  let e := e.consumeMData
  let e := if e.isAppOfArity `Option.isSome 2 then e.getArg! 1 else e
  let args := e.getAppArgs
  if args.isEmpty then none else natLit? args.back!

/-- The fuels a run proof's statement states: `(run o p call n).isSome = true` gives `[n]`,
`run o p call n = run o q call m` gives `[n, m]`. -/
def fuelsOf (thm : Name) : PartM (List Nat) := do
  let some ci := (← getEnv).find? thm
    | refusePart "stages" s!"{thm} is not in the environment (import the stage proofs)"
  let r ← liftTermElabM <| forallTelescope ci.type fun _ body => do
    let body ← instantiateMVars body
    let some (_, l, r) := body.consumeMData.eq? | return none
    if r.isConstOf `Bool.true then return (runFuel? l).map ([·])
    match runFuel? l, runFuel? r with
    | some n, some m => return some [n, m]
    | _, _ => return none
  match r with
  | some fs => return fs
  | none => refusePart "stages" s!"{thm}: not a run of fixed fuel"

/-- How the backend reaches the final EVM IR: a chain of run equations (`Chain`) or a cut-point
composition (`<label>_certified`, with `<last>_ends_within`). -/
inductive Backend where
  | chain (mir : Name) (mirFuel : Nat) (mirPasses : Array (Name × Nat)) (sched : Name) (schedFuel : Nat)
      (passes : Array (Name × Nat))
  | cut (certified : Name) (endsWithin : Name)
  deriving Inhabited

/-- The backend of the run, its final EVM IR and that program's fuel. -/
structure StagesInfo where
  backend : Backend
  /-- The first lowered MIR's definition. -/
  first : Name
  /-- The final EVM IR's definition. -/
  last : Name
  /-- The final EVM IR's fuel. -/
  fuel : Nat
  deriving Inhabited

/-- The backend from the export's stages in the environment and the stage proofs' run lemmas. -/
def readStages (r : Run) : PartM StagesInfo := do
  let ps ← programStages r.gen
  let mut stages : Array Certify.Stages.Stage := #[]
  for s in ps do
    match s with
    | some s => stages := stages.push s
    | none => refusePart "input" "import every stage of the export"
  let some first := stages[0]? | refusePart "stages" "no stages in the environment"
  let some lastS := stages.back? | refusePart "stages" "no stages in the environment"
  let M := r.proofs
  let certified := M ++ Name.mkSimple (r.name ++ "_certified")
  let within := M ++ lastS.short.appendAfter "_ends_within"
  let env ← getEnv
  if env.contains certified && env.contains within then
    let fs ← fuelsOf within
    return { backend := .cut certified within, first := first.defn, last := lastS.defn, fuel := fs.getLast! }
  let fs0 ← fuelsOf (M ++ first.short.appendAfter "_ends")
  let mut mirPasses : Array (Name × Nat) := #[]
  let mut sched : Option (Name × Nat) := none
  let mut passes : Array (Name × Nat) := #[]
  for s in stages[1:] do
    let thm := M ++ s.short.appendAfter "_run"
    let fs ← fuelsOf thm
    let m := fs.getLast!
    match s.kind with
    | .mir => mirPasses := mirPasses.push (s.defn, m)
    | .sched => sched := some (s.defn, m)
    | _ =>
      if sched.isNone then refusePart "stages" "an EVM IR stage before the scheduled one"
      passes := passes.push (s.defn, m)
  let some (sd, sf) := sched | refusePart "stages" "no scheduled EVM IR stage"
  let fuel := match passes.back? with | some (_, k) => k | none => sf
  return { backend := .chain first.defn fs0.getLast! mirPasses sd sf passes, first := first.defn,
           last := lastS.defn, fuel }

/-- The chain as a `Certify.SpecToBytecode.Chain` term. -/
def chainTerm : Backend → CommandElabM Term
  | .chain mir n0 mps sd sf ps => do
    let mps ← mps.mapM fun (p, k) => `(($(i p), $(num k)))
    let ps ← ps.mapM fun (p, k) => `(($(i p), $(num k)))
    `(({ mir := $(i mir), mirFuel := $(num n0), mirPasses := [$mps,*], sched := $(i sd), schedFuel := $(num sf),
         passes := [$ps,*] } : Certify.SpecToBytecode.Chain))
  | .cut .. => throwError "a cut-point backend is not a chain"

/-- The run lemmas of the chain under the oracle `o`, as a `Chain.Runs` term. -/
def runsTerm (M : Name) (b : Backend) (o : Term) : CommandElabM Term := do
  let .chain mir _ mps sd _ ps := b | throwError "a cut-point backend is not a chain"
  let short (n : Name) := Name.mkSimple n.getString!
  let call := i `call
  let runOf (p : Name) : CommandElabM Term := `($(i (M ++ (short p).appendAfter "_run")) $o $call)
  let mirRuns ← mps.mapM fun (p, _) => runOf p
  let evmRuns ← ps.mapM fun (p, _) => runOf p
  let trivialT ← `(trivial)
  let tuple (xs : Array Term) : CommandElabM Term :=
    if xs.isEmpty then `(trivial) else `(⟨$(xs.push trivialT),*⟩)
  `(⟨$(i (M ++ (short mir).appendAfter "_ends")) $o, fun $call => $(← tuple mirRuns),
      $(i (M ++ (short sd).appendAfter "_run")) $o, fun $call => $(← tuple evmRuns)⟩)

/-- The backend in WP form under the bytecode's oracle, on the scope the conclusion asks for. -/
def backendTerm (b : Backend) (aux : Name) : CommandElabM Term := do
  match b with
  | .chain .. => `(Certify.SpecToBytecode.Chain.Runs.refines ($(i (aux ++ `runs)) SolidCore.Refinement.Shapes.oracle) _)
  | .cut certified _ => `(Certify.SpecToBytecode.refines_of_certified ($(i certified) SolidCore.Refinement.Shapes.oracle) _)

/-- Declares the chain and its run lemmas in `aux` (a namespace whose names are internal). -/
def declareChain (M : Name) (b : Backend) (aux : Name) : PartM Unit := do
  let .chain .. := b | return
  let o := i `o
  let chainT ← chainTerm b
  let runsT ← runsTerm M b o
  inNs aux #[] do
    declare (aux ++ `chain) "stages" (← `(command| def $(i `chain) : Certify.SpecToBytecode.Chain := $chainT))
    declare (aux ++ `runs) "stages" (← `(command| theorem $(i `runs) ($o : SolarTV.Machine.Oracle) :
        Certify.SpecToBytecode.Chain.Runs $(i (aux ++ `chain)) $o := $runsT))

/-! ## The assembly checker's certificate (`asm_cert`) -/

/-- The certificate with contexts and the known constants of the route `knownContexts`. -/
abbrev CtxKnownData := Certify.Stages.CtxCertData × List (List (Option Nat))

/-- Why the route `runContexts` is not composed with the shape: what its checker's soundness theorem
proves is weaker than the hypotheses of the statement it would discharge. -/
def runContextsWhy : String :=
  "asm_cert: the route runContexts (AssembleCtx.checkX) is not composed with the shape: its checker proves the bytecode's runs at the run's own gas below 2^256 (withinRun_of_checkX), under its own oracles, and no gas bound, so the statement's resources (gas_le: from the bound on, every valid call runs the bytecode to the source's result) have no theorem to discharge them"

/-- Why the route `boundedMemory` is not composed with the shape. -/
def boundedMemoryWhy : String :=
  "asm_cert: the route boundedMemory (AssembleCtxMem.checkXM) is not composed with the shape: it states no gas bound; its forward theorem (forward_of_checkXM) runs a call from that call's own gas (callGasM) under the per-call premise MemRuns, not from one bound for every valid call, and it has no theorem for the bytecode's runs below that gas, so neither the statement's resources at one gas bound (gas_le) nor its equivalence at every gas is discharged"

/-- The main `asm_cert` document of the request (Certify.Stages's reader): the checker's route
(`"L"` the loop checker `checkL`, `"K"` `checkK` with known constants, `"XK"` the checker with
contexts and known constants `AssembleCtxKnown.checkXK`, route `knownContexts`), the certificate, the
gas bound it gives and, for `"XK"`, its contexts and known constants. The routes `runContexts` and
`boundedMemory` are refused with why (`runContextsWhy`, `boundedMemoryWhy`); the other checkers'
routes (contexts, recursive) are not the shape's. -/
def readAsmCert : PartM (String × Certify.Stages.CertData × Option Nat × Option CtxKnownData) := do
  -- A run for every caller also names the checker with contexts' certificate (route contexts),
  -- which the statement reads its bound from; the shape's is the main one.
  -- Each document is read once, typed at its version (`PartM.asmCerts`), and stated from that value.
  let docs ← (← PartM.asmCerts).mapM fun (_, a) =>
    match a.toDoc with
    | .ok x => pure x
    | .error f => refusePart f.kind f.message
  let main := [Certify.Stages.AsmRoute.loop, .known, .knownContexts, .runContexts, .boundedMemory]
  let doc ← match docs.filter (fun d => main.contains d.route) with
    | #[d] => pure d
    | #[] => refusePart "input" "the request names no asm_cert of the loop checker (route loop, known or knownContexts)"
    | _ => refusePart "input" "the request names several asm_cert documents of the loop checker"
  let route ← match doc.route with
    | .loop => pure "L"
    | .known => pure "K"
    | .knownContexts => pure "XK"
    | .runContexts => refusePart "gas" runContextsWhy
    | .boundedMemory => refusePart "gas" boundedMemoryWhy
    | r => refusePart "input" s!"asm_cert: the loop checker's route is loop, known or knownContexts, not {repr r}"
  if doc.calls || doc.creates then refusePart "outside" "asm_cert: calls or creates are outside the loop checker's fragment"
  -- The route knownContexts: its certificate with contexts (the base without needs, types or
  -- creations, `AsmCertDoc.ctxCert`), every block checked and its known constants.
  let ctx? ← if route == "XK" then do
      let c ← match doc.ctxCert with
        | .ok c => pure c
        | .error f => refusePart f.kind f.message
      unless doc.skipped.isEmpty do
        refusePart "input" "asm_cert: the route knownContexts checks every block, so it skips none"
      let some kn := doc.cert.knowns | refusePart "input" "asm_cert: the route knownContexts has no knowns"
      pure (some (c, kn))
    else pure none
  return (route, doc.cert, doc.gasBound, ctx?)

/-! ## The negative controls -/

/-- The instructions of the bytecode: each instruction's offset and opcode. -/
partial def decode (code : Array Nat) (pc : Nat := 0) (acc : Array (Nat × Nat) := #[]) : Array (Nat × Nat) :=
  if h : pc < code.size then
    let op := code[pc]
    let n := if 0x60 ≤ op && op ≤ 0x7f then op - 0x5f else 0
    decode code (pc + 1 + n) (acc.push (pc, op))
  else acc

/-- The byte changes the checker must reject (the driver's negative controls): the first PUSH1
before a JUMP or JUMPI with its target moved by one, and the first SSTORE as a POP and as a
CREATE. -/
def mutants (code : Array Nat) : List (String × Nat × Nat) := Id.run do
  let ins := decode code
  let mut out : List (String × Nat × Nat) := []
  for k in [0:ins.size - 1] do
    let (pc, op) := ins[k]!
    let (_, nxt) := ins[k+1]!
    if op == 0x60 && (nxt == 0x56 || nxt == 0x57) then
      out := out ++ [("a jump target moved", pc + 1, (code[pc + 1]! + 1) % 256)]
      break
  for (pc, op) in ins do
    if op == 0x55 then
      out := out ++ [("an SSTORE dropped (as POP)", pc, 0x50),
        ("an opcode outside the fragment (CREATE) for an SSTORE", pc, 0xF0)]
      break
  return out


/-! ## Declarations every shape module has -/

/-- A term evaluated in the interpreter, at the type `type`. -/
unsafe def evalTermUnsafe (α) [Inhabited α] (type : Expr) (t : Term) : CommandElabM α :=
  liftTermElabM <| Term.evalTerm α type t

@[implemented_by evalTermUnsafe]
opaque evalTermAs (α) [Inhabited α] (type : Expr) (t : Term) : CommandElabM α

def natTy : Expr := mkConst ``Nat
def listTy (t : Expr) : Expr := mkApp (mkConst ``List [0]) t

/-- In namespace `ns`: `code`, the loop checker's `cert`, `maxs` (`kn`) and `check_ok`, `ends`,
`mutant` and `rejects`, and `gas_le` with the certificate's gas bound (the request's, when the
`asm_cert` names one at least the checker's); the backend chain in `aux`. On the route `"XK"`
(`knownContexts`, `ctx?` its contexts and known constants) the certificate is `cx` (an
`AssembleCtx.CtxCert`) with `kn`, `check_ok` and `rejects` are `AssembleCtxKnown.checkXK`'s and
`gas_le` bounds `gasBoundL cx.base N`, the bound `checkXK`'s forward theorem runs from. The bound
and the names declared. -/
def declareBase (ns aux : Name) (st : StagesInfo) (route : String) (cd : Certify.Stages.CertData)
    (gasDoc : Option Nat) (ctx? : Option CtxKnownData) (opens : Array Ident) : PartM (Nat × Array Name) := do
  let r ← readRun
  let X := r.gen
  let N := st.fuel
  let known := route == "K"
  let ctxKnown := route == "XK"
  let ctxD? : Option CtxKnownData ← if ctxKnown then
      match ctx? with
      | some d => pure (some d)
      | none => refusePart "input" "asm_cert: the route knownContexts without its contexts and known constants"
    else pure none
  let bytes : List Nat ← Certify.Stages.evalIn (List Nat) (X ++ `bytecode)
  -- The certificate the gas bound is the checker's of: the loop checker's, or the base of the
  -- certificate with contexts.
  let gasCert ← match ctxD? with
    | some (c, _) => do `((($(← Certify.Stages.ctxCertTerm c) : SolidCore.Refinement.Solar.AssembleCtx.CtxCert)).base)
    | none => Certify.Stages.certTerm cd
  let need : Nat ← evalTermAs Nat natTy
    (← `(SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $gasCert $(num N)))
  let K := gasDoc.getD need
  if K < need || K ≥ 2 ^ 64 then
    refusePart "gas" s!"asm_cert gas bound {K} is below the checker's {need} or not below 2^64"
  declareChain r.proofs st.backend aux
  let code := i `code
  let cert := i `cert
  let maxs := i `maxs
  let kn := i `kn
  let cx := i `cx
  let lastI := i st.last
  let Kt := num K
  let Nt := num N
  let ms := mutants bytes.toArray
  inNs ns opens do
    declare (ns ++ `code) "shape" (← `(command| def $code : ByteArray := ⟨($(i (X ++ `bytecode)).map UInt8.ofNat).toArray⟩))
    if let some (c, kd) := ctxD? then
      declare (ns ++ `cx) "certificate" (← `(command| def $cx : SolidCore.Refinement.Solar.AssembleCtx.CtxCert := $(← Certify.Stages.ctxCertTerm c)))
      declare (ns ++ `kn) "certificate" (← `(command| def $kn : List SolidCore.Refinement.Solar.AssembleLoop.Known := $(← Certify.Stages.knownTerm kd)))
      declare (ns ++ `check_ok) "certificate" (← `(command|
        theorem $(i `check_ok) : SolidCore.Refinement.Solar.AssembleCtxKnown.checkXK $lastI $code $cx $kn = true := by
          decide +kernel))
    else
      declare (ns ++ `cert) "certificate" (← `(command| def $cert : SolidCore.Refinement.Solar.Assemble.Cert := $(← Certify.Stages.certTerm cd)))
      declare (ns ++ `maxs) "certificate" (← `(command| def $maxs : List Nat := $(← natList cd.maxs)))
      if known then
        declare (ns ++ `kn) "certificate" (← `(command| def $kn : List SolidCore.Refinement.Solar.AssembleLoop.Known := $(← Certify.Stages.knownTerm (cd.knowns.getD []))))
        declare (ns ++ `check_ok) "certificate" (← `(command|
          theorem $(i `check_ok) : SolidCore.Refinement.Solar.AssembleLoop.checkK $lastI $code $cert $maxs $kn = true := by
            decide +kernel))
      else
        declare (ns ++ `check_ok) "certificate" (← `(command|
          theorem $(i `check_ok) : SolidCore.Refinement.Solar.AssembleLoop.checkL $lastI $code $cert $maxs = true :=
            SolidCore.Refinement.Solar.AssembleLoop.checkL_of_checkLS (by decide +kernel)))
    let endsPf ← match st.backend with
      | .chain .. => `(Certify.SpecToBytecode.Chain.Runs.final_ends ($(i (aux ++ `runs)) SolidCore.Refinement.Shapes.oracle) call)
      | .cut _ within => `($(i within) SolidCore.Refinement.Shapes.oracle call trivial)
    declare (ns ++ `ends) "stages" (← `(command|
      theorem $(i `ends) (call : Call) : (EVM.Program.run SolidCore.Refinement.Shapes.oracle $lastI call $Nt).isSome = true := $endsPf))
    let ii := i `i
    let bb := i `b
    declare (ns ++ `mutant) "shape" (← `(command|
      def $(i `mutant) ($ii $bb : Nat) : ByteArray := ⟨(($(i (X ++ `bytecode)).set $ii $bb).map UInt8.ofNat).toArray⟩))
    unless ms.isEmpty do
      let pairs ← ms.toArray.mapM fun (_, k, v) => `(($(num k), $(num v)))
      let chk ← if ctxKnown then `(!SolidCore.Refinement.Solar.AssembleCtxKnown.checkXK $lastI ($(i `mutant) $ii $bb) $cx $kn)
        else if known then `(!SolidCore.Refinement.Solar.AssembleLoop.checkK $lastI ($(i `mutant) $ii $bb) $cert $maxs $kn)
        else `(!SolidCore.Refinement.Solar.AssembleLoop.checkL $lastI ($(i `mutant) $ii $bb) $cert $maxs)
      declare (ns ++ `rejects) "negative" (← `(command|
        theorem $(i `rejects) : [$pairs,*].all fun ($ii, $bb) => $chk := by
          decide +kernel))
    let gasOf ← if ctxKnown then `(($cx).base) else `($cert)
    declare (ns ++ `gas_le) "gas" (← `(command|
      theorem $(i `gas_le) : SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $gasOf $Nt ≤ $Kt := by decide +kernel))
  let certNames := if ctxKnown then #[`cx, `kn] else #[`cert, `maxs] ++ (if known then #[`kn] else #[])
  let names := #[`code] ++ certNames ++ #[`check_ok, `ends, `mutant]
    ++ (if ms.isEmpty then #[] else #[`rejects]) ++ #[`gas_le]
  return (K, names)

end Certify.Shape
