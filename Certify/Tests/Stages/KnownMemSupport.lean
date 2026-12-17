import Certify.Stages.Command

/-! # Commands for the assembly half of the routes with known contexts

`certify_known_assembly G p in N from doc (abi req)?` and
`certify_mem_assembly G p in N from doc (abi req)? (premise P)?` run the routes `knownContexts` and
`boundedMemory` on the final EVM IR `G.p` alone (`knownAssembly`, `memAssembly`: what
`certify_execution` runs before it composes the stages read backwards), for programs whose stage
proofs are not committed; `fuel n` is the fuel the `knownContexts` certificate's gas bound is bound
at (`knownGas`, which `knownAssembly` runs), and `certify_known_assembly` refuses without it. The companion's candidate calls are the ABI calls of the request `req`, or of
`doc` when it is a request (`ExecInputs.read`, as `certify_execution` reads them: the document is
read once), then `nvCalls`. -/

namespace Certify.Tests.Stages.KnownMem

open Lean Elab Command Certify.Stages

/-- The certificate of `doc`, for the stage `p` of the export `gen` and its bytecode
(`exportAsmTarget`), and the candidates' ABI calls: `abi`'s request when given, else `doc`'s own, from
the one snapshot `ExecInputs.read` takes of `doc`. -/
def inputsOf (gen p : Name) (doc : String) (req? : Option String) :
    CommandElabM (AsmCertDoc × List (Nat × List Nat)) := do
  let inp ← liftFailure (← ExecInputs.read doc (← exportAsmTarget gen (gen ++ p)))
  match req? with
  | some r => return (inp.doc, ← requestCalls r)
  | none => return (inp.doc, inp.calls)

syntax (name := certifyKnownAssembly) "certify_known_assembly " ident ident " in " ident " from " str
  (&" abi " str)? (&" fuel " num)? : command

@[command_elab certifyKnownAssembly] def elabKnownAssembly : CommandElab := fun stx => do
  let `(certify_known_assembly $gen $p in $ns from $doc $[abi $req?]? $[fuel $fuel?]?) := stx | throwUnsupportedSyntax
  let (d, cands) ← inputsOf gen.getId p.getId doc.getString (req?.map (·.getString))
  unless d.route == .knownContexts do refuse { kind := "input", message := "asm_cert: not the route knownContexts" }
  -- The gas bound is bound at the fuel (`knownGas`, which `knownAssembly` ends with, as
  -- `certify_execution` runs it at the final EVM IR's fixed fuel): no fuel, no run of the route.
  let some f := fuel?
    | refuse { kind := "input", message := "asm_cert: the route knownContexts binds its gas bound at a fuel, and certify_known_assembly has no fuel n" }
  knownAssembly gen.getId ns.getId (gen.getId ++ p.getId) d cands f.getNat

syntax (name := certifyMemAssembly) "certify_mem_assembly " ident ident " in " ident " from " str
  (&" abi " str)? (&" premise " ident)? : command

@[command_elab certifyMemAssembly] def elabMemAssembly : CommandElab := fun stx => do
  let `(certify_mem_assembly $gen $p in $ns from $doc $[abi $req?]? $[premise $prem?]?) := stx | throwUnsupportedSyntax
  let (d, cands) ← inputsOf gen.getId p.getId doc.getString (req?.map (·.getString))
  unless d.route == .boundedMemory do refuse { kind := "input", message := "asm_cert: not the route boundedMemory" }
  memAssembly gen.getId ns.getId (gen.getId ++ p.getId) d cands (prem?.map (·.getId))

/-- An `asm_cert` body as a document of version 2.6. -/
def text26 (body : Json) : String :=
  "{\n  \"schema\": " ++ Certify.Schema.quoteJson Certify.Schema.schemaId ++
    ",\n  \"version\": \"2.6\",\n  \"kind\": \"asm_cert\",\n  \"body\": " ++
    Certify.Schema.canonical body 1 ++ "\n}\n"

/-- Writes at `dst` the `asm_cert` fixture `src`, decoded once at its version into its typed value,
restated for the stage `stage` with the digest `stageSha` and for the bytecode `bytecode` (its
SHA-256), at version 2.6: a solar certificate retargeted at a program built in a test, whose export's
`Manifest` names that stage and bytecode, so that the certificate is bound to it
(`exportAsmTarget`). -/
def retarget (src dst : System.FilePath) (stage stageSha : String) (bytecode : List Nat) : IO Unit := do
  let j ← IO.ofExcept (Certify.Schema.parseDocument (← IO.FS.readFile src))
  let a ← IO.ofExcept (Certify.Schema.openAsmCert j)
  let a := { a with stage, stage_sha256 := stageSha,
                    bytecode_sha256 := Certify.Sha256.hexDigest ⟨bytecode.toArray.map UInt8.ofNat⟩ }
  if let some d := dst.parent then IO.FS.createDirAll d
  IO.FS.writeFile dst (text26 (toJson a))

/-- `certify_axioms n`: fails unless `n` is declared and its axioms are among propext,
Classical.choice and Quot.sound (`Certify.Stages.checkAxioms`). -/
syntax (name := certifyAxioms) "certify_axioms " ident : command

@[command_elab certifyAxioms] def elabAxioms : CommandElab := fun stx => do
  let `(certify_axioms $n) := stx | throwUnsupportedSyntax
  unless (← getEnv).contains n.getId do throwError "{n.getId} is not declared"
  checkAxioms n.getId

end Certify.Tests.Stages.KnownMem
