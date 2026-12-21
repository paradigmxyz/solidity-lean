import Lean
import Certify.Stages.Basic
import Certify.Stages.Infer
import Certify.Stages.Ctx
import Certify.Stages.AsmCert
import Certify.Stages.RecExec
import Certify.Stages.Ends
import Certify.Data.Documents
import Certify.Stages.MemRoute
import W1Proofs.Tactic
import W1Proofs.Items
import W1Proofs.WalkAt
import SolidCore.Refinement.Solar.AssembleCheckFast
import SolidCore.Refinement.Solar.AssembleCutCheckFast
import SolidCore.Refinement.Solar.AssembleKnown
import SolidCore.Refinement.Solar.AssembleGasLoop
import SolidCore.Refinement.Solar.AssembleCtxGas
import SolidCore.Refinement.Solar.AssembleCtxCall
import SolidCore.Refinement.Solar.EndToEnd
import SolidCore.Refinement.Solar.RunOracle
import SolidCore.Refinement.Solar.AssembleFast

import Certify.Stages.Run
import Certify.Stages.Assembly

/-! # The stage commands

Each command adds the declarations of one module of a contract's backend proof, from the
exported stages in the environment (the namespace `-Zlean-stages-namespace` gave them and its
`Manifest.stages`): a generated module is its imports and one command. The data each needs (the
programs' block and call-site counts, the bytecode's layout, the checkers' certificates) is
computed here, in the interpreter, from the stage definitions themselves; the declarations are
syntax quotations of fixed shape over that data, and every claim they make is checked by the
kernel as before.

* `certify_stage_run G s in N`: in namespace `N`, the run proof of stage `s` of the export `G`:
  for the first lowered MIR `s_ends` (it ends within its fuel on every call), for every later
  stage `s_run` (it ends as the stage before it does). Closed by `certify_stage`.
* `certify_stages G as L in N`: the stages from the run proofs and their composition from the
  first lowered MIR to the final EVM IR, `L_mir_to_evmir`, through WP refinement
  (`SolarTV.WP.mir_to_evmir_refines`); the statement is today's.
* `certify_assembly G in N`: the final EVM IR against the bytecode by the assembly walk.
* `certify_loop_checker G p code c`: in the current namespace, `cert`, `maxs` (and `kn`) and
  `check_ok` of the loop checker for program `G.p` on the code `c`, which must be the export's
  bytecode `G.bytecode` (`code_bytes`, kernel-checked), the bytes the certificate is bound to.
* `certify_execution G as L in N`: the bytecode runs as the first lowered MIR, through the
  stages read backwards (cut-point stages) and the loop checker.
* `certify_ctxgas G p (skip := [..])`: the checker with contexts and gas, in `G.CtxGas`.

A refusal is an error whose message is one JSON record (`{"ok": false, "kind", "block",
"message"}`). -/

namespace Certify.Stages

open Lean Elab Command Meta Term

/-! ## `certify_loop_checker` -/

/-- The certificate route and data of the loop checker for program `p` of the export on code. -/
def loopCert (p : Name) (codeBytes : List Nat) (dyn : Bool := false) :
    CommandElabM (String × CertData) := do
  let prog ← evalIn SolarTV.EVM.Program.Program p
  if let some (b, t) := outside prog dyn then
    refuse { kind := "outside", block := some b, message := s!"the final EVM IR is outside the loop checker's fragment: block {b}: {repr t}" }
  if dyn then return ("C", ← liftFailure (infer prog codeBytes.toArray true))
  liftFailure (inferRoute prog codeBytes.toArray)

syntax (name := certifyLoopChecker) "certify_loop_checker " ident ident &" code " ident (&" from " str)? : command

@[command_elab certifyLoopChecker] def elabLoopChecker : CommandElab := fun stx => do
  let `(certify_loop_checker $gen $p code $code $[from $doc?]?) := stx | throwUnsupportedSyntax
  let gen := gen.getId
  let pn := gen ++ p.getId
  -- The certificate and the bytes the checker is stated over: with a document, the bytes
  -- `exportAsmTargetCode` validated against the export's Manifest, whose digest the certificate
  -- names; without one, the bytes the inference reads.
  let (route, c, bytes) ← match doc? with
    | some doc =>
      -- The driver's certificate (an asm_cert document): the pipeline's input, for the stage
      -- `p` of the export and its bytecode (`exportAsmTargetCode`).
      let (t, bytes) ← exportAsmTargetCode gen pn
      let d ← liftFailure (← readAsmCert doc.getString t)
      match d.route with
      | .loop => pure ("L", d.cert, bytes)
      | .known => pure ("K", d.cert, bytes)
      | _ => refuse { kind := "input", message := "asm_cert: the loop checker takes the route loop or known" }
    | none =>
      -- No document: the certificate the Lean port of the inference gives (a cross-check of the
      -- driver's; the kernel checks either the same way).
      let bytes ← evalIn (List Nat) (gen ++ `bytecode)
      let (route, c) ← loopCert pn bytes
      pure (route, c, bytes)
  -- The code `check_ok` is stated over is the caller's constant: it must be those bytes, else it is
  -- refused with the class `asm_target`, and the kernel checks that it is (`code_bytes`).
  let codeN ← liftCoreM (realizeGlobalConstNoOverloadWithInfo code)
  let given ← evalIn ByteArray codeN
  unless given.toList.map (·.toNat) == bytes do
    refuse { kind := asmTargetKind, message := s!"{asmTargetKind}: the code {codeN} the loop checker is stated over is not the export's bytecode {gen ++ `bytecode}, the bytes its certificate is checked for" }
  let cert := i `cert
  let maxs := i `maxs
  let mut cmds : Array Command := #[]
  -- code_bytes : code = ⟨(G.bytecode.map UInt8.ofNat).toArray⟩
  cmds := cmds.push (← `(command|
    theorem $(i `code_bytes) : $code = ⟨($(i (gen ++ `bytecode)).map UInt8.ofNat).toArray⟩ := by
      decide +kernel))
  cmds := cmds.push (← `(command|def $cert : SolidCore.Refinement.Solar.Assemble.Cert := $(← certTerm c)))
  cmds := cmds.push (← `(command|def $maxs : List Nat := $(← natList c.maxs)))
  if route == "K" then
    let kn := i `kn
    cmds := cmds.push (← `(command|def $kn : List SolidCore.Refinement.Solar.AssembleLoop.Known := $(← knownTerm (c.knowns.getD []))))
    cmds := cmds.push (← `(command|
      theorem $(i `check_ok) : SolidCore.Refinement.Solar.AssembleLoop.checkK $(i pn) $code $cert $maxs $kn = true := by
        decide +kernel))
  else
    cmds := cmds.push (← `(command|
      theorem $(i `check_ok) : SolidCore.Refinement.Solar.AssembleLoop.checkL $(i pn) $code $cert $maxs = true :=
        SolidCore.Refinement.Solar.AssembleLoop.checkL_of_checkLS (by decide +kernel)))
  for c in cmds do elabCommand c

/-- An EVM IR instruction as the term its exported text elaborates from: a declaration that
restates a program elaborates it where it is declared, as the driver's text did. -/
def instrTerm : SolarTV.EVM.Program.Instr → CommandElabM Term
  | .op (.stack op) => do
    let o : Term ← match op with
      | .push v => `(SolarTV.EVM.Op.push $(num v.toNat))
      | .dup j => `(SolarTV.EVM.Op.dup $(num j.val))
      | .swap j => `(SolarTV.EVM.Op.swap $(num j.val))
      | .exchange a b => `(SolarTV.EVM.Op.exchange $(num a.val) $(num b.val))
      | op => pure (i (`SolarTV.EVM.Op ++ Name.mkSimple ((opName op).getD "pop")))
    `(SolarTV.EVM.Program.Instr.op (SolarTV.EVM.Memory.Op.stack $o))
  | .op m => do
    let n := match m with
      | .load => "load" | .store => "store" | .storeByte => "storeByte" | .size => "size"
      | .copy => "copy" | .hash => "hash" | .stack _ => "load"
    `(SolarTV.EVM.Program.Instr.op $(i (`SolarTV.EVM.Memory.Op ++ Name.mkSimple n)))
  | .effect e a => do
    let et : Term ← match e with
      | .log k => `(SolarTV.Machine.Effect.log $(num k))
      | .env nm => `(SolarTV.Machine.Effect.env $(Syntax.mkStrLit nm))
      | .call k =>
        let kn := match k with
          | .call => "call" | .callcode => "callcode" | .delegatecall => "delegatecall" | .staticcall => "staticcall"
        `(SolarTV.Machine.Effect.call $(i (`SolarTV.Machine.CallKind ++ Name.mkSimple kn)))
      | .immutable id bytes rd => do
        let r : Term ← match rd with
          | .word => `(SolarTV.Machine.ImmutableRead.word)
          | .signExtend w => `(SolarTV.Machine.ImmutableRead.signExtend $(num w.toNat))
          | .shiftLeft w => `(SolarTV.Machine.ImmutableRead.shiftLeft $(num w.toNat))
        `(SolarTV.Machine.Effect.immutable $(num id) $(num bytes) $r)
      | e => pure (i (`SolarTV.Machine.Effect ++ Name.mkSimple ((effectName e).getD "gas")))
    `(SolarTV.EVM.Program.Instr.effect $et $(num a))
  | .jump t => `(SolarTV.EVM.Program.Instr.jump $(num t))
  | .jumpi t => `(SolarTV.EVM.Program.Instr.jumpi $(num t))
  | .pushLabel t => `(SolarTV.EVM.Program.Instr.pushLabel $(num t))
  | .jumpDyn => `(SolarTV.EVM.Program.Instr.jumpDyn)
  | .jumpiDyn => `(SolarTV.EVM.Program.Instr.jumpiDyn)
  | .jumpTable ts => do `(SolarTV.EVM.Program.Instr.jumpTable $(← natList ts))
  | .stop => `(SolarTV.EVM.Program.Instr.stop)
  | .ret => `(SolarTV.EVM.Program.Instr.ret)
  | .revert => `(SolarTV.EVM.Program.Instr.revert)
  | .invalid => `(SolarTV.EVM.Program.Instr.invalid)

/-! ## `certify_ctxgas` -/

syntax (name := certifyCtxGas) "certify_ctxgas " ident ident (" in " ident)? (ppSpace certify_opt)* (&" from " str)? : command

/-- `certify_ctxgas`'s declarations for the program `p` of the export `gen`, in namespace `ns?` (else
`gen.CtxGas`), on the driver's certificate `doc?` (an `asm_cert` of the route contexts, read once by
the caller), or without one the Lean port of the inference with the options `o`. -/
def ctxGasOf (gen p : Name) (ns? : Option Name) (o : Opts) (doc? : Option AsmCertDoc) :
    CommandElabM Unit := do
  let pn := gen ++ p
  let prog ← evalIn SolarTV.EVM.Program.Program pn
  let bytes ← evalIn (List Nat) (gen ++ `bytecode)
  -- The driver's certificate (an asm_cert document of the route contexts, its skipped blocks F), or
  -- without one the Lean port of the inference.
  let (F, c) ← match doc? with
    | some d =>
      pure (d.skipped.mergeSort (· ≤ ·), ← liftFailure d.ctxCert)
    | none =>
      let F := o.skip.mergeSort (· ≤ ·)
      pure (F, ← liftFailure (ctxGas prog bytes.toArray F))
  -- The guarded program: the final EVM IR's blocks as syntax, each of F a jump to itself.
  let blocksT ← (prog.blocks.toArray.zipIdx).mapM fun (b, k) => do
    if F.contains k then
      let j : Term ← `(SolarTV.EVM.Program.Instr.jump $(num k))
      `([$j])
    else
      let xs ← b.toArray.mapM instrTerm
      `([$xs,*])
  let guardedT : Term ← `(({ blocks := [$blocksT,*] } : SolarTV.EVM.Program.Program))
  let ns := match ns? with | some n => n | none => gen ++ `CtxGas
  let bytesI := i `bytes
  let codeI := i `code
  let progI := i `prog
  let FI := i `F
  let cx := i `cx
  let cmds : Array Command := #[
    ← `(command|abbrev $bytesI : List Nat := $(i (gen ++ `bytecode))),
    ← `(command|def $codeI : ByteArray := ⟨(($bytesI).map UInt8.ofNat).toArray⟩),
    ← `(command|abbrev $progI : SolidCore.Refinement.Solar.Assemble.Program := $(i pn)),
    ← `(command|def $FI : List Nat := $(← natList F)),
    ← `(command|def $cx : SolidCore.Refinement.Solar.AssembleCtx.CtxCert := $(← ctxCertTerm c)),
    ← `(command|
      theorem $(i `check_ok) :
          SolidCore.Refinement.Solar.AssembleCtxGas.checkXL $FI (SolidCore.Refinement.Solar.AssembleCtx.norm $progI) $codeI $cx = true :=
        SolidCore.Refinement.Solar.AssembleCtxGas.checkXL_of_checkXLS (by decide +kernel))]
  inNamespace ns #[i `SolidCore.Refinement.Solar, i `SolidCore.Refinement.Solar.AssembleCtx] cmds
  let gname := ns ++ `guarded
  inNamespace ns #[] #[← `(command| def $(i `guarded) : SolarTV.EVM.Program.Program := $guardedT)]
  inNamespace ns #[i `SolidCore.Refinement.Solar, i `SolidCore.Refinement.Solar.AssembleCtx] #[
    ← `(command|theorem $(i `guarded_eq) :
        SolidCore.Refinement.Solar.AssembleCtxGas.guard $FI (SolidCore.Refinement.Solar.AssembleCtx.norm $progI) = $(i gname) := rfl)]
  checkAxioms (ns ++ `check_ok)

@[command_elab certifyCtxGas] def elabCtxGas : CommandElab := fun stx => do
  let `(certify_ctxgas $gen $p $[in $ns?]? $opts* $[from $doc?]?) := stx | throwUnsupportedSyntax
  -- The document at the path is read once (`readAsmCert`), for the stage `p` of the export and
  -- its bytecode (`exportAsmTarget`).
  let doc? ← match doc? with
    | some doc => pure (some (← liftFailure (← readAsmCert doc.getString (← exportAsmTarget gen.getId (gen.getId ++ p.getId)))))
    | none => pure none
  ctxGasOf gen.getId p.getId (ns?.map (·.getId)) (parseOpts opts) doc?

/-! ## `certify_execution` -/

syntax (name := certifyExecution) "certify_execution " ident " as " ident " in " ident (&" stages " ident)? (&" from " str)?
  (&" premise " ident)? : command

/-- The oracle the execution route's non-vacuity companions run their call under: EthLib's caller
and hash, and EthLib's environment reads. -/
def nvOracle : SolarTV.Machine.Oracle :=
  SolidCore.Refinement.Solar.Assemble.ethOracle
    (SolidCore.Refinement.Solar.Assemble.envOracle SolidCore.Refinement.Solar.RunOracle.anyOracle)

/-- The blocks SolarTV's run of `call` through `p` enters, the number of blocks it takes to end,
and whether it ends with a success, when it ends within `fuel` blocks. -/
def endPath (p : SolarTV.EVM.Program.Program) (call : SolarTV.Call) (fuel : Nat) :
    Option (List Nat × Nat × Bool) :=
  go fuel (0, [], SolarTV.Machine.State.initial call) [] 1
where
  go : Nat → Nat × SolarTV.EVM.Stack × SolarTV.Machine.State → List Nat → Nat →
      Option (List Nat × Nat × Bool)
    | 0, _, _, _ => none
    | k + 1, x, seen, n =>
      match SolarTV.EVM.Program.block nvOracle call p x with
      | some (.inl r) => some (x.1 :: seen, n, (SolarTV.Machine.observe call r.2 r.1).success)
      | some (.inr y) => go k y (x.1 :: seen) (n + 1)
      | none => none

/-- The calls a non-vacuity companion of the execution route tries after the ABI's (`abiCalls`),
in order: with value and no data, then without value, without data and with a zero selector. On
a contract without payable functions or a fallback each reverts in the dispatcher's first blocks,
so they rarely give a companion; they are kept for code without an ABI. -/
def nvCalls : List (Nat × List Nat) := [(1, []), (0, []), (0, [0, 0, 0, 0])]

/-- The calls of an `interface`'s external functions a non-vacuity companion tries first: each
function's selector on zero head words and no value, `view` and `pure` functions first, then
`nonpayable`, then `payable`, each group in the interface's order. A dynamic parameter's head
word is its offset, so zero words decode it as empty. -/
def abiCalls (iface : Certify.Data.Doc.Interface) : List (Nat × List Nat) :=
  let rank (f : Certify.Data.Doc.Function) : Nat :=
    if f.mutability == "view" || f.mutability == "pure" then 0
    else if f.mutability == "payable" then 2 else 1
  let fs := iface.functions.toList
  let ordered := [0, 1, 2].flatMap fun r => fs.filter (rank · == r)
  ordered.map fun f =>
    let words := f.inputs.foldl (fun n q => n + (q.words.map (·.size)).getD 1) 0
    let sel := [f.selector / 2 ^ 24 % 256, f.selector / 2 ^ 16 % 256, f.selector / 2 ^ 8 % 256, f.selector % 256]
    (0, sel ++ List.replicate (32 * words) 0)

/-- The ABI calls of a request already decoded (`req`, its references relative to `dir`): its
`interface` document, read once after its SHA-256 and form are checked (`abiCalls`); a request
without an `interface` gives none. The request itself is not read again. -/
def callsOfRequest (req : Certify.Schema.CertifyRequest) (dir : System.FilePath) :
    IO (List (Nat × List Nat)) := do
  let some iface ← Certify.Data.Doc.read? Certify.Data.Doc.Interface req dir "interface" | return []
  return abiCalls iface

/-- **What the execution routes with contexts read of their request**, one snapshot of it: the
request's main `asm_cert`, typed (`asmCertOfRequest`), and the calls of its `interface`
(`callsOfRequest`), which certificate selection and the non-vacuity companion's candidates
(`nvCandidates`) both take from here. -/
structure ExecInputs where
  doc : AsmCertDoc
  calls : List (Nat × List Nat)

/-- The snapshot of a request already decoded (`req`, its references relative to `dir`): its
`asm_cert` and `interface` documents, each read once, the certificate bound to the stage and bytecode
`target?`, or else to the request's (`asmCertOfRequest`); the request is not read again. -/
def ExecInputs.ofRequest (req : Certify.Schema.CertifyRequest) (dir : System.FilePath)
    (target? : Option AsmTarget := none) : IO (Except Failure ExecInputs) := do
  match ← asmCertOfRequest req dir target? with
  | .error f => return .error f
  | .ok doc => return .ok { doc, calls := ← callsOfRequest req dir }

/-- The snapshot of the document at `path`, which is read once (`readAsmSource`): a request's
(`ExecInputs.ofRequest`), or a bare `asm_cert` with no ABI calls; either certificate for the stage and
bytecode `target` (`AsmCertJ.toDocFor`). -/
def ExecInputs.read (path : System.FilePath) (target : AsmTarget) : IO (Except Failure ExecInputs) := do
  match ← readAsmSource path with
  | .error f => return .error f
  | .ok (.request req dir) => ExecInputs.ofRequest req dir (some target)
  | .ok (.bare d) => return (d.toDocFor target).map fun doc => { doc, calls := [] }

/-- The ABI calls of the document at `path`, read once (`readAsmSource`): a request's
(`callsOfRequest`); a bare document gives none. -/
def requestCalls (path : System.FilePath) : IO (List (Nat × List Nat)) := do
  match ← readAsmSource path with
  | .ok (.request req dir) => callsOfRequest req dir
  | .ok (.bare _) => return []
  | .error f => throw <| IO.userError f.message

/-- The block budget of a non-vacuity companion's call. -/
def nvFuel : Nat := 256

/-- The calls every execution route's non-vacuity companion tries, in order: `cands` (the request's
ABI calls, `abiCalls`: zero head words, no value, `view` and `pure` first, then `nonpayable`, then
`payable`), then `nvCalls`. The routes `runContexts`, `knownContexts` and `boundedMemory` all
search this one list; each keeps the first call its own conditions hold of. -/
def nvCandidates (cands : List (Nat × List Nat)) : List (Nat × List Nat) := cands ++ nvCalls

/-- The call a candidate names: its value and calldata, with empty storage. -/
def candCall (v : Nat) (data : List Nat) : SolarTV.Call :=
  { calldata := ⟨(data.map UInt8.ofNat).toArray⟩, callvalue := v, storage := [] }

/-- The refusal of an execution route none of whose candidate calls (`nvCandidates`) meets the
route's conditions (`what`): its statements would have no non-vacuity companion. -/
def noCandidate (route what : String) : Failure :=
  { kind := "vacuity", message := s!"asm_cert: the route {route}: no candidate call (the ABI's functions on zero words, then with value, without data and with a zero selector) {what}, so its statements have no non-vacuity companion" }

/-- A concrete call on which the bytecode's run ends with a success, for the non-vacuity
companions of the execution route: the first of `nvCandidates cands` whose SolarTV run of `p`
ends with a success within `nvFuel` blocks and whose entered blocks the checker with contexts and
gas (`AssembleCtxGas.checkXL`, every other block skipped) has a certificate for: the call's value
and data, the skipped blocks, the certificate and the number of blocks. -/
def nvCall (p : SolarTV.EVM.Program.Program) (code : Array Nat) (cands : List (Nat × List Nat)) :
    Option (Nat × List Nat × List Nat × CtxCertData × Nat) :=
  (nvCandidates cands).findSome? fun (v, data) => do
    let call := candCall v data
    let (seen, n, ok) ← endPath p call nvFuel
    guard ok
    let F := (List.range p.blocks.length).filter (!seen.contains ·)
    let c ← (ctxGas p code F).toOption
    pure (v, data, F, c, n)

/-- The execution route with contexts (`runContexts`): the bytecode runs as the first lowered MIR
by the checker with contexts, `AssembleCtx.checkX`, on the driver's certificate (one check per
block and calling context, memory at any offset, every gas below `2 ^ 256`, no gas bound),
composed with the stages read backwards (`<label>_certified_back` of `stagesNs`): the statements of
`checkC`'s branch of `certify_execution`, by `withinRun_of_checkX` and `withinRun_mir_of_checkX`.
For a final EVM IR whose internal functions are called at several stack heights, so that no one
entry height per block (`checkL`, `checkC`) covers every return. Code with calls takes `certify_ctx`
(`checkXB`); every block is checked.

The per-run statements (`assembly`, `<label>_bytecode_run`) say nothing of a call whose bytecode
run does not end, and `Within` also holds of a run that fails and changes nothing, so each has a
non-vacuity companion (`assembly_nonvacuous`, `<label>_bytecode_run_nonvacuous`): a gas below
`2 ^ 256` and a concrete call (`nvCall` on `cands`, the request's ABI calls) on which the exact
bytecode's run ends with a success (`nv_runs`, by `AssembleCtxGas.forward_of_checkXL` on the blocks
the call enters, and `nv_success`), and the program's own run of that call, which gives the same
result. A program on which no such call succeeds is refused (kind `vacuity`). -/
def ctxAssembly (gen N lastDefn : Name) (d : AsmCertDoc) (cands : List (Nat × List Nat)) :
    CommandElabM Unit := do
  let c ← liftFailure d.ctxCert
  if c.calls then
    refuse { kind := "outside", message := "asm_cert: the route runContexts is for code without calls (AssembleCtx.checkX); code with calls takes certify_ctx" }
  unless d.skipped.isEmpty do
    refuse { kind := "input", message := "asm_cert: the route runContexts checks every block, so it skips none" }
  let prog ← evalIn SolarTV.EVM.Program.Program lastDefn
  let bytes ← evalIn (List Nat) (gen ++ `bytecode)
  let some (v, data, F, cg, n) := nvCall prog bytes.toArray cands
    | refuse (noCandidate "runContexts" s!"succeeds within {nvFuel} blocks on blocks the checker with contexts and gas covers")
  let code := i `code
  let cx := i `cx
  let checkOk := i `check_ok
  let p := i lastDefn
  let scope := i `scope
  let nvCallI := i `nv_call
  let nvF := i `nv_F
  let nvCx := i `nv_cx
  let nvCheck := i `nv_check
  let nvEnds := i `nv_ends
  let nvResult := i `nv_result
  let nvGas := i `nv_gas
  let nvRuns := i `nv_runs
  let nvSuccess := i `nv_success
  let nT := num n
  let iterT : Term ← `(SolarTV.Machine.iterate
      (SolarTV.EVM.Program.block Certify.Stages.nvOracle $nvCallI
        (SolidCore.Refinement.Solar.AssembleCtxGas.guard $nvF $p)) $nT
      (0, [], SolarTV.Machine.State.initial $nvCallI))
  let cmds : Array Command := #[
    ← `(command| def $code : ByteArray := ⟨($(i (gen ++ `bytecode)).map UInt8.ofNat).toArray⟩),
    ← `(command| def $cx : SolidCore.Refinement.Solar.AssembleCtx.CtxCert := $(← ctxCertTerm c)),
    ← `(command|
      theorem $checkOk : SolidCore.Refinement.Solar.AssembleCtx.checkX $p $code $cx = true := by
        decide +kernel),
    ← `(command| theorem $(i `assembly) ($scope : SolarTV.Call → Prop) :
        SolidCore.Refinement.Solar.AssembleCut.WithinRunLt SolarTV.evmirSem (fun _ => $p) $code $scope
          (SolidCore.Refinement.Solar.RunOracle.CertOk $(i `cx.base)) :=
        SolidCore.Refinement.Solar.AssembleCtx.withinRun_of_checkX $checkOk $scope),
    -- The companions' call, the blocks it does not enter, and the checker with gas on the others.
    ← `(command| def $nvCallI : SolarTV.Call :=
        { calldata := ⟨($(← natList data)).map UInt8.ofNat |>.toArray⟩, callvalue := $(num v), storage := [] }),
    ← `(command| def $nvF : List Nat := $(← natList F)),
    ← `(command| def $nvCx : SolidCore.Refinement.Solar.AssembleCtx.CtxCert := $(← ctxCertTerm cg)),
    ← `(command|
      theorem $nvCheck : SolidCore.Refinement.Solar.AssembleCtxGas.checkXL $nvF $p $code $nvCx = true :=
        SolidCore.Refinement.Solar.AssembleCtxGas.checkXL_of_checkXLS (by decide +kernel)),
    ← `(command| theorem $nvEnds : ($iterT).isSome = true := by decide +kernel),
    ← `(command| def $nvResult : SolarTV.Machine.Halt × SolarTV.Machine.State := ($iterT).get $nvEnds),
    ← `(command| theorem $(i `nv_hit) : $iterT = some $nvResult := (Option.some_get $nvEnds).symm),
    ← `(command| theorem $nvGas :
        SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $(i `nv_cx.base) $nT < 2 ^ 256 := by decide +kernel),
    ← `(command| theorem $nvRuns :
        SolidCore.Refinement.Final.Target.runWith (SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $(i `nv_cx.base) $nT)
          $code $nvCallI = some (SolarTV.Machine.observe $nvCallI (Prod.snd $nvResult) (Prod.fst $nvResult)) :=
        SolidCore.Refinement.Solar.AssembleCtxGas.forward_of_checkXL $nvCheck Certify.Stages.nvOracle
          (fun _ => SolidCore.Refinement.Solar.Assemble.ethOracle_ok _)
          (fun _ => SolidCore.Refinement.Solar.Assemble.envOracle_ok _) $nvCallI $nT $nvResult $(i `nv_hit)
          (Nat.le_refl _)),
    ← `(command| theorem $nvSuccess :
        (SolarTV.Machine.observe $nvCallI (Prod.snd $nvResult) (Prod.fst $nvResult)).success = true := by
        decide +kernel),
    -- The companion: the bytecode's run succeeds, and the program's run of the call gives its
    -- result (`Within`'s failure branch is refuted by the success).
    ← `(command| theorem $(i `assembly_nonvacuous) :
        ∃ gas call obs, gas < 2 ^ 256 ∧ SolidCore.Refinement.Final.Target.runWith gas $code call = some obs ∧
          obs.success = true ∧ ∃ o, SolidCore.Refinement.Solar.RunOracle.CertOk $(i `cx.base) o ∧
            (SolarTV.evmirSem o).run $p call = some obs :=
        match ($(i `assembly) (fun _ => True) _ $nvGas $nvCallI trivial) with
        | ⟨o, ho, hw⟩ => ⟨_, $nvCallI, _, $nvGas, $nvRuns, $nvSuccess, o, ho,
            (hw $nvCallI rfl _ $nvRuns).resolve_right fun h => absurd (h.1.symm.trans $nvSuccess) (by decide)⟩)]
  inNamespace N #[i `SolarTV, i gen] cmds
  checkAxioms (N ++ `check_ok)
  checkAxioms (N ++ `assembly)
  checkAxioms (N ++ `assembly_nonvacuous)

/-- The execution route with contexts, composed with the stages read backwards: `ctxAssembly` on the
final EVM IR, then `<label>_bytecode_run` (the first lowered MIR to the exact bytecode, by
`withinRun_mir_of_checkX`) and its non-vacuity companion `<label>_bytecode_run_nonvacuous`, at
`ctxAssembly`'s call. -/
def ctxExecution (gen L N stagesNs : Name) (d : AsmCertDoc) (cands : List (Nat × List Nat)) :
    CommandElabM Unit := do
  let ps ← programStages gen
  let some (some first) := ps[0]? | refuse { kind := "input", message := "the first lowered MIR is not in the environment" }
  let some (some last) := ps.back? | refuse { kind := "input", message := "the final EVM IR is not in the environment" }
  ctxAssembly gen N last.defn d cands
  let back := i (stagesNs ++ L.appendAfter "_certified_back")
  let code := i `code
  let checkOk := i `check_ok
  let s0 := i first.defn
  let anyCall := i `anyCall
  let run := i (L.appendAfter "_bytecode_run")
  let nvCallI := i `nv_call
  let nvGas := i `nv_gas
  let nvRuns := i `nv_runs
  let nvSuccess := i `nv_success
  let cmds : Array Command := #[
    ← `(command| theorem $run {$anyCall : SolarTV.Call → Prop} :
        SolidCore.Refinement.Solar.AssembleCut.WithinRunLt SolarTV.mirSem (fun _ => $s0) $code $anyCall
          (SolidCore.Refinement.Solar.RunOracle.CertOk $(i `cx.base)) :=
        SolidCore.Refinement.Solar.AssembleCtx.withinRun_mir_of_checkX $back (fun _ _ => trivial) $checkOk),
    ← `(command| theorem $(i (L.appendAfter "_bytecode_run_nonvacuous")) :
        ∃ gas call obs, gas < 2 ^ 256 ∧ SolidCore.Refinement.Final.Target.runWith gas $code call = some obs ∧
          obs.success = true ∧ ∃ o, SolidCore.Refinement.Solar.RunOracle.CertOk $(i `cx.base) o ∧
            (SolarTV.mirSem o).run $s0 call = some obs :=
        match ($run (anyCall := fun _ => True)) _ $nvGas $nvCallI trivial with
        | ⟨o, ho, hw⟩ => ⟨_, $nvCallI, _, $nvGas, $nvRuns, $nvSuccess, o, ho,
            (hw $nvCallI rfl _ $nvRuns).resolve_right fun h => absurd (h.1.symm.trans $nvSuccess) (by decide)⟩)]
  inNamespace N #[i `SolarTV, i gen] cmds
  checkAxioms (N ++ L.appendAfter "_bytecode_run")
  checkAxioms (N ++ L.appendAfter "_bytecode_run_nonvacuous")

/-! ## The execution routes with known contexts and with bounded memory -/

/-- Whether SolarTV's run of `call` through `p` under `nvOracle` ends within `n` blocks with success. -/
def endsWithSuccess (p : SolarTV.EVM.Program.Program) (call : SolarTV.Call) (n : Nat) : Bool :=
  match SolarTV.Machine.iterate (SolarTV.EVM.Program.block nvOracle call p) n
      (0, [], SolarTV.Machine.State.initial call) with
  | some r => (SolarTV.Machine.observe call r.2 r.1).success
  | none => false

/-- The terms of a success companion's call (the candidate `(v, data)`, `candCall`): its definition,
the run's end within `fuel` blocks and the success, declared in the current namespace as `nv_call`,
`nv_ends`, `nv_result`, `nv_hit` and `nv_success`. -/
def succDecls (p : Ident) (v : Nat) (data : List Nat) (fuel : Term) : CommandElabM (Array Command) := do
  let nvCallI := i `nv_call
  let nvEnds := i `nv_ends
  let nvResult := i `nv_result
  let iterT : Term ← `(SolarTV.Machine.iterate
      (SolarTV.EVM.Program.block Certify.Stages.nvOracle $nvCallI $p) $fuel
      (0, [], SolarTV.Machine.State.initial $nvCallI))
  return #[
    ← `(command| def $nvCallI : SolarTV.Call := Certify.Stages.candCall $(num v) $(← natList data)),
    ← `(command| theorem $nvEnds : ($iterT).isSome = true := by decide +kernel),
    ← `(command| def $nvResult : SolarTV.Machine.Halt × SolarTV.Machine.State := ($iterT).get $nvEnds),
    ← `(command| theorem $(i `nv_hit) : $iterT = some $nvResult := (Option.some_get $nvEnds).symm),
    ← `(command| theorem $(i `nv_success) :
        (SolarTV.Machine.observe $nvCallI (Prod.snd $nvResult) (Prod.fst $nvResult)).success = true := by decide +kernel)]

/-- The checks common to the routes with known contexts: no calls (the checkers are `checkX`'s, without
calls), every block checked, the known constants, and `maxs` each block's largest context max
(`checkCtxMaxs`, as the reader checks it, also for a document not read from a file). -/
def knownChecks (route : String) (d : AsmCertDoc) : CommandElabM (CtxCertData × List (List (Option Nat))) := do
  let c ← liftFailure d.ctxCert
  liftFailure (checkCtxMaxs d.route d.ctxs d.cert.maxs)
  if c.calls then
    refuse { kind := "outside", message := s!"asm_cert: the route {route} is for code without calls; code with calls takes certify_ctx" }
  unless d.skipped.isEmpty do
    refuse { kind := "input", message := s!"asm_cert: the route {route} checks every block, so it skips none" }
  let some kn := d.cert.knowns | refuse { kind := "input", message := s!"asm_cert: the route {route} has no knowns" }
  return (c, kn)

/-- The refusal of a `knownContexts` certificate without a gas bound. -/
def knownGasNull : Failure :=
  { kind := "input", message := "asm_cert: the route knownContexts states its gas bound at the final EVM IR's fixed fuel, and gas_bound is null" }

/-- **The gas bound of the route `knownContexts` at the fuel `fuel`**, after `knownAssembly` in `N`: the
certificate's `gas_bound` is read, never ignored, and `gas_le` proves `gasBoundL cx.base fuel ≤ gas_bound`
by the kernel's evaluation, with `fuel` and `gas_bound` declared beside it. A certificate without a gas
bound is refused (`input`), and so is one below the checker's gas at `fuel` (`gas`), before `gas_le`.

`assembly_gas` states the run at `fuel` within `gas_bound`, and its companion `assembly_gas_nonvacuous`
holds every hypothesis of it jointly at that exact fuel: the oracle and environment, a run that ends
within `fuel` blocks, and the gas bound, on the call of `knownAssembly`'s companion (found at `fuel`,
`nv_n`), whose run there ends with success. -/
def knownGas (gen N lastDefn : Name) (d : AsmCertDoc) (fuel : Nat) : CommandElabM Unit := do
  let some K := d.gasBound | refuse knownGasNull
  let fuelI := i `fuel
  let gasBoundI := i `gas_bound
  inNamespace N #[i `SolarTV, i gen] #[
    ← `(command| def $fuelI : Nat := $(num fuel)),
    ← `(command| def $gasBoundI : Nat := $(num K)),
    ← `(command| def $(i `gas_need) : Nat :=
        SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $(i `cx.base) $fuelI)]
  let need ← evalIn Nat (N ++ `gas_need)
  unless need ≤ K do
    refuse { kind := "gas", message := s!"asm_cert: the route knownContexts: gas_bound {K} is below the checker's gas {need} at the fuel {fuel}" }
  let p := i lastDefn
  let code := i `code
  inNamespace N #[i `SolarTV, i gen] #[
    ← `(command| theorem $(i `gas_le) :
        SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $(i `cx.base) $fuelI ≤ $gasBoundI := by decide +kernel),
    ← `(command| theorem $(i `assembly_gas) (o : SolarTV.Machine.Oracle)
        (ho : $(i `cx.base).env = true → SolidCore.Refinement.Solar.Assemble.OracleOk o)
        (he : $(i `cx.base).reads = true → SolidCore.Refinement.Solar.Assemble.EnvOk o)
        (call : SolarTV.Call)
        (ends : ∃ r, SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call $p) $fuelI
          (0, [], SolarTV.Machine.State.initial call) = some r)
        {gas : Nat} (hg : $gasBoundI ≤ gas) :
        ∃ obs, (SolarTV.evmirSem o).run $p call = some obs ∧
          SolidCore.Refinement.Final.Target.runWith gas $code call = some obs :=
        $(i `assembly) o ho he call $fuelI ends (Nat.le_trans $(i `gas_le) hg)),
    ← `(command| theorem $(i `assembly_gas_nonvacuous) :
        ∃ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) (gas : Nat),
          SolidCore.Refinement.Solar.Assemble.OracleOk o ∧ SolidCore.Refinement.Solar.Assemble.EnvOk o ∧
          (∃ r, SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call $p) $fuelI
            (0, [], SolarTV.Machine.State.initial call) = some r) ∧
          $gasBoundI ≤ gas ∧
          ∃ obs, obs.success = true ∧ (SolarTV.evmirSem o).run $p call = some obs ∧
            SolidCore.Refinement.Final.Target.runWith gas $code call = some obs :=
        ⟨Certify.Stages.nvOracle, $(i `nv_call), $gasBoundI, SolidCore.Refinement.Solar.Assemble.ethOracle_ok _,
          SolidCore.Refinement.Solar.Assemble.envOracle_ok _, ⟨_, $(i `nv_hit)⟩, Nat.le_refl _,
          Certify.Stages.MemRoute.known_success_gas $(i `check_ok) Certify.Stages.nvOracle
            (SolidCore.Refinement.Solar.Assemble.ethOracle_ok _) (SolidCore.Refinement.Solar.Assemble.envOracle_ok _)
            $(i `nv_call) $(i `nv_n) _ $(i `nv_hit) $(i `nv_success) $(i `gas_le)⟩)]
  for t in [`gas_le, `assembly_gas, `assembly_gas_nonvacuous] do checkAxioms (N ++ t)

/-- **The route `knownContexts` on the final EVM IR** (`AssembleCtxKnown.checkXK` on the driver's `ctxs`
and `knowns`, one check per block and calling context, memory bounded by the constants each block is
entered with): `check_ok` by the kernel's evaluation of the checker, and `assembly`
(`MemRoute.known_runs`): every call whose SolarTV run ends within `n` blocks runs the exact bytecode,
from `gasBoundL cx.base n` gas on, to SolarTV's result. The gas bound the certificate states is bound by
`knownExecution`, at the final EVM IR's fixed fuel.

`assembly` has the non-vacuity companion `assembly_nonvacuous`: the first candidate call of
`nvCandidates cands` (`cands` the request's ABI calls, as on `runContexts`) on which SolarTV's run ends
within `fuel` blocks (`nv_n`, the fuel the gas bound is stated at) with success, so that every
hypothesis of `assembly` holds there and the bytecode's run is that success. A program no such call
succeeds on is refused (`vacuity`).

The certificate's gas bound is bound on every path that runs the route: `knownAssembly` takes the
fuel `fuel` it is stated at and ends with `knownGas` there (`gas_le`), and a certificate without a
gas bound is refused before anything is declared. -/
def knownAssembly (gen N lastDefn : Name) (d : AsmCertDoc) (cands : List (Nat × List Nat))
    (fuel : Nat) : CommandElabM Unit := do
  let (c, kn) ← knownChecks "knownContexts" d
  let prog ← evalIn SolarTV.EVM.Program.Program lastDefn
  let some (v, data) := (nvCandidates cands).find? fun (v, data) => endsWithSuccess prog (candCall v data) fuel
    | refuse (noCandidate "knownContexts" s!"ends the run with success within {fuel} blocks")
  if d.gasBound.isNone then refuse knownGasNull
  let code := i `code
  let cx := i `cx
  let knI := i `kn
  let checkOk := i `check_ok
  let p := i lastDefn
  let nvN := i `nv_n
  let cmds : Array Command := #[
    ← `(command| def $code : ByteArray := ⟨($(i (gen ++ `bytecode)).map UInt8.ofNat).toArray⟩),
    ← `(command| def $cx : SolidCore.Refinement.Solar.AssembleCtx.CtxCert := $(← ctxCertTerm c)),
    ← `(command| def $knI : List SolidCore.Refinement.Solar.AssembleLoop.Known := $(← knownTerm kn)),
    ← `(command|
      theorem $checkOk : SolidCore.Refinement.Solar.AssembleCtxKnown.checkXK $p $code $cx $knI = true := by
        decide +kernel),
    ← `(command| theorem $(i `assembly) (o : SolarTV.Machine.Oracle)
        (ho : $(i `cx.base).env = true → SolidCore.Refinement.Solar.Assemble.OracleOk o)
        (he : $(i `cx.base).reads = true → SolidCore.Refinement.Solar.Assemble.EnvOk o)
        (call : SolarTV.Call) (n : Nat)
        (ends : ∃ r, SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call $p) n
          (0, [], SolarTV.Machine.State.initial call) = some r)
        {gas : Nat} (hg : SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $(i `cx.base) n ≤ gas) :
        ∃ obs, (SolarTV.evmirSem o).run $p call = some obs ∧
          SolidCore.Refinement.Final.Target.runWith gas $code call = some obs :=
        Certify.Stages.MemRoute.known_runs $checkOk o ho he call n ends hg),
    ← `(command| def $nvN : Nat := $(num fuel))] ++
    (← succDecls p v data nvN) ++ #[
    ← `(command| theorem $(i `assembly_nonvacuous) :
        ∃ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) (n gas : Nat),
          SolidCore.Refinement.Solar.Assemble.OracleOk o ∧ SolidCore.Refinement.Solar.Assemble.EnvOk o ∧
          (∃ r, SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call $p) n
            (0, [], SolarTV.Machine.State.initial call) = some r) ∧
          SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $(i `cx.base) n ≤ gas ∧
          ∃ obs, obs.success = true ∧ (SolarTV.evmirSem o).run $p call = some obs ∧
            SolidCore.Refinement.Final.Target.runWith gas $code call = some obs :=
        ⟨Certify.Stages.nvOracle, $(i `nv_call), $nvN, _, SolidCore.Refinement.Solar.Assemble.ethOracle_ok _,
          SolidCore.Refinement.Solar.Assemble.envOracle_ok _, ⟨_, $(i `nv_hit)⟩, Nat.le_refl _,
          Certify.Stages.MemRoute.known_success $checkOk Certify.Stages.nvOracle (SolidCore.Refinement.Solar.Assemble.ethOracle_ok _)
            (SolidCore.Refinement.Solar.Assemble.envOracle_ok _) $(i `nv_call) $nvN _ $(i `nv_hit)
            $(i `nv_success)⟩)]
  inNamespace N #[i `SolarTV, i gen] cmds
  checkAxioms (N ++ `check_ok)
  checkAxioms (N ++ `assembly)
  checkAxioms (N ++ `assembly_nonvacuous)
  knownGas gen N lastDefn d fuel

/-- The route `knownContexts` composed with the stages read backwards: `knownAssembly` on the final EVM
IR, then `<label>_bytecode_run` (`MemRoute.known_runs_mir`: the first lowered MIR's result is the exact
bytecode's) and its companion `<label>_bytecode_run_nonvacuous` at `knownAssembly`'s call.

The certificate's `gas_bound` is bound, not ignored (`knownGas`): at the final EVM IR's fixed fuel
`fuel` (`fixedFuel`, as `certify_stage_ends` states it: the fuel the inference takes the gas bound at),
`gas_le` proves `gasBoundL cx.base fuel ≤ gas_bound` by the kernel's evaluation, and
`<label>_bytecode_run_gas` states the run at that fuel within `gas_bound`. A certificate without a gas
bound, a final EVM IR without a fixed fuel, and a gas bound below the checker's gas are refused.
`<label>_bytecode_run_gas_nonvacuous` is its companion: every hypothesis of `<label>_bytecode_run_gas`
jointly at the fixed fuel (the oracle and environment, a run that ends within `fuel` blocks, and
`gas_bound`), on `knownAssembly`'s call, found at that fuel, whose run ends with success. -/
def knownExecution (gen L N stagesNs : Name) (d : AsmCertDoc) (cands : List (Nat × List Nat)) :
    CommandElabM Unit := do
  let ps ← programStages gen
  let some (some first) := ps[0]? | refuse { kind := "input", message := "the first lowered MIR is not in the environment" }
  let some (some last) := ps.back? | refuse { kind := "input", message := "the final EVM IR is not in the environment" }
  -- The gas bound and the fixed fuel it is stated at, before anything is declared.
  if d.gasBound.isNone then refuse knownGasNull
  let (_, _, fuel) ← fixedFuel gen
  -- The assembly half binds the gas bound at the fixed fuel (`knownGas`).
  knownAssembly gen N last.defn d cands fuel
  let fuelI := i `fuel
  let gasBoundI := i `gas_bound
  let back := i (stagesNs ++ L.appendAfter "_certified_back")
  let code := i `code
  let checkOk := i `check_ok
  let s0 := i first.defn
  let p := i last.defn
  let run := i (L.appendAfter "_bytecode_run")
  let cmds : Array Command := #[
    ← `(command| theorem $run (o : SolarTV.Machine.Oracle)
        (ho : $(i `cx.base).env = true → SolidCore.Refinement.Solar.Assemble.OracleOk o)
        (he : $(i `cx.base).reads = true → SolidCore.Refinement.Solar.Assemble.EnvOk o)
        (call : SolarTV.Call) (n : Nat)
        (ends : ∃ r, SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call $p) n
          (0, [], SolarTV.Machine.State.initial call) = some r)
        {gas : Nat} (hg : SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $(i `cx.base) n ≤ gas) :
        ∃ obs, (SolarTV.mirSem o).run $s0 call = some obs ∧
          SolidCore.Refinement.Final.Target.runWith gas $code call = some obs :=
        Certify.Stages.MemRoute.known_runs_mir $back $checkOk o ho he call trivial n ends hg),
    -- The run within the certificate's gas bound, at the fixed fuel (`gas_le`, `knownGas`).
    ← `(command| theorem $(i (L.appendAfter "_bytecode_run_gas")) (o : SolarTV.Machine.Oracle)
        (ho : $(i `cx.base).env = true → SolidCore.Refinement.Solar.Assemble.OracleOk o)
        (he : $(i `cx.base).reads = true → SolidCore.Refinement.Solar.Assemble.EnvOk o)
        (call : SolarTV.Call)
        (ends : ∃ r, SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call $p) $fuelI
          (0, [], SolarTV.Machine.State.initial call) = some r)
        {gas : Nat} (hg : $gasBoundI ≤ gas) :
        ∃ obs, (SolarTV.mirSem o).run $s0 call = some obs ∧
          SolidCore.Refinement.Final.Target.runWith gas $code call = some obs :=
        $run o ho he call $fuelI ends (Nat.le_trans $(i `gas_le) hg)),
    ← `(command| theorem $(i (L.appendAfter "_bytecode_run_nonvacuous")) :
        ∃ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) (n gas : Nat),
          SolidCore.Refinement.Solar.Assemble.OracleOk o ∧ SolidCore.Refinement.Solar.Assemble.EnvOk o ∧
          (∃ r, SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call $p) n
            (0, [], SolarTV.Machine.State.initial call) = some r) ∧
          SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $(i `cx.base) n ≤ gas ∧
          ∃ obs, obs.success = true ∧ (SolarTV.mirSem o).run $s0 call = some obs ∧
            SolidCore.Refinement.Final.Target.runWith gas $code call = some obs :=
        ⟨Certify.Stages.nvOracle, $(i `nv_call), $(i `nv_n), _, SolidCore.Refinement.Solar.Assemble.ethOracle_ok _,
          SolidCore.Refinement.Solar.Assemble.envOracle_ok _, ⟨_, $(i `nv_hit)⟩, Nat.le_refl _,
          Certify.Stages.MemRoute.known_success_mir $back $checkOk Certify.Stages.nvOracle (SolidCore.Refinement.Solar.Assemble.ethOracle_ok _)
            (SolidCore.Refinement.Solar.Assemble.envOracle_ok _) $(i `nv_call) trivial $(i `nv_n) _
            $(i `nv_hit) $(i `nv_success)⟩)]
  inNamespace N #[i `SolarTV, i gen] cmds
  checkAxioms (N ++ L.appendAfter "_bytecode_run")
  inNamespace N #[i `SolarTV, i gen] #[
    ← `(command| theorem $(i (L.appendAfter "_bytecode_run_gas_nonvacuous")) :
        ∃ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) (gas : Nat),
          SolidCore.Refinement.Solar.Assemble.OracleOk o ∧ SolidCore.Refinement.Solar.Assemble.EnvOk o ∧
          (∃ r, SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call $p) $fuelI
            (0, [], SolarTV.Machine.State.initial call) = some r) ∧
          $gasBoundI ≤ gas ∧
          ∃ obs, obs.success = true ∧ (SolarTV.mirSem o).run $s0 call = some obs ∧
            SolidCore.Refinement.Final.Target.runWith gas $code call = some obs :=
        ⟨Certify.Stages.nvOracle, $(i `nv_call), $gasBoundI, SolidCore.Refinement.Solar.Assemble.ethOracle_ok _,
          SolidCore.Refinement.Solar.Assemble.envOracle_ok _, ⟨_, $(i `nv_hit)⟩, Nat.le_refl _,
          Certify.Stages.MemRoute.known_success_gas_mir $back $checkOk Certify.Stages.nvOracle
            (SolidCore.Refinement.Solar.Assemble.ethOracle_ok _) (SolidCore.Refinement.Solar.Assemble.envOracle_ok _)
            $(i `nv_call) trivial $(i `nv_n) _ $(i `nv_hit) $(i `nv_success) $(i `gas_le)⟩)]
  checkAxioms (N ++ L.appendAfter "_bytecode_run_gas")
  checkAxioms (N ++ L.appendAfter "_bytecode_run_nonvacuous")
  checkAxioms (N ++ L.appendAfter "_bytecode_run_gas_nonvacuous")

/-- The memory bound as a `Verify.Gas.Mem.MemBound` term. -/
def memTerm (m : Verify.Gas.Mem.MemBound) : CommandElabM Term := do
  let slots ← natList m.slots
  let blocks ← natList m.blocks
  `(({ slots := $slots, base := $(num m.base), perWord := $(num m.perWord), blocks := $blocks, entry := $(num m.entry), body := $(num m.body), exit := $(num m.exit) } : Verify.Gas.Mem.MemBound))

/-- The bound on the unfoldings `decidableForm?` takes to reach a decidable form. -/
def classUnfoldLimit : Nat := 64

/-- The form of a call class's proposition `P` (`V call` for a concrete call) that a `Decidable`
instance is found for, with the instance, whatever form the class takes: an abbreviation of it, a
lambda written inline (`fun _ => True`), a literal proposition (`True`, an equality, a conjunction),
or a named definition. `P` is put in weak head normal form at reducible transparency (abbreviations
unfolded, a lambda applied to the call); while no instance is found, its head definition, when it is
one, is unfolded one step. None when no form within `classUnfoldLimit` unfoldings has an instance. -/
def decidableForm? (P : Expr) : MetaM (Option (Expr × Expr)) := do
  let mut P ← instantiateMVars P
  for _ in [0:classUnfoldLimit] do
    P ← Meta.whnfR P
    if let .some inst ← Meta.trySynthInstance (mkApp (mkConst ``Decidable) P) then
      return some (P, inst)
    let some P' ← Meta.unfoldDefinition? P | return none
    P := P'
  return none

/-- Whether a call class holds of a concrete call (`P` is `V call`): its `Decidable` instance on
`decidableForm?`'s form, evaluated to `true` or `false`. An error, never `false`, when there is no
decidable form or the evaluation does not reach a boolean: that is a problem of the class or of this
check, not a call outside the class. -/
def decideClass (P : Expr) : MetaM (Except String Bool) := do
  let some (Q, inst) ← decidableForm? P
    | return .error s!"the call class {← Meta.ppExpr P} has no decidable form"
  let b ← withTransparency .all <| Meta.whnf (mkApp2 (mkConst ``Decidable.decide) Q inst)
  if b.isConstOf ``Bool.true then return .ok true
  if b.isConstOf ``Bool.false then return .ok false
  return .error s!"the decision of {← Meta.ppExpr Q} does not evaluate to a boolean"

/-- `certify_decide_class` closes a goal `V call` (a call class of a concrete call) by the kernel's
evaluation (`decide +kernel`) on its decidable form (`decidableForm?`), whatever form the class
takes. A call outside the class fails there, and so does a class with no decidable form. -/
syntax (name := certifyDecideClass) "certify_decide_class" : tactic

@[tactic certifyDecideClass] def evalDecideClass : Tactic.Tactic := fun _ => do
  let g ← Tactic.getMainGoal
  g.withContext do
    let some (P, _) ← decidableForm? (← g.getType)
      | throwError "certify_decide_class: the call class {← g.getType} has no decidable form"
    Tactic.replaceMainGoal [← g.replaceTargetDefEq P]
    Tactic.evalTactic (← `(tactic| decide +kernel))

/-- The call class of the bounded route's premise `P`, which must have exactly the type
`∀ (o : Oracle) (call : Call), V call → MemRoute.MemRuns o call p mem` for some `V` that does not
depend on the oracle: `V`, as the premise's type states it (a named class, a lambda, or a literal
proposition such as `True`). -/
def premiseClass (P p mem : Name) : CommandElabM Expr := do
  let some info := (← getEnv).find? P
    | refuse { kind := "premise", message := s!"asm_cert: the route boundedMemory: the premise {P} is not in the environment" }
  let want := s!"∀ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call), V call → Certify.Stages.MemRoute.MemRuns o call {p} {mem}"
  let r ← liftTermElabM do
    Meta.forallTelescopeReducing info.type fun xs body => do
      unless xs.size == 3 do return none
      unless ← Meta.isDefEq (← Meta.inferType xs[0]!) (mkConst ``SolarTV.Machine.Oracle) do return none
      unless ← Meta.isDefEq (← Meta.inferType xs[1]!) (mkConst ``SolarTV.Call) do return none
      let vT ← Meta.inferType xs[2]!
      if vT.containsFVar xs[0]!.fvarId! then return none
      let goal := mkAppN (mkConst ``Certify.Stages.MemRoute.MemRuns) #[xs[0]!, xs[1]!, mkConst p, mkConst mem]
      unless ← Meta.isDefEq body goal do return none
      return some (← instantiateMVars (← Meta.mkLambdaFVars #[xs[1]!] vT))
  let some v := r
    | refuse { kind := "premise", message := s!"asm_cert: the route boundedMemory: the premise {P} does not have the type {want}" }
  return v

/-- **The route `boundedMemory` on the final EVM IR** (`AssembleCtxMem.checkXM D` on the driver's `ctxs`
and `knowns`, `D` the memory bound's blocks): `check_ok` by the kernel's evaluation of the checker,
`top_ok` (the certificate's base memory bound is at most the bound's `base`), and `assembly`
(`MemRoute.mem_runs`): every call of the premise's class whose memory bound is within `2 ^ 32` bytes
runs the exact bytecode, from its own gas `Verify.Gas.Mem.callGasM cx.base mem call` on (the loop gas
bound at the bound's block fuel and `memTop`, `Verify.Gas.Mem.callGasM_eq`), to SolarTV's result.

The route needs the per-call premise `MemRoute.MemRuns` (the run ends within the bound's block fuel and
reaches at most its `memTop`), which no checker gives: the contract's own proof module proves it for a
class of calls `V`, as `∀ o call, V call → MemRuns o call p mem`, and `premise P` names that theorem.
Without `premise` the route is refused (`premise`), and so is a theorem of another type; the premise is
restated as `premise` (so its type is checked against the route's `p` and `mem`) and `V` as `calls`.

`assembly` has the non-vacuity companion `assembly_nonvacuous`: the first candidate call of
`nvCandidates cands` (`cands` the request's ABI calls, as on `runContexts`) that is in `calls`
(`decideClass` on the class's own form; `nv_calls` by the kernel, `certify_decide_class`), whose
memory bound is within `2 ^ 32` bytes, and on which SolarTV's run ends within the bound's block fuel
with success. A program and premise no such call meets is refused (`vacuity`); a class that cannot be
decided at a candidate is refused as the premise's (`premise`), never as vacuity. -/
def memAssembly (gen N lastDefn : Name) (d : AsmCertDoc) (cands : List (Nat × List Nat))
    (premise? : Option Name) : CommandElabM Unit := do
  let (c, kn) ← knownChecks "boundedMemory" d
  let some m := d.mem | refuse { kind := "input", message := "asm_cert: route boundedMemory has no memory bound" }
  let some P := premise?
    | refuse { kind := "premise", message := "asm_cert: the route boundedMemory needs its per-call premise: a theorem of the contract's proof module of type ∀ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call), V call → Certify.Stages.MemRoute.MemRuns o call p mem, named with premise" }
  let prog ← evalIn SolarTV.EVM.Program.Program lastDefn
  let code := i `code
  let cx := i `cx
  let knI := i `kn
  let memI := i `mem
  let DI := i `D
  let checkOk := i `check_ok
  let topOk := i `top_ok
  let p := i lastDefn
  -- The data first; the premise and the companion's call are settled before the checker runs.
  inNamespace N #[i `SolarTV, i gen] #[
    ← `(command| def $code : ByteArray := ⟨($(i (gen ++ `bytecode)).map UInt8.ofNat).toArray⟩),
    ← `(command| def $cx : SolidCore.Refinement.Solar.AssembleCtx.CtxCert := $(← ctxCertTerm c)),
    ← `(command| def $knI : List SolidCore.Refinement.Solar.AssembleLoop.Known := $(← knownTerm kn)),
    ← `(command| def $memI : Verify.Gas.Mem.MemBound := $(← memTerm m)),
    ← `(command| def $DI : List Nat := $(← natList m.blocks))]
  let V ← premiseClass P lastDefn (N ++ `mem)
  let vTy ← liftTermElabM (Meta.inferType V)
  liftCoreM <| addDecl <| .defnDecl (mkDefinitionValEx (N ++ `calls) [] vTy V .abbrev .safe [N ++ `calls])
  let callsI := i `calls
  -- Membership of the companion's call, by the kernel, on whatever form the premise gives the class.
  let callsProof : Term ← `(by certify_decide_class)
  -- The companion's call: the first candidate that succeeds within the bound's block fuel, whose
  -- memory bound is within 2 ^ 32 bytes and that the premise's class holds of (decideClass). A class
  -- that cannot be decided is the premise's refusal, not a candidate outside it.
  let mut found : Option (Nat × List Nat) := none
  for (v, data) in nvCandidates cands do
    let call := candCall v data
    unless endsWithSuccess prog call (Verify.Gas.Mem.blockFuel m call) do continue
    unless Verify.Gas.Mem.memTop m call ≤ 2 ^ 32 do continue
    let callT ← natList data
    let member ← liftTermElabM do
      let callE ← Term.elabTerm (← `(Certify.Stages.candCall $(num v) $callT)) none
      Term.synthesizeSyntheticMVarsNoPostponing
      decideClass (mkApp (mkConst (N ++ `calls)) (← instantiateMVars callE))
    match member with
    | .ok true => found := some (v, data); break
    | .ok false => continue
    | .error e =>
      refuse { kind := "premise", message := s!"asm_cert: the route boundedMemory: the premise {P}'s call class cannot be decided at the candidate call of value {v} and {data.length} bytes of data: {e}" }
  let some (v, data) := found
    | refuse (noCandidate "boundedMemory" "is of the premise's class, has a memory bound within 2 ^ 32 bytes and ends the run with success within the bound's block fuel")
  let nvCallI := i `nv_call
  let fuelT : Term ← `(Verify.Gas.Mem.blockFuel $memI $nvCallI)
  let cmds : Array Command := #[
    ← `(command|
      theorem $checkOk : SolidCore.Refinement.Solar.AssembleCtxMem.checkXM $DI $p $code $cx $knI = true := by
        decide +kernel),
    ← `(command| theorem $topOk : $(i `cx.base).top ≤ $(i `mem.base) := by decide +kernel),
    ← `(command| theorem $(i `premise) : ∀ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call), $callsI call →
        Certify.Stages.MemRoute.MemRuns o call $p $memI := $(i P)),
    ← `(command| theorem $(i `assembly) (o : SolarTV.Machine.Oracle)
        (ho : $(i `cx.base).env = true → SolidCore.Refinement.Solar.Assemble.OracleOk o)
        (he : $(i `cx.base).reads = true → SolidCore.Refinement.Solar.Assemble.EnvOk o)
        (call : SolarTV.Call) (hv : $callsI call) (hT : Verify.Gas.Mem.memTop $memI call ≤ 2 ^ 32)
        {gas : Nat} (hg : Verify.Gas.Mem.callGasM $(i `cx.base) $memI call ≤ gas) :
        ∃ obs, (SolarTV.evmirSem o).run $p call = some obs ∧
          SolidCore.Refinement.Final.Target.runWith gas $code call = some obs :=
        Certify.Stages.MemRoute.mem_runs $checkOk $topOk o ho he call ($(i `premise) o call hv) hT hg)] ++
    (← succDecls p v data fuelT) ++ #[
    ← `(command| theorem $(i `nv_calls) : $callsI $nvCallI := $callsProof),
    ← `(command| theorem $(i `nv_top) : Verify.Gas.Mem.memTop $memI $nvCallI ≤ 2 ^ 32 := by decide +kernel),
    ← `(command| theorem $(i `assembly_nonvacuous) :
        ∃ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call),
          SolidCore.Refinement.Solar.Assemble.OracleOk o ∧ SolidCore.Refinement.Solar.Assemble.EnvOk o ∧
          $callsI call ∧ Verify.Gas.Mem.memTop $memI call ≤ 2 ^ 32 ∧
          ∃ obs, obs.success = true ∧ (SolarTV.evmirSem o).run $p call = some obs ∧
            SolidCore.Refinement.Final.Target.runWith (Verify.Gas.Mem.callGasM $(i `cx.base) $memI call) $code call = some obs :=
        ⟨Certify.Stages.nvOracle, $nvCallI, SolidCore.Refinement.Solar.Assemble.ethOracle_ok _,
          SolidCore.Refinement.Solar.Assemble.envOracle_ok _, $(i `nv_calls), $(i `nv_top),
          Certify.Stages.MemRoute.mem_success $checkOk $topOk Certify.Stages.nvOracle (SolidCore.Refinement.Solar.Assemble.ethOracle_ok _)
            (SolidCore.Refinement.Solar.Assemble.envOracle_ok _) $nvCallI ($(i `premise) Certify.Stages.nvOracle $nvCallI $(i `nv_calls))
            $(i `nv_top) _ $(i `nv_hit) $(i `nv_success)⟩)]
  inNamespace N #[i `SolarTV, i gen] cmds
  for t in [`check_ok, `top_ok, `premise, `assembly, `assembly_nonvacuous] do checkAxioms (N ++ t)

/-- The route `boundedMemory` composed with the stages read backwards: `memAssembly` on the final EVM IR,
then `<label>_bytecode_run` (`MemRoute.mem_runs_mir`) and its companion at `memAssembly`'s call. -/
def memExecution (gen L N stagesNs : Name) (d : AsmCertDoc) (cands : List (Nat × List Nat))
    (premise? : Option Name) : CommandElabM Unit := do
  let ps ← programStages gen
  let some (some first) := ps[0]? | refuse { kind := "input", message := "the first lowered MIR is not in the environment" }
  let some (some last) := ps.back? | refuse { kind := "input", message := "the final EVM IR is not in the environment" }
  memAssembly gen N last.defn d cands premise?
  let back := i (stagesNs ++ L.appendAfter "_certified_back")
  let code := i `code
  let s0 := i first.defn
  let memI := i `mem
  let callsI := i `calls
  let nvCallI := i `nv_call
  let run := i (L.appendAfter "_bytecode_run")
  let cmds : Array Command := #[
    ← `(command| theorem $run (o : SolarTV.Machine.Oracle)
        (ho : $(i `cx.base).env = true → SolidCore.Refinement.Solar.Assemble.OracleOk o)
        (he : $(i `cx.base).reads = true → SolidCore.Refinement.Solar.Assemble.EnvOk o)
        (call : SolarTV.Call) (hv : $callsI call) (hT : Verify.Gas.Mem.memTop $memI call ≤ 2 ^ 32)
        {gas : Nat} (hg : Verify.Gas.Mem.callGasM $(i `cx.base) $memI call ≤ gas) :
        ∃ obs, (SolarTV.mirSem o).run $s0 call = some obs ∧
          SolidCore.Refinement.Final.Target.runWith gas $code call = some obs :=
        Certify.Stages.MemRoute.mem_runs_mir $back $(i `check_ok) $(i `top_ok) o ho he call trivial
          ($(i `premise) o call hv) hT hg),
    ← `(command| theorem $(i (L.appendAfter "_bytecode_run_nonvacuous")) :
        ∃ (o : SolarTV.Machine.Oracle) (call : SolarTV.Call),
          SolidCore.Refinement.Solar.Assemble.OracleOk o ∧ SolidCore.Refinement.Solar.Assemble.EnvOk o ∧
          $callsI call ∧ Verify.Gas.Mem.memTop $memI call ≤ 2 ^ 32 ∧
          ∃ obs, obs.success = true ∧ (SolarTV.mirSem o).run $s0 call = some obs ∧
            SolidCore.Refinement.Final.Target.runWith (Verify.Gas.Mem.callGasM $(i `cx.base) $memI call) $code call = some obs :=
        ⟨Certify.Stages.nvOracle, $nvCallI, SolidCore.Refinement.Solar.Assemble.ethOracle_ok _,
          SolidCore.Refinement.Solar.Assemble.envOracle_ok _, $(i `nv_calls), $(i `nv_top),
          Certify.Stages.MemRoute.mem_success_mir $back $(i `check_ok) $(i `top_ok) Certify.Stages.nvOracle
            (SolidCore.Refinement.Solar.Assemble.ethOracle_ok _) (SolidCore.Refinement.Solar.Assemble.envOracle_ok _) $nvCallI
            trivial ($(i `premise) Certify.Stages.nvOracle $nvCallI $(i `nv_calls)) $(i `nv_top) _ $(i `nv_hit)
            $(i `nv_success)⟩)]
  inNamespace N #[i `SolarTV, i gen] cmds
  checkAxioms (N ++ L.appendAfter "_bytecode_run")
  checkAxioms (N ++ L.appendAfter "_bytecode_run_nonvacuous")

/-- The execution routes with contexts on one snapshot of their request (`ExecInputs`: its
`asm_cert` and the calls of its `interface`, read once): `runContexts` (`ctxExecution`),
`knownContexts` (`knownExecution`) and `boundedMemory` with the contract's per-call premise
(`memExecution`). Every other route is refused. -/
def contextsExecution (gen L N stagesNs : Name) (inp : ExecInputs) (premise? : Option Name) :
    CommandElabM Unit := do
  match inp.doc.route with
  -- `runContexts` is `AssembleCtx.checkX`, one check per calling context.
  | .runContexts => ctxExecution gen L N stagesNs inp.doc inp.calls
  -- `knownContexts` is `AssembleCtxKnown.checkXK`; `boundedMemory` is `AssembleCtxMem.checkXM`.
  | .knownContexts => knownExecution gen L N stagesNs inp.doc inp.calls
  | .boundedMemory => memExecution gen L N stagesNs inp.doc inp.calls premise?
  | r => refuse { kind := "input", message := s!"asm_cert: the execution routes with contexts are runContexts, knownContexts and boundedMemory, not {r.name}" }

/-- The bytecode runs as the first lowered MIR on the cut-point route: the loop checker (`checkL`)
or, for memory at offsets it does not bound, the checker of `AssembleCut` (`checkC`, every gas
below `2 ^ 256`), on the driver's certificate (an `asm_cert` document whose `top` is `2 ^ 140` for
`checkC`; without one, the Lean port of the inference), composed with the stages read backwards
(`<label>_certified_back` of the stages' namespace, `N` unless `stages M` names another). -/
@[command_elab certifyExecution] def elabExecution : CommandElab := fun stx => do
  let `(certify_execution $gen as $label in $ns $[stages $st?]? $[from $doc?]? $[premise $prem?]?) := stx | throwUnsupportedSyntax
  let gen := gen.getId
  let ps ← programStages gen
  let some (some first) := ps[0]? | refuse { kind := "input", message := "the first lowered MIR is not in the environment" }
  let some (some last) := ps.back? | refuse { kind := "input", message := "the final EVM IR is not in the environment" }
  let bytes ← evalIn (List Nat) (gen ++ `bytecode)
  let N := ns.getId
  let stagesNs := match st? with | some m => m.getId | none => N
  let (dyn, c) ← match doc? with
    | some doc =>
      -- The document is read once: the certificate and, for the routes with contexts, the
      -- request's ABI calls come from the same snapshot (`ExecInputs.read`). The certificate is
      -- the final EVM IR's, for the export's bytecode (`exportAsmTarget`).
      let inp ← liftFailure (← ExecInputs.read doc.getString (← exportAsmTarget gen last.defn))
      let d := inp.doc
      match d.route with
      -- The route is read, never inferred: `loop` is `checkL`, or `AssembleCut.checkC` when the
      -- certificate does not bound memory (`top` is `2 ^ 140`); `recursive` is `AssembleRec.checkF`.
      | .loop => pure (d.cert.top.isNone, d.cert)
      | .recursive =>
        recExecution gen label.getId N stagesNs d
        return
      -- The routes with contexts (`contextsExecution`), on the snapshot.
      | .runContexts | .knownContexts | .boundedMemory =>
        contextsExecution gen label.getId N stagesNs inp (prem?.map (·.getId))
        return
      | _ => refuse { kind := "input", message := "asm_cert: the execution takes the route loop, recursive, runContexts, knownContexts or boundedMemory" }
    | none =>
      let prog ← evalIn SolarTV.EVM.Program.Program last.defn
      let dyn := (outside prog).isSome || !(← liftFailure (staticOk prog bytes.toArray))
      if let some (b, t) := outside prog dyn then
        refuse { kind := "outside", block := some b, message := s!"the final EVM IR is outside the executed fragment: {repr t}" }
      pure (dyn, ← liftFailure (infer prog bytes.toArray dyn))
  let back := i (stagesNs ++ label.getId.appendAfter "_certified_back")
  let code := i `code
  let cert := i `cert
  let maxs := i `maxs
  let checkOk := i `check_ok
  let p := i last.defn
  let s0 := i first.defn
  let oo := i `o
  let scope := i `scope
  -- The driver's text named `anyCall` where nothing opened it: Lean bound it as an implicit
  -- argument, so these theorems hold for every scope. Restated as such, the same statements.
  let anyCall := i `anyCall
  let L := label.getId
  let mut cmds : Array Command := #[
    ← `(command| def $code : ByteArray := ⟨($(i (gen ++ `bytecode)).map UInt8.ofNat).toArray⟩),
    ← `(command| def $cert : SolidCore.Refinement.Solar.Assemble.Cert := $(← certTerm c)),
    ← `(command| def $maxs : List Nat := $(← natList c.maxs))]
  if dyn then
    cmds := cmds ++ #[
      ← `(command|
        theorem $checkOk : SolidCore.Refinement.Solar.AssembleCut.checkC $p $code $cert $maxs = true :=
          SolidCore.Refinement.Solar.AssembleCut.checkC_of_checkCS (by decide +kernel)),
      ← `(command| theorem $(i `assembly) ($scope : SolarTV.Call → Prop) :
          SolidCore.Refinement.Solar.AssembleCut.WithinRunLt SolarTV.evmirSem (fun _ => $p) $code $scope
            (SolidCore.Refinement.Solar.RunOracle.CertOk $cert) :=
          SolidCore.Refinement.Solar.AssembleCut.withinRun_of_checkC $checkOk $scope),
      ← `(command| theorem $(i (L.appendAfter "_bytecode_run")) {$anyCall : SolarTV.Call → Prop} :
          SolidCore.Refinement.Solar.AssembleCut.WithinRunLt SolarTV.mirSem (fun _ => $s0) $code $anyCall
            (SolidCore.Refinement.Solar.RunOracle.CertOk $cert) :=
          SolidCore.Refinement.Solar.AssembleCut.withinRun_mir_of_checkC $back (fun _ _ => trivial) $checkOk)]
  else
    let ho := i `ho
    let he := i `he
    let gas := i `gas
    cmds := cmds ++ #[
      ← `(command|
        theorem $checkOk : SolidCore.Refinement.Solar.AssembleLoop.checkL $p $code $cert $maxs = true :=
          SolidCore.Refinement.Solar.AssembleLoop.checkL_of_checkLS (by decide +kernel)),
      ← `(command| theorem $(i `assembly) ($oo : SolarTV.Machine.Oracle)
          ($ho : SolidCore.Refinement.Solar.Assemble.Cert.env $cert = true → SolidCore.Refinement.Solar.Assemble.OracleOk $oo)
          ($he : SolidCore.Refinement.Solar.Assemble.Cert.reads $cert = true → SolidCore.Refinement.Solar.Assemble.EnvOk $oo)
          ($scope : SolarTV.Call → Prop) ($gas : Nat) :
          SolidCore.Refinement.Final.Within (SolarTV.evmirSem $oo) (SolidCore.Refinement.Final.ethLibWith $gas) $p $code $scope :=
          SolidCore.Refinement.Solar.AssembleLoop.within_of_checkL $checkOk $oo $ho $scope $gas $he),
      ← `(command| theorem $(i (L.appendAfter "_bytecode")) {$anyCall : SolarTV.Call → Prop} ($oo : SolarTV.Machine.Oracle)
          ($ho : SolidCore.Refinement.Solar.Assemble.Cert.env $cert = true → SolidCore.Refinement.Solar.Assemble.OracleOk $oo)
          ($he : SolidCore.Refinement.Solar.Assemble.Cert.reads $cert = true → SolidCore.Refinement.Solar.Assemble.EnvOk $oo)
          ($gas : Nat) :
          SolidCore.Refinement.Final.Within (SolarTV.mirSem $oo) (SolidCore.Refinement.Final.ethLibWith $gas) $s0 $code $anyCall :=
          SolidCore.Refinement.Solar.EndToEnd.within_of_checkL ($back $oo) (fun _ _ => trivial) $checkOk $ho $gas $he),
      ← `(command| theorem $(i (L.appendAfter "_bytecode_run")) {$anyCall : SolarTV.Call → Prop} :
          SolidCore.Refinement.Solar.RunOracle.WithinRun SolarTV.mirSem (fun _ => $s0) $code $anyCall
            (SolidCore.Refinement.Solar.RunOracle.CertOk $cert) :=
          SolidCore.Refinement.Solar.RunOracle.withinRun_mir_of_checkL $back (fun _ _ => trivial) $checkOk)]
  inNamespace N #[i `SolarTV, i gen] cmds
  checkAxioms (N ++ `check_ok)
  checkAxioms (N ++ L.appendAfter "_bytecode_run")

end Certify.Stages
