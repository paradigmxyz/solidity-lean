import Lean
import Certify.Stages.Run
import Certify.Stages.AsmCert
import SolidCore.Refinement.Solar.AssembleCtxCall
import SolidCore.Refinement.Solar.AssembleNoCall
import SolidCore.Refinement.Solar.AssembleCallIn
import SolidCore.Refinement.Solar.AssembleCallOpen
import W1Proofs.WalkAt

/-! # `certify_ctx`: the checker with contexts and STATICCALL

`certify_ctx G p in NS from "asm_cert.json"` states the exact bytecode of the export `G` against its
final EVM IR `G.p` by `AssembleCtx.checkXB` on the driver's certificate with contexts, one kernel
evaluation per block, and the assembly premise it gives at every gas below `2 ^ 256` in every
environment (`AssembleCallOpen.assembly_of_checkXB_norm_tab`, nothing assumed of the message
runner) — the module solar's tools/certify/asm_ctx.py wrote, for code that makes STATICCALLs.

The certificate is the driver's `asm_cert` document of the route `contexts` (its certificate the
base, its `ctxs` each block's contexts), which the driver infers. -/

namespace Certify.Stages

open Lean Elab Command

syntax (name := certifyCtx) "certify_ctx " ident ident " in " ident &" from " str : command

@[command_elab certifyCtx] def elabCtx : CommandElab := fun stx => do
  let `(certify_ctx $gen $p in $ns from $doc) := stx | throwUnsupportedSyntax
  let gen := gen.getId
  let pn := gen ++ p.getId
  let prog ← evalIn SolarTV.EVM.Program.Program pn
  let bytes ← evalIn (List Nat) (gen ++ `bytecode)
  let d ← liftFailure (← readAsmCert doc.getString (← exportAsmTarget gen pn))
  let c ← liftFailure d.ctxCert
  unless c.calls do
    refuse { kind := "unsupported", message := "a program without calls: the checker with contexts' call-free premise is not ported" }
  let n := prog.blocks.length
  let len := bytes.length
  let rows ← c.ctxs.toArray.mapM fun row => do
    let xs ← row.toArray.mapM fun x => do
      let succ ← x.succ.toArray.mapM fun (t, j) => `(($(num t), $(num j)))
      let labs ← x.labs.toArray.mapM labT
      `({ need := $(num x.need), max := $(num x.max), types := $(← tyList x.types), labs := [$labs,*], succ := [$succ,*], rets := $(← natList x.rets) })
    `([$xs,*])
  let baseT ← `({ offsets := $(← natList c.offsets), needs := [], top := $(← topT c.top), turned := $(← natList c.turned), costs := $(← natList c.costs), rets := $(← natList c.rets), env := $(← boolT c.env), reads := $(← boolT c.reads), calls := $(← boolT c.calls), creates := Bool.false })
  let bytesI := i `bytes
  let codeI := i `code
  let baseI := i `base
  let cxI := i `cx
  let progI := i `prog
  let k := i `k
  let hk := i `hk
  let h := i `h
  let blockName := fun (b : Nat) => i (Name.mkSimple s!"block_{b}")
  let mut cmds : Array Command := #[
    ← `(command| def $bytesI : List Nat := $(i (gen ++ `bytecode))),
    ← `(command| def $codeI : ByteArray := ⟨(($bytesI).map UInt8.ofNat).toArray⟩),
    ← `(command| def $baseI : Assemble.Cert := $baseT),
    ← `(command| def $cxI : CtxCert := { base := $baseI, ctxs := [$rows,*] }),
    ← `(command| def $progI : Assemble.Program := norm $(i pn)),
    ← `(command| theorem $(i `prog_length) : $(i `prog.blocks.length) = $(num n) := by decide +kernel),
    ← `(command| theorem $(i `bytes_eq) : Assemble.bytesOf $codeI = $bytesI := by decide +kernel),
    ← `(command| theorem $(i `bytes_length) : $(i `bytes.length) = $(num len) := by decide +kernel),
    ← `(command| theorem $(i `walkAt_ok) : (SolarTV.Assembly.walkAt $(num len) $(i `cx.base.offset) 0 $bytesI (Assemble.lower $progI $(i `cx.base))).isSome = true := by
        decide +kernel),
    ← `(command| theorem $(i `walk_ok) : (SolarTV.Assembly.walk (Assemble.bytesOf $codeI) $(i `cx.base.offset) 0 (Assemble.lower $progI $(i `cx.base))).isSome = true := by
        rw [$(i `bytes_eq):term, ← SolarTV.Assembly.walkAt_eq, List.drop_zero, $(i `bytes_length):term]
        exact $(i `walkAt_ok)),
    ← `(command| theorem $(i `rest_ok) : (decide ($(i `cx.base.top) % 32 = 0) && decide ($(i `cx.base.top) ≤ 2 ^ 200) &&
        decide ($(i `code.size) < 2 ^ 32) && decide (0 < $(i `cx.count) 0) && decide (($(i `cx.at) 0 0).need = 0)) = true := by
        decide +kernel)]
  for b in [0:n] do
    cmds := cmds.push (← `(command| theorem $(blockName b) :
        (List.range ($(i `cx.count) $(num b))).all (fun j => ctxOk $progI $cxI $(num b) j ($(i `prog.blocks.getD) $(num b) [])) = true := by
        decide +kernel))
  let alts ← (List.range n).toArray.mapM fun b =>
    `(Lean.Parser.Term.matchAltExpr| | $(num b), _ => $(blockName b))
  let last ← `(Lean.Parser.Term.matchAltExpr| | _ + $(num n), $h => absurd $h (by omega))
  let alts := alts.push last
  cmds := cmds ++ #[
    ← `(command| theorem $(i `blocks_ok) : ∀ $k:ident (_ : $k < $(i `prog.blocks.length)), (List.range ($(i `cx.count) $k)).all
        (fun j => ctxOk $progI $cxI $k j ($(i `prog.blocks.getD) $k [])) = true := by
        intro $k:ident $hk:ident
        rw [$(i `prog_length):term] at $hk:ident
        exact match $k:ident, $hk:ident with $alts:matchAlt*),
    ← `(command| theorem $(i `check_ok) : checkXB $progI $codeI $cxI = true :=
        checkXB_of_parts $(i `walk_ok) $(i `rest_ok) $(i `blocks_ok)),
    ← `(command| theorem $(i `not_call_free) : AssembleNoCall.callFree $codeI = false := by decide +kernel),
    ← `(command| theorem $(i `bytecode_run) ($(i `scope) : SolarTV.Call → Prop) ($(i `hagree) : AssembleCallPre.EcrecoverAgree) :
        ∀ env : SolidCore.Refinement.Shapes.TargetEnv, env.WF → ∀ gas, gas < 2 ^ 256 → ∀ call,
          $(i `scope) call → AssembleCallOpen.CalleesRunOpen env gas $codeI call →
          ∃ (o : SolarTV.Machine.Oracle) (W : SolidCore.Refinement.World), W.Open ∧
            AssembleCallOpen.Fits W ∧ AssembleCallOpen.RunWorld gas W ∧
            SolidCore.Refinement.CallsAgree o W ∧ RunOracle.CertOk $(i `cx.base) o ∧
            SolidCore.Refinement.Final.Within (SolarTV.evmirSem o) (AssembleCallOpen.ethLibIn env gas)
              $(i pn) $codeI (· = call) :=
        AssembleCallOpen.assembly_of_checkXB_norm_tab (p := $(i pn)) $(i `check_ok) [] (by simp)
          $(i `scope) $(i `hagree))]
  inNamespace ns.getId #[i `SolidCore.Refinement.Solar, i `SolidCore.Refinement.Solar.AssembleCtx] cmds
  checkAxioms (ns.getId ++ `bytecode_run)

end Certify.Stages
