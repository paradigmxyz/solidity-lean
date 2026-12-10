import Certify.Stages.Part
import Certify.Stages.Command

/-! # `#certify ctxgas "<request>"`: the checker with contexts and gas

The `CtxGas` module of a run (what tools/certify/gen_ctxgas.py wrote) as a part of `#certify`:
`certify_ctxgas G p` on the export's namespace `G` (the request's `stage_manifest`) and its final
EVM IR `p`, in namespace `G.CtxGas`, the namespace `#certify any_caller` reads. The certificate is
the request's `asm_cert` document of route `contexts` when it names one (read once, after its SHA-256
checks, into its typed value, which the declarations state; the file is not read again), else the
Lean port of the inference. Module plan (`lake exe certify modules`): `NAME.CtxGas`
imports this module, the export's `Manifest`, `Bytecode` and every stage module. -/

namespace Certify.Stages

open Lean Elab Command Schema

syntax "certify_ctxgas_part " str : command
elab_rules : command
  | `(certify_ctxgas_part $r) => runPart "ctxgas" r.getString do
    let gen ← manifestNamespace
    let ps ← programStages gen
    let some (some last) := ps.back?
      | throwError "{(Failure.json { kind := "input", message := "the final EVM IR is not in the environment" }).compress}"
    -- The asm_cert of route contexts: each document read once, its digest checked, typed at its
    -- version and bound to the request's final EVM IR and bytecode (`PartM.asmCerts`); the
    -- declarations state that value, never the file read again, and only for the program they check:
    -- the export's final EVM IR `last` and its bytecode (`exportAsmTarget`, class `asm_target`).
    let doc? ← match ((← PartM.asmCerts).filter (·.2.route == "contexts")).back? with
      | some (_, a) => pure (some (← liftFailure (a.toDocFor (← exportAsmTarget gen last.defn))))
      | none => pure none
    ctxGasOf gen last.short none (parseOpts #[]) doc?
    PartM.probe "certificate" (toJson (if doc?.isSome then "asm_cert" else "inferred"))
    recordTheorem (gen ++ `CtxGas ++ `check_ok)
    recordTheorem (gen ++ `CtxGas ++ `guarded_eq)
macro_rules | `(#certify ctxgas $r) => `(certify_ctxgas_part $r)

end Certify.Stages
