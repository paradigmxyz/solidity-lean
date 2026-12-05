import Certify.Loop.Part.Common
import Certify.Loop.Cut

/-!
# `#certify loop_cut "<request>"`

The cut-point certificate of a loop function's loop, in the module `<name>.Loops.<fn>.Cut`
(imports: this module and the export's `<name>.gen.<C>.Stage0`). It defines
`<module>.Loops.<fn>.CutCert.cut` as `certify_loop_cut` does: the export's `stage0` (the
`stage_manifest`'s namespace) evaluated in the interpreter, the request's `loop_heads` document
(its body; read after its SHA-256 checks), the function's selector (the request's route) and its
argument words (the `interface` document). A refusal is recorded with class `generator_refused`.
-/

namespace Certify.Loop.Part

open Lean Elab Command Certify Schema

syntax (name := certifyLoopCutPart) "certify_loop_cut_part " str : command

elab_rules : command
  | `(certify_loop_cut_part $r) => loopPart "loop_cut" r.getString do
    let f ← loopFn
    let stage0 ← needConst ((← exportNs) ++ `stage0)
    let heads ← document Certify.Loop.Heads "loop_heads"
    let nargs ← argWords f.selector
    let m ← Certify.Loop.evalModule stage0
    -- The function by the exporter's names when the stage documents give them, else by the
    -- selector's dispatch (as loop_equiv does with and without its names).
    let names? ← mirNames?
    match Certify.Loop.cutOf m heads f.fn f.selector nargs names? with
    | .error r => refusePart r.step r.reason
    | .ok (_, c) =>
      let name := (← runNs) ++ `Loops ++ Name.mkSimple f.fn ++ `CutCert ++ `cut
      Certify.Loop.addDef name (mkConst ``Verify.LoopSource.Equiv.Cut)
        (Certify.Loop.cutExpr c) s!" The cut-point certificate of `{f.fn}`'s loop. "
      recordDecl name
      PartM.probe "cut" (Json.mkObj [("function", f.qualified), ("selector", f.selector), ("nargs", nargs)])

macro_rules | `(#certify loop_cut $r) => `(certify_loop_cut_part $r)

end Certify.Loop.Part
