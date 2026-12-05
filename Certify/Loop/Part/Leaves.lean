import Certify.Loop.Part.Obl
import Certify.Loop.Leaves

/-!
# `#certify loop_leaves "<request>"`

The module `<name>.Loops.<fn>.Leaves` (imports: this module, the export's `Stage0`,
`<name>.Loops.<fn>.Cut` and `<name>.Source`) writes the function's `loop_leaves` document
(`Certify.Loop.Leaves`) beside the request's report, as
`<report dir>/<module>.loop_leaves.json`, for the driver's invariant inference; it adds no
declaration. The route decides the leaves' tree: `loopErasure` the erased tree, `while` the while
erasure's; the `while` route also writes the source loop's document (`while source`, with its header)
as `<report dir>/<module>.source.loop_leaves.json`. A refusal of the checks (`cut.check is none`, `whileData`'s reasons) is recorded with
class `generator_refused`.
-/

namespace Certify.Loop.Part

open Lean Elab Command Certify Schema
open Certify.Loop.Leaves (LoopLeaves)

/-- Where a module's `loop_leaves` document goes: beside its report (`suffix` `loop_leaves`, or
`source.loop_leaves` for the while route's source loop). -/
def leavesPath (module : Name) (suffix : String := "loop_leaves") : PartM System.FilePath := do
  let c ← read
  let base := (c.dir / c.req.report).parent.getD c.dir
  return base / s!"{module}.{suffix}.json"

syntax (name := certifyLoopLeavesPart) "certify_loop_leaves_part " str : command
elab_rules : command
  | `(certify_loop_leaves_part $r) => loopPart "loop_leaves" r.getString do
    let f ← loopFn
    let inp ← oblInputs f
    let fnT := Syntax.mkStrLit f.qualified
    let some loop := f.route.loop? | refusePart "input" s!"{f.qualified}: not a loop route"
    let loopT := Certify.Loop.numTerm loop
    let t ← match f.route with
      | .loopErasure _ => `(Certify.Loop.Leaves.erasure $(inp.stage0) $(inp.cut) ($(inp.contract))
          $(Certify.Loop.numTerm inp.sel) $(Certify.Loop.numTerm inp.nargs) $(Certify.Loop.numTerm inp.fuel) (some $fnT)
          $loopT)
      | .while _ => `(Certify.Loop.Leaves.while $(inp.stage0) $(inp.cut) ($(inp.contract))
          $(Certify.Loop.numTerm inp.sel) $(Certify.Loop.numTerm inp.nargs) $(Certify.Loop.numTerm inp.fuel) (some $fnT)
          $loopT)
      | _ => refusePart "input" s!"{f.qualified}: not a loop route"
    let step := match f.route with | .while _ => "while" | _ => "obligations"
    match ← evalTerm (Except String LoopLeaves) (← `(Except String Certify.Loop.Leaves.LoopLeaves)) t with
    | .error why => refusePart step why
    | .ok body =>
      let p ← leavesPath (← getEnv).mainModule
      writeDocument p "loop_leaves" (toJson body)
      PartM.probe "loop_leaves" (Json.mkObj [("path", toString p), ("function", f.qualified),
        ("entry", body.entry.size), ("iteration", body.iteration.size)])
      if let .while _ := f.route then
        let ts ← `(Certify.Loop.Leaves.whileSource $(inp.stage0) $(inp.cut) ($(inp.contract))
          $(Certify.Loop.numTerm inp.sel) $(Certify.Loop.numTerm inp.nargs) $(Certify.Loop.numTerm inp.fuel) (some $fnT)
          $loopT)
        match ← evalTerm (Except String LoopLeaves) (← `(Except String Certify.Loop.Leaves.LoopLeaves)) ts with
        | .error why => refusePart "while" why
        | .ok src =>
          let ps ← leavesPath (← getEnv).mainModule "source.loop_leaves"
          writeDocument ps "loop_leaves" (toJson src)
          PartM.probe "loop_leaves_source" (Json.mkObj [("path", toString ps), ("function", f.qualified),
            ("names", toJson (src.header.map (·.names)))])
macro_rules | `(#certify loop_leaves $r) => `(certify_loop_leaves_part $r)

end Certify.Loop.Part
