import Lean
import Certify.Rec.Cuts.Infer

/-!
# The recursive cut-point inference's report

`lake exe certify rec-cuts` (`Certify/Rec/Cuts/Cli.lean`) imports this module with the stage modules at
run time and evaluates `cliReportUnsafe` (`cliReport`'s implementation) in the interpreter, so the executable links no proof library:
it evaluates the first lowered MIR stage and the stages A and B (full constant names) and runs the
inference of `certify_rec_cuts` (`Infer.lean`) on them, giving the recursive function, its call
sites, each EVM IR side's entry, return blocks and frames, and the measure, as one JSON record, or
the refusal record `{"ok":false,"step":"rec_cuts","reason":...}`, or a usage error.
-/

namespace Certify.Rec.Cuts

open Lean

def siteJson (s : Site) : Json := toJson [s.1, s.2.1, s.2.2]

def symJson : Sym → Json
  | .ret => "ret"
  | .v n => s!"v{n}"

def EvmView.toJson (v : EvmView) : Json :=
  Json.mkObj [("entry", v.entry), ("entry_layout", Json.arr (v.entryLayout.map symJson).toArray),
    ("ret", Json.arr (v.ret.map fun (s, r) => Json.arr #[siteJson s, r]).toArray),
    ("below", Json.arr (v.below.map fun (s, b) => Json.arr #[siteJson s, Json.arr (b.map symJson).toArray]).toArray)]

/-- The inference on evaluated stages: `a?`/`b?` are each side's EVM IR program, or none for
lowered MIR (with its module in `mirA?`/`mirB?`). The order of checks is `certify_rec_cuts`'s. -/
def inferStage (pass : String) (input : Input) (stage0 : MirModule)
    (a b : String) (mirA? mirB? : Option MirModule)
    (evmA? evmB? : Option SolarTV.EVM.Program.Program) : InferM Json := do
  let sh ← shape pass stage0 input.names
  for m? in [mirA?, mirB?] do
    if let some m := m? then
      if (← shape pass m input.names) != sh then
        unsupported s!"{pass}: the recursion's call sites differ across the pass"
  if evmB?.isSome && input.schedule.isNone then
    unsupported s!"{pass}: no Schedule.json from the exporter"
  let view (d : String) (prog : SolarTV.EVM.Program.Program) : InferM EvmView := do
    let some ids := input.idsOf? d | unsupported s!"{pass}: no block numbers of {d}"
    unless ids.length == prog.blocks.length do
      unsupported s!"{pass}: the block numbers of {d} do not match its blocks"
    EvmView.make pass ids input.schedule.get! sh
  let va? ← evmA?.mapM (view a)
  let vb? ← evmB?.mapM (view b)
  let (mp?, w) ← measure pass ([va?, vb?].filterMap id) sh
  if let (some va, some vb) := (va?, vb?) then
    unless va.entryLayout == vb.entryLayout do
      unsupported s!"{pass}: the recursive function's entry layout differs across the pass"
  return Json.mkObj [("ok", true), ("step", "rec_cuts"), ("pass", pass), ("F", sh.F),
    ("sites", Json.arr (sh.sites.map siteJson).toArray), ("outer", Json.arr (sh.outer.map siteJson).toArray),
    ("measure", toJson mp?), ("w", w),
    ("view_a", (va?.map EvmView.toJson).getD .null), ("view_b", (vb?.map EvmView.toJson).getD .null)]

/-- A usage error record. -/
def usageJson (msg : String) : Json :=
  Json.mkObj [("ok", false), ("error", "usage"), ("message", msg)]

/-- The record `rec-cuts` prints for the stage constants `s0`, `a`, `b` of `env` and the
input document's text read from `inputPath`. -/
unsafe def cliReportUnsafe (env : Environment) (s0 a b inputPath inputText : String) : Json :=
  match (Json.parse inputText >>= fromJson? : Except String Input) with
  | .error e => usageJson s!"{inputPath}: {e}"
  | .ok input => Id.run do
    let opts : Options := {}
    let mirTy := Lean.mkConst ``SolarTV.MIR.Lowered.Module
    let evmTy := Lean.mkConst ``SolarTV.EVM.Program.Program
    let evalMir (n : Name) : Except String MirModule :=
      env.evalConstCheck MirModule opts ``SolarTV.MIR.Lowered.Module n
    let evalEvm (n : Name) : Except String SolarTV.EVM.Program.Program :=
      env.evalConstCheck SolarTV.EVM.Program.Program opts ``SolarTV.EVM.Program.Program n
    let side (n : Name) : Except String (Option MirModule × Option SolarTV.EVM.Program.Program) := do
      let some ci := env.find? n | throw s!"unknown constant {n}"
      if ci.type == mirTy then return (some (← evalMir n), none)
      if ci.type == evmTy then return (none, some (← evalEvm n))
      throw s!"{n} is neither a lowered MIR module nor an EVM IR program"
    let res : Except String (InferM Json) := do
      let stage0 ← evalMir s0.toName
      let (ma, ea) ← side a.toName
      let (mb, eb) ← side b.toName
      let bd := a.toName.getString! |> fun _ => b.toName.getString!
      return inferStage (input.passOf bd) input stage0 a.toName.getString! bd ma mb ea eb
    match res with
    | .error e => usageJson e
    | .ok (.error r) => r.toJson
    | .ok (.ok j) => j

@[implemented_by cliReportUnsafe, inherit_doc cliReportUnsafe]
opaque cliReport (env : Environment) (s0 a b inputPath inputText : String) : Json

end Certify.Rec.Cuts
