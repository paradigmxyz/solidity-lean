import Certify.Translation.Batch

/-!
# Kernel controls on a real translation

Supply a small checked-addition contract, or a creation request as described
in `creationCases`. The same empty
kernel must accept its normal proof and prove that the checker returns false on
each changed subject. This tests the equations behind the CLI, not the diagnostic
probe. In particular only one *interior* EVM row is changed. A comparison of the
source to the first and last programs and runtime alone would not detect that.

A negative equation means rejection by this checker, not inequivalence of programs.
This test does not run as part of the translation command.
-/

namespace Certify.Translation.Controls
open Lean Meta SolidCore.Refinement.Universal SolarTV.EVM.Program

private def changeAdd : Instr → Instr
  | .op (.stack .add) => .op (.stack .sub)
  | other => other

/-- The second EVM program in the middle of the path is the first changed
EVM row after scheduling. We require it to contain an addition. -/
private def changeRow : Bool → List Row → Except String (List Row)
  | _, [] => throw "need a scheduled program and a non-final EVM pass"
  | true, .evm p :: rest => do
    unless p.blocks.any (·.any fun
      | .op (.stack .add) => true
      | _ => false) do throw "the first EVM pass has no addition"
    return .evm ⟨p.blocks.map (·.map changeAdd)⟩ :: rest
  | false, .evm p :: rest => do return .evm p :: (← changeRow true rest)
  | flag, .mir m :: rest => do return .mir m :: (← changeRow flag rest)

def mutations (s : Subject) : Except String (List (String × Subject)) := do
  let middle ← changeRow false s.w.path.middle
  let other := { s.w.path with middle }
  return [
    ("interior pass", { s with w := { s.w with path := other } }),
    ("empty interface", { s with abi := [] }),
    ("repeated selector", { s with abi := s.abi ++ s.abi }),
    ("truncated bytes", { s with bytes := s.bytes.extract 0 (s.bytes.size - 1) }),
    ("no source fuel", { s with w := { s.w with fuel := 0 } }),
    ("no block fuel", { s with w := { s.w with blocks := 0 } }),
    ("zero gas", { s with bound := some 0 })]

open Verify.Lifecycle

/-- Identify semantic controls, not crashes: the modified frame must still
return, within budget. Exactly one of its observations must disagree with
the source. This is test-case selection only. The kernel separately checks
that the *whole* deployment checker rejects each selected input. -/
private def difference (d : SolidCore.Solidity.Source.State) (code : ByteArray) (x : CreationInput) :
    Option String := do
  let some (out, ws, gas, lg) := Creation.run x.bytes CreationInput.fuel Creation.initCfg | none
  guard (gas ≤ 10000000)
  match out.toList == code.data.toList, Creation.keysOk ws d.storage.toList,
      Creation.obsLogs lg == CreationInput.logs d with
  | true, false, true => some "initial storage"
  | true, true, false => some "constructor event"
  | false, true, true => some "returned runtime"
  | _, _, _ => none

/-- Use a constructor writing a nonzero argument, emitting a non-anonymous
event and returning embedded runtime code. Find the instruction sites, not
a particular name, source file, PC, hash or compiler revision. -/
private def creationCases (s : Subject) (x : CreationInput) :
    Except String (List (String × CreationInput)) := do
  let .ok c := SolidCore.Solidity.TypeCheck.CheckedInput.contract s.unit s.contract | throw "source"
  let some (.returned d _) := x.source c | throw "constructor"
  let mut cases : Array (String × CreationInput) := #[]
  for h : i in [0:x.init.size] do
    let b := x.init[i]
    -- Replace DUP1 by PUSH0, flip an event topic or the tail of
    -- embedded code. Keep the offsets and executable size unchanged.
    let pos := if b == 0x7f && i + 1 < x.init.size then i + 1 else i
    unless b == 0x80 || b == 0x7f || i + 1 == x.init.size do continue
    let v := if b == 0x80 then 0x5f else x.init[pos]! ^^^ 1
    let bad := { x with init := x.init.set! pos v }
    if let some label := difference d s.bytes bad then
      unless cases.any (·.1 == label) do cases := cases.push (label, bad)
    if cases.size == 3 then break
  unless cases.size == 3 do throw "could not isolate storage, event and returned code"
  return ("constructor arity", { x with words := 0 :: x.words }) :: cases.toList

private def pair (ns stmt thm : Name) (type proof : Expr) : MetaM Unit := do
  addDecl (.defnDecl {
    name := ns ++ stmt, levelParams := [], type := mkSort .zero, value := type,
    hints := .regular (getMaxHeight (← getEnv) type + 1), safety := .safe })
  addDecl (.thmDecl { name := ns ++ thm, levelParams := [], type := mkConst (ns ++ stmt), value := proof })

def controls (i : Input) : MetaM Unit := withOptions (Elab.async.set · false) do
  let s ← IO.ofExcept (subject i)
  let (cases, extra) ← match i.creation with
    | none => pure (← IO.ofExcept (mutations s), [])
    | some x => pure ([], ← IO.ofExcept (creationCases s x))
  let good := `Translation.Original
  let ns := `Translation.Challenge
  let hashes ← signatureTables good s i.signatures
  emit good s hashes i.creation
  let mut ty := mkConst (good ++ `Statement)
  let mut proof := mkConst (good ++ `final)
  for (label, bad) in cases, j in [0:cases.length] do
    let root := (ns ++ `negative).appendIndexAfter (j + 1)
    let decision ← viaTables root hashes (mkConst ``Bool)
      (mkApp (mkConst ``Subject.check) (subjectExpr bad)) (mkConst ``Bool.false)
    let eq ← inferType decision
    proof := mkApp4 (mkConst ``And.intro) ty eq proof decision
    ty := mkApp2 (mkConst ``And) ty eq
    IO.eprintln s!"checked rejection: {label}"
  for (label, bad) in extra, j in [0:extra.length] do
    let root := (ns ++ `creation).appendIndexAfter (j + 1)
    let decision ← viaTables root hashes (mkConst ``Bool)
      (mkApp2 (mkConst ``Subject.installCheck) (subjectExpr s) (creationExpr bad))
      (mkConst ``Bool.false)
    let eq ← inferType decision
    proof := mkApp4 (mkConst ``And.intro) ty eq proof decision
    ty := mkApp2 (mkConst ``And) ty eq
    IO.eprintln s!"checked rejection: {label}"
  pair ns `Statement `final ty proof
  pair ns `Satisfiable `satisfiable (mkConst (good ++ `Satisfiable)) (mkConst (good ++ `satisfiable))
  let p ← IO.ofExcept (Audit.Replay.plan (← getEnv) (ns ++ `final) (ns ++ `Statement) none none)
  let expected := { Binding.fromInput i s.w.fuel s.w.blocks s.w.activation false with root := good }
  let (exit, log, _) ← Audit.Replay.runShardChecking p 0 1 fun find => do
    expected.check find
    for (label, bad) in cases do
      let changed := { expected with literal := subjectExpr bad }
      if (changed.check find).isOk then throw s!"substituted subject accepted: {label}"
    if let some x := i.creation then
      let wrong := { x with words := x.words.map (· + 1) }
      let swaps := none :: some wrong :: extra.map fun v => some v.2
      for altered in swaps do
        let changed := { expected with creation := creationOptionExpr altered }
        if (changed.check find).isOk then throw "substituted or omitted creation accepted"
    -- A genuine proof and a genuine statement still cannot justify each
    -- other's types, even if a producer recomputes every outer digest.
    for (a, b) in [(`final, `satisfiable), (`Statement, `Satisfiable), (`Satisfiable, `Statement)] do
      let swapped := fun n => if n == good ++ a then find (good ++ b) else find n
      if (expected.check swapped).isOk then throw s!"substitution accepted: {a}"
    if (expected.check (fun n => if n == good ++ `satisfiable then none else find n)).isOk then
      throw "missing companion accepted"
  unless exit == 0 do throwError "{log}"
  IO.println log
  IO.println s!"CONTROL {i.request}: genuine proof and {cases.length + extra.length} negative equations replayed"

end Certify.Translation.Controls

open Lean Certify.Translation

def main (args : List String) : IO Unit := do
  let [file, hash] := args | throw (IO.userError "usage: Controls.lean REQUEST SHA256")
  let i ← Certify.Translation.read file hash
  let env ← Certify.Audit.importEnv #[`Certify.Translation.Install, `Certify.Translation.Parts,
    `SolidCore.Refinement.KernelCopies, `SolidCore.Refinement.KernelTable, `Verify.VC.KernelIdx]
  let ctx : Core.Context := {
    fileName := "<controls>", fileMap := default,
    maxHeartbeats := 10000000 * 1000, initHeartbeats := ← IO.getNumHeartbeats, maxRecDepth := 16000 }
  let _ ← (Meta.MetaM.run' (Controls.controls i)).toIO ctx { env }
