import Certify.Tests.Footprint.Run.Flat.Final
import Certify.Tests.Footprint.Run.Nested.Final
import Certify.Audit.CheckFinal
import Certify.Audit.NonVacuity
import Certify.Tests.LeanRun
import Certify.Tests.Footprint.Run.CheckFinalMain

/-! # check-final on the Lean-built runs of Tok

The two runs of Certify/Tests/Footprint/Run/Docs.lean carried through the production parts
(`Run/<Flat|Nested>/*.lean`: the stages, the Lowering, the stage proofs and assembly, the spec
connection, the Shape, the Statement, the companion's `Satisfiable` in a module apart, the companion
and the final), then through check-final on their built modules, as `lake exe certify check-final`
runs it:

* each published statement is `Certify.Generic.ExpectedUnder P src spec runtimeBytes` with `P` the
  run's footprint premise (`CallFootprintSep 8192 [(transfer, [0], [0], [])]` for the flat mapping,
  `CallFootprintSep 8192 [(approve, [0], [], [1])]` for the mapping of mappings);
* the Shape part's `published` is `certifiedUnder_of_refines` applied to every hypothesis of the
  headline (the source shape and checks, the backend refinement, the end proof, the assembly check,
  the gas bound, the erasure table and rows, each function's condition, the export step and a valid
  call meeting the premise), each discharged for this program: a named, linked instance of all of
  them, with the three axioms;
* the companion `satisfiable` proves `Satisfiable` (`certify_sat%` of the statement, in its own
  module), and `NonVacuity.holds` accepts it;
* check-final (`Certify.Audit.CheckFinal.check`) accepts each run with its bytecode's hex (the
  fresh-byte gate, the final-theorem checks, the axiom audit and the non-vacuity companion), and
  `freshByteGate` passes on the statement value. check-final runs in a process of its own
  (CheckFinalMain.lean, `Certify.Tests.LeanRun`) under the cap this module builds under: it imports
  three environments, which in this module's process would come on top of its own imports;
* each premise is proved one keccak256 evaluation per kernel check (`footprint_sep`,
  Certify/SpecConnect/FootprintMemo.lean): the Shape's `published` and the final theorem use
  `callFootprintSep_of_memo`, and neither `callFootprintSep_of_check`, whose one kernel evaluation of
  the nested footprint needed more memory than the imports.

Refused: check-final with a hex whose last byte differs from the run's (by the fresh-byte gate), and
`freshByteGate` on it. -/

namespace Certify.Tests.Footprint.Run.Check

open Lean Meta

/-- A run: its name and its modules' root. -/
def runs : List (String × String) :=
  [("tok_flat", "Certify.Tests.Footprint.Run.Flat"), ("tok_nested", "Certify.Tests.Footprint.Run.Nested")]

/-- The run's hex: the bytecode its stage manifest names. -/
def hex : String := Certify.Tests.Footprint.Run.hexOf Certify.Tests.Footprint.Run.bytecode

/-- The hex with its last byte changed. -/
def staleHex : String := String.ofList (hex.toList.dropLast.dropLast) ++ (if hex.endsWith "f3" then "00" else "f3")

/-- check-final's result, as far as this test reads it. -/
structure Verdict where
  ok : Bool
  error : Option String := none
  deriving Lean.FromJson

/-- check-final on the run `name` (its modules under `root`, its proof module `root.Shape`) with
`hex`, in a process of its own (CheckFinalMain.lean): its exit code and its result, decoded once. -/
def checkFinal (name root hex : String) : IO (UInt32 × Verdict) := do
  let o ← Certify.Tests.LeanRun.leanRun "Certify/Tests/Footprint/Run/CheckFinalMain.lean"
    [name, root ++ ".Shape", hex, root]
  let some line := (o.stdout.splitOn "
").find? (·.startsWith "{")
    | throw (IO.userError s!"{name}: check-final printed no result (exit {o.exitCode}): {o.stderr}")
  let v ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Verdict))
  return (o.exitCode, v)

end Certify.Tests.Footprint.Run.Check

open Lean Meta Certify.Tests.Footprint.Run.Check in
-- Each statement is ExpectedUnder of the run's footprint premise, applied to the run's bytes.
/-- info: tok_flat: ExpectedUnder (SolidCore.Spec.CallFootprintSep 8192 [(2835717307, [0], [0], [])]) on Certified.tok_flat.Final.runtimeBytes
tok_nested: ExpectedUnder (SolidCore.Spec.CallFootprintSep 8192 [(157198259, [0], [], [1])]) on Certified.tok_nested.Final.runtimeBytes -/
#guard_msgs in
#eval show MetaM Unit from do
  for (name, _) in runs do
    let ns := ("Certified." ++ name ++ ".Final").toName
    let some (.defnInfo d) := (← getEnv).find? (ns ++ `Statement) | throwError "{name}: no statement"
    let claim := (d.value.consumeMData.getArg! 1).consumeMData
    unless claim.isAppOfArity ``Certify.Generic.ExpectedUnder 5 do throwError "{name}: the claim is not ExpectedUnder"
    IO.println s!"{name}: ExpectedUnder ({← ppExpr (claim.getArg! 1)}) on {← ppExpr (claim.getArg! 4)}"

open Lean Meta Certify.Tests.Footprint.Run.Check in
-- The published shape is the headline applied to every one of its hypotheses, and the final and
-- the companion rest on the three axioms only.
#eval show MetaM Unit from do
  for (name, _) in runs do
    let root := ("Certified." ++ name).toName
    let some (.thmInfo pub) := (← getEnv).find? (root ++ `Shape ++ `published) | throwError "{name}: no published"
    unless pub.value.getUsedConstants.contains ``Certify.SpecToBytecode.certifiedUnder_of_refines do
      throwError "{name}: published is not certifiedUnder_of_refines"
    -- Each premise one keccak256 evaluation per kernel check, not the whole check in one.
    let some (.thmInfo fin) := (← getEnv).find? (root ++ `Final ++ `final) | throwError "{name}: no final"
    for (what, v) in [("published", pub.value), ("final", fin.value)] do
      let used := v.getUsedConstants
      unless used.contains ``SolidCore.Spec.callFootprintSep_of_memo do
        throwError "{name}: {what} does not prove the premise by callFootprintSep_of_memo"
      if used.contains ``SolidCore.Spec.callFootprintSep_of_check then
        throwError "{name}: {what} proves the premise by callFootprintSep_of_check"
    for n in [root ++ `Shape ++ `published, root ++ `Final ++ `final, root ++ `Final ++ `satisfiable] do
      let axs ← collectAxioms n
      unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) && !axs.isEmpty do
        throwError "{n} depends on {axs}"

open Lean Meta Certify.Tests.Footprint.Run.Check in
-- The companions hold, and check-final accepts each run with its hex and refuses a stale one; the
-- fresh-byte gate on the statement value passes with the hex and refuses the stale hex.
/-- info: tok_flat: companion holds; check-final ok; stale hex refused (1); gate passes, stale refused
tok_nested: companion holds; check-final ok; stale hex refused (1); gate passes, stale refused -/
#guard_msgs in
#eval show MetaM Unit from do
  for (name, root) in runs do
    let ns := ("Certified." ++ name ++ ".Final").toName
    match ← Certify.Audit.NonVacuity.holds ns with
    | .ok _ => pure ()
    | .error (cls, why) => throwError "{name}: the companion is refused ({cls}): {why}"
    let (code, v) ← checkFinal name root hex
    unless code == 0 && v.ok do
      throwError "{name}: check-final refuses ({code}): {v.error}"
    let (code', v') ← checkFinal name root staleHex
    unless code' == 1 && !v'.ok && (v'.error.getD "").startsWith "fresh-byte gate:" do
      throwError "{name}: check-final does not refuse a stale hex by the fresh-byte gate ({code'}): {v'.error}"
    let some (.defnInfo d) := (← getEnv).find? (ns ++ `Statement) | throwError "{name}: no statement"
    let stmtMod := (root ++ ".Statement").toName
    if let some why := Certify.Audit.CheckFinal.freshByteGate (← getEnv) ns stmtMod d.value hex then
      throwError "{name}: the fresh-byte gate refuses: {why}"
    let stale := Certify.Audit.CheckFinal.freshByteGate (← getEnv) ns stmtMod d.value staleHex
    unless stale.isSome do throwError "{name}: the fresh-byte gate accepts a stale hex"
    IO.println s!"{name}: companion holds; check-final ok; stale hex refused ({code'}); gate passes, stale refused"
