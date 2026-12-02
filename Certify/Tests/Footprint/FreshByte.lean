import Certify.Tests.Footprint.Statement
import Certify.Audit.CheckFinal

/-! # The fresh-byte gate on the footprint statements

check-final's fresh-byte gate (`Certify.Audit.CheckFinal.freshByteGate`) on the statement values
Certify/Tests/Footprint/Statement.lean declares, from their statement module, with the hex those
statements bind (`00`, the one byte `runtimeBytes` is):

* `TokFlat` and `TokNested`, whose claim is `Certify.Generic.ExpectedUnder P src spec runtimeBytes`
  (each call's footprint premise `P`), pass, as `TokPing`'s `Generic.Expected` does;
* refused: a hex other than the bound bytes (`01`); the claim's shape applied to another byte list
  than the bound `runtimeBytes`, the other run's `runtimeBytes` (the same one byte, another constant),
  with the claim still naming its own (`ExpectedUnder P src spec other ∧ runtimeBytes = runtimeBytes`);
  and a claim that names `runtimeBytes` but applies no certified shape;
* `TokWide`, whose `runtimeBytes` is `[256]` (written by hand in the statement module), is refused as
  malformed (form), not stale, with hex `00` and with `ff`;
* `TokOdd`, whose `runtimeBytes` is the numeral `0` under an inline instance that makes it `1`
  (the kernel's byte), is refused as form, not a canonical literal, with hex `00` and with `01`. -/

namespace Certify.Tests.Footprint.FreshByte

open Lean Meta

/-- The module that declares the statements. -/
def stmtMod : Name := `Certify.Tests.Footprint.Statement

/-- The statement value of the run `ns`, with its claim (second conjunct) replaced by `edit`. -/
def statementWith (ns : Name) (edit : Expr → MetaM Expr := pure) : MetaM Expr := do
  let some (.defnInfo d) := (← getEnv).find? (ns ++ `Statement) | throwError "{ns}: no statement"
  let v := d.value.consumeMData
  unless v.isAppOfArity ``And 2 do throwError "{ns}: the statement is not a conjunction"
  return mkApp2 (mkConst ``And) (v.getArg! 0) (← edit (v.getArg! 1))

/-- The gate's verdict on the statement value `sval` of `ns` with `hex`. -/
def verdict (ns : Name) (sval : Expr) (hex : String) : MetaM String := do
  return match Certify.Audit.CheckFinal.freshByteGate (← getEnv) ns stmtMod sval hex with
    | none => "passes"
    | some why => s!"refused: {why}"

/-- `ExpectedUnder`'s byte argument (index 4, after `ws`, the premise, the source and the spec)
replaced by the run `other`'s `runtimeBytes`, the claim still naming the run `ns`'s:
`ExpectedUnder P src spec other.runtimeBytes ∧ ns.runtimeBytes = ns.runtimeBytes`. -/
def otherBytes (ns other : Name) (claim : Expr) : MetaM Expr := do
  let claim := claim.consumeMData
  unless claim.isAppOfArity ``Certify.Generic.ExpectedUnder 5 do
    throwError "the claim is not ExpectedUnder of five arguments: {claim}"
  let rb := mkConst (ns ++ `runtimeBytes)
  return mkApp2 (mkConst ``And)
    (mkAppN claim.getAppFn (claim.getAppArgs.set! 4 (mkConst (other ++ `runtimeBytes)))) (← mkEq rb rb)

/-- A claim that names `runtimeBytes` and applies no certified shape: `runtimeBytes = runtimeBytes`. -/
def noShape (ns : Name) (_ : Expr) : MetaM Expr := do
  let rb := mkConst (ns ++ `runtimeBytes)
  mkEq rb rb

end Certify.Tests.Footprint.FreshByte

open Certify.Tests.Footprint.FreshByte in
/-- info: Certified.TokFlat.Final 00: passes
Certified.TokNested.Final 00: passes
Certified.TokPing.Final 00: passes -/
#guard_msgs in
#eval show Lean.Meta.MetaM Unit from do
  for ns in [`Certified.TokFlat.Final, `Certified.TokNested.Final, `Certified.TokPing.Final] do
    IO.println s!"{ns} 00: {← verdict ns (← statementWith ns) "00"}"

open Certify.Tests.Footprint.FreshByte in
/-- info: Certified.TokFlat.Final 01: refused: Certified.TokFlat.Final.runtimeBytes (1 bytes) is not the 1 bytes this run emitted
Certified.TokNested.Final 01: refused: Certified.TokNested.Final.runtimeBytes (1 bytes) is not the 1 bytes this run emitted
Certified.TokFlat.Final other bytes: refused: a certified shape in the claim is applied to Certified.TokNested.Final.runtimeBytes, not Certified.TokFlat.Final.runtimeBytes
Certified.TokNested.Final other bytes: refused: a certified shape in the claim is applied to Certified.TokFlat.Final.runtimeBytes, not Certified.TokNested.Final.runtimeBytes
Certified.TokFlat.Final no shape: refused: the claim applies no certified shape (Shapes.Certified, Functional, Compiled, OpenFunctional, Generic.TranslationAt, CertifiedAt, Expected or ExpectedUnder) to the bytes
Certified.TokNested.Final no shape: refused: the claim applies no certified shape (Shapes.Certified, Functional, Compiled, OpenFunctional, Generic.TranslationAt, CertifiedAt, Expected or ExpectedUnder) to the bytes -/
#guard_msgs in
#eval show Lean.Meta.MetaM Unit from do
  for ns in [`Certified.TokFlat.Final, `Certified.TokNested.Final] do
    IO.println s!"{ns} 01: {← verdict ns (← statementWith ns) "01"}"
  for (ns, other) in [(`Certified.TokFlat.Final, `Certified.TokNested.Final),
      (`Certified.TokNested.Final, `Certified.TokFlat.Final)] do
    IO.println s!"{ns} other bytes: {← verdict ns (← statementWith ns (otherBytes ns other)) "00"}"
  for ns in [`Certified.TokFlat.Final, `Certified.TokNested.Final] do
    IO.println s!"{ns} no shape: {← verdict ns (← statementWith ns (noShape ns)) "00"}"

open Certify.Tests.Footprint.FreshByte in
/-- The gate's verdict says whether it refused the bytes themselves (stale, the stale-byte refusal
check-final records as `fresh_byte_gate`) or anything else (the statement's form, `statement_form`):
a hex other than the bound bytes is stale; a form mutation is form, with the bound hex and with
another, since the bytes are compared last (round 8 compared them first, and recorded every refusal
of the gate as `fresh_byte_gate`, so a form mutation with stale bytes was credited to the stale-byte
negative). -/
def staleOf (ns : Lean.Name) (sval : Lean.Expr) (hex : String) : Lean.Meta.MetaM String := do
  return match Certify.Audit.CheckFinal.freshByteVerdict (← Lean.getEnv) ns stmtMod sval hex with
    | none => "passes"
    | some (stale, _) => if stale then "bytes" else "form"

open Certify.Tests.Footprint.FreshByte in
/-- info: Certified.TokFlat.Final 00: passes
Certified.TokFlat.Final 01: bytes
Certified.TokFlat.Final other bytes 00: form
Certified.TokFlat.Final other bytes 01: form
Certified.TokFlat.Final no shape 00: form
Certified.TokFlat.Final no shape 01: form
Certified.TokFlat.Final not hex: form -/
#guard_msgs in
#eval show Lean.Meta.MetaM Unit from do
  let ns := `Certified.TokFlat.Final
  let s ← statementWith ns
  let o ← statementWith ns (otherBytes ns `Certified.TokNested.Final)
  let n ← statementWith ns (noShape ns)
  IO.println s!"{ns} 00: {← staleOf ns s "00"}"
  IO.println s!"{ns} 01: {← staleOf ns s "01"}"
  IO.println s!"{ns} other bytes 00: {← staleOf ns o "00"}"
  IO.println s!"{ns} other bytes 01: {← staleOf ns o "01"}"
  IO.println s!"{ns} no shape 00: {← staleOf ns n "00"}"
  IO.println s!"{ns} no shape 01: {← staleOf ns n "01"}"
  IO.println s!"{ns} not hex: {← staleOf ns s "zz"}"

open Certify.Tests.Footprint.FreshByte in
/-- info: Certified.TokWide.Final 00: form
Certified.TokWide.Final ff: form
Certified.TokWide.Final 00: refused: Certified.TokWide.Final.runtimeBytes has an entry outside 0..255 (256), so it is not a byte list -/
#guard_msgs in
#eval show Lean.Meta.MetaM Unit from do
  let ns := `Certified.TokWide.Final
  let s ← statementWith ns
  IO.println s!"{ns} 00: {← staleOf ns s "00"}"
  IO.println s!"{ns} ff: {← staleOf ns s "ff"}"
  IO.println s!"{ns} 00: {← verdict ns s "00"}"

open Certify.Tests.Footprint.FreshByte in
/-- info: Certified.TokOdd.Final 00: form
Certified.TokOdd.Final 01: form
Certified.TokOdd.Final 00: refused: Certified.TokOdd.Final.runtimeBytes is not a list of canonical Nat literals -/
#guard_msgs in
#eval show Lean.Meta.MetaM Unit from do
  let ns := `Certified.TokOdd.Final
  let s ← statementWith ns
  IO.println s!"{ns} 00: {← staleOf ns s "00"}"
  IO.println s!"{ns} 01: {← staleOf ns s "01"}"
  IO.println s!"{ns} 00: {← verdict ns s "00"}"
