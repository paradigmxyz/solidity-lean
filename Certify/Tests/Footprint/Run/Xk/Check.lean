import Certify.Tests.Footprint.Run.Flat.Final
import Certify.Tests.Footprint.Run.Xk.Final
import Certify.Audit.CheckFinal
import Certify.Audit.NonVacuity
import Certify.Tests.LeanRun
import Certify.Tests.Footprint.Run.CheckFinalMain

/-! # The run with known contexts, end to end

`tok_xk` (Certify/Tests/Footprint/Run/Docs.lean) is the flat run with the `asm_cert` of the route
`knownContexts` (`AssembleCtxKnown.checkXK`) in place of the loop checker's, carried through the
production parts (`Run/Xk/*.lean`) and check-final:

* the Shape's `published` is `certifiedUnderXK_of_refines` applied to every hypothesis of the
  headline, the assembly hypothesis `check_ok` the kernel's evaluation of `checkXK` on the exact
  bytecode and the gas bound `gas_le` on `gasBoundL cx.base N`; never the loop checker's theorem;
* the headline statements are unchanged: the Shape's `published`, `nonvacuous`, the final
  `Statement` and `final` of `tok_xk` are the flat run's (the loop checker's), constant for constant
  once the run's namespace is renamed, but for the gas bound, which is the certificate's own: the
  checker with known contexts' `gasBoundL cx.base N` (6851006) where the loop checker's is
  `gasBoundL cert N` (6630006);
* the companion holds, check-final accepts the run with its hex and refuses a stale one;
* the theorems the route adds with no instance in the run's proof (`compiledXK_of_refines`,
  `certifiedXK_of_refines`, `certifiedGhostXK_of_refines`) have their non-vacuity companions here:
  every hypothesis instantiated at this run's program, checks and certificate (the spec theorems on
  a bundle with no function spec), kernel-checked, with the three axioms. -/

namespace Certify.Tests.Footprint.Run.Xk.Check

open Lean Meta

/-- The run's hex: the bytecode its stage manifest names. -/
def hex : String := Certify.Tests.Footprint.Run.hexOf Certify.Tests.Footprint.Run.bytecode

/-- The hex with its last byte changed. -/
def staleHex : String := String.ofList (hex.toList.dropLast.dropLast) ++ (if hex.endsWith "f3" then "00" else "f3")

/-- check-final's result, as far as this test reads it. -/
structure Verdict where
  ok : Bool
  error : Option String := none
  deriving Lean.FromJson

/-- check-final on the run `name` (its modules under `root`) with `hex`, in a process of its own
(Certify/Tests/Footprint/Run/CheckFinalMain.lean): its exit code and its result. -/
def checkFinal (name root hex : String) : IO (UInt32 × Verdict) := do
  let o ← Certify.Tests.LeanRun.leanRun "Certify/Tests/Footprint/Run/CheckFinalMain.lean"
    [name, root ++ ".Shape", hex, root]
  let some line := (o.stdout.splitOn "\n").find? (·.startsWith "{")
    | throw (IO.userError s!"{name}: check-final printed no result (exit {o.exitCode}): {o.stderr}")
  let v ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Verdict))
  return (o.exitCode, v)

/-- The constant `n` of the run `tok_xk` renamed into the flat run's namespace. -/
def toFlat (n : Name) : Name :=
  match n.components with
  | `Certified :: `tok_xk :: rest => rest.foldl (· ++ ·) (`Certified ++ `tok_flat)
  | _ => n

/-- `e` with every constant of the run `tok_xk` renamed into the flat run's namespace, and its gas
bound `gx` (the checker with known contexts') written as the flat run's `gf` (the loop checker's). -/
def renameFlat (gx gf : Nat) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (toFlat n) us)
    | .lit (.natVal k) => if k == gx then some (.lit (.natVal gf)) else none
    | _ => none

end Certify.Tests.Footprint.Run.Xk.Check

open Lean Meta Certify.Tests.Footprint.Run.Xk.Check in
-- The published shape is the route's headline, through the checker with known contexts.
/-- info: published: certifiedUnderXK_of_refines; check_ok: checkXK; gas_le: gasBoundL cx.base -/
#guard_msgs in
#eval show MetaM Unit from do
  let root := `Certified.tok_xk
  let some (.thmInfo pub) := (← getEnv).find? (root ++ `Shape ++ `published) | throwError "no published"
  let used := pub.value.getUsedConstants
  unless used.contains ``Certify.SpecToBytecode.certifiedUnderXK_of_refines do
    throwError "published is not certifiedUnderXK_of_refines"
  if used.contains ``Certify.SpecToBytecode.certifiedUnder_of_refines then
    throwError "published uses the loop checker's theorem"
  let some ck := (← getEnv).find? (root ++ `Shape ++ `check_ok) | throwError "no check_ok"
  unless ck.type.getUsedConstants.contains ``SolidCore.Refinement.Solar.AssembleCtxKnown.checkXK do
    throwError "check_ok is not checkXK's"
  let some gl := (← getEnv).find? (root ++ `Shape ++ `gas_le) | throwError "no gas_le"
  unless gl.type.getUsedConstants.contains ``SolidCore.Refinement.Solar.AssembleCtx.CtxCert.base do
    throwError "gas_le is not on the base of the certificate with contexts"
  IO.println "published: certifiedUnderXK_of_refines; check_ok: checkXK; gas_le: gasBoundL cx.base"

open Lean Meta Certify.Tests.Footprint.Run.Xk.Check in
-- The headline statements are the flat run's, constant for constant, but for the gas bound: the
-- checker with known contexts' (gasBoundL cx.base at the final EVM IR's fuel) in place of the loop
-- checker's.
/-- info: gas bound: 6851006 (the loop checker's run: 6630006)
Shape.published: the flat run's
Shape.nonvacuous: the flat run's
Final.Statement: the flat run's
Final.final: the flat run's -/
#guard_msgs in
#eval show MetaM Unit from do
  let gx ← IO.ofExcept Certify.Tests.Footprint.Run.xkGas
  let gf ← IO.ofExcept Certify.Tests.Footprint.Run.gasNeed
  unless gx == (← IO.ofExcept Certify.Tests.Footprint.Run.ctxGasNeed) do
    throwError "the run's gas bound {gx} is not the checker with known contexts' gas"
  IO.println s!"gas bound: {gx} (the loop checker's run: {gf})"
  for (n, value) in [(`Shape ++ `published, false), (`Shape ++ `nonvacuous, false),
      (`Final ++ `Statement, true), (`Final ++ `final, false)] do
    let some x := (← getEnv).find? (`Certified.tok_xk ++ n) | throwError "tok_xk: no {n}"
    let some f := (← getEnv).find? (`Certified.tok_flat ++ n) | throwError "tok_flat: no {n}"
    let (ex, ef) := if value then (x.value!, f.value!) else (x.type, f.type)
    unless renameFlat gx gf ex == ef do
      throwError "{n}: tok_xk's is not the flat run's:{indentExpr ex}\nvs{indentExpr ef}"
    IO.println s!"{n}: the flat run's"

open Lean Meta Certify.Tests.Footprint.Run.Xk.Check in
-- The companion holds and check-final accepts the run, and refuses a stale hex; the final, the
-- companion and the published shape rest on the three axioms only.
/-- info: tok_xk: companion holds; check-final ok; stale hex refused (1) -/
#guard_msgs in
#eval show MetaM Unit from do
  let ns := `Certified.tok_xk.Final
  match ← Certify.Audit.NonVacuity.holds ns with
  | .ok _ => pure ()
  | .error (cls, why) => throwError "the companion is refused ({cls}): {why}"
  let (code, v) ← checkFinal "tok_xk" "Certify.Tests.Footprint.Run.Xk" hex
  unless code == 0 && v.ok do throwError "check-final refuses ({code}): {v.error}"
  let (code', v') ← checkFinal "tok_xk" "Certify.Tests.Footprint.Run.Xk" staleHex
  unless code' == 1 && !v'.ok do throwError "check-final does not refuse a stale hex ({code'}): {v'.error}"
  for n in [`Certified.tok_xk.Shape.published, `Certified.tok_xk.Final.final, `Certified.tok_xk.Final.satisfiable] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) && !axs.isEmpty do
      throwError "{n} depends on {axs}"
  IO.println s!"tok_xk: companion holds; check-final ok; stale hex refused ({code'})"

/-! ## Non-vacuity companions of the route's theorems -/

namespace Certify.Tests.Footprint.Run.Xk.Check

open SolidCore.Refinement SolidCore.Refinement.Solar SolarTV

/-- A bundle with no function spec: the spec theorems' tables and conditions are then empty. -/
def emptyB : SolidCore.Spec.Bundle :=
  { spec := { name := "Tok", fns := [], invariants := [], ghosts := [], specs := [] }, fuel := 1 }

/-- `compiledXK_of_refines` with every hypothesis instantiated at this run. -/
theorem compiledXK_of_refines_nonvacuous : ∃ G, ∃ c, Certified.tok_xk.Lowering.contract? = .ok c ∧
    Shapes.Compiled (solidCore Certified.tok_xk.Lowering.fuel) c Certified.tok_xk.Shape.code (Shapes.genericValid Certified.tok_xk.Lowering.fns Certified.tok_xk.Lowering.storageLit)
      (fun _ => G) :=
  ⟨_, Certify.SpecToBytecode.compiledXK_of_refines (fuel := Certified.tok_xk.Lowering.fuel) (mirFuel := Certified.tok_xk.Lowering.mirFuel)
    (core := Certified.tok_xk.Lowering.coreLit) (m := Certified.tok_xk.gen.Tok.stage0) (fns := Certified.tok_xk.Lowering.fns) Certified.tok_xk.Lowering.shape_eq
    (by decide) Certified.tok_xk.Lowering.check_stage0 Certified.tok_xk.Lowering.checkValue_stage0
    (Certify.SpecToBytecode.Chain.Runs.refines (Certified.tok_xk.Shape._aux.runs Shapes.oracle) _) Certified.tok_xk.Shape.ends Certified.tok_xk.Shape.check_ok
    Certified.tok_xk.Shape.gas_le (by decide)⟩

/-- `certifiedXK_of_refines` with every hypothesis instantiated at this run, on `emptyB`. -/
theorem certifiedXK_of_refines_nonvacuous : ∃ G, ∃ c, Certified.tok_xk.Lowering.contract? = .ok c ∧
    Shapes.Certified (solidCore Certified.tok_xk.Lowering.fuel) c Certified.tok_xk.Shape.code (Shapes.genericValid Certified.tok_xk.Lowering.fns Certified.tok_xk.Lowering.storageLit)
      (Shapes.bundleAllowed emptyB Shapes.ctxOfCall) (Shapes.bundlePost emptyB Shapes.ctxOfCall (fun _ g => g))
      (fun _ => G) :=
  ⟨_, Certify.SpecToBytecode.certifiedXK_of_refines (fuel := Certified.tok_xk.Lowering.fuel) (mirFuel := Certified.tok_xk.Lowering.mirFuel)
    (core := Certified.tok_xk.Lowering.coreLit) (m := Certified.tok_xk.gen.Tok.stage0) (fns := Certified.tok_xk.Lowering.fns) (b := emptyB)
    (step := fun _ g => g) (entries := []) Certified.tok_xk.Lowering.shape_eq
    (by decide) Certified.tok_xk.Lowering.check_stage0 Certified.tok_xk.Lowering.checkValue_stage0
    (Certify.SpecToBytecode.Chain.Runs.refines (Certified.tok_xk.Shape._aux.runs Shapes.oracle) _) Certified.tok_xk.Shape.ends Certified.tok_xk.Shape.check_ok
    Certified.tok_xk.Shape.gas_le (by decide) rfl trivial (fun _ h => absurd h List.not_mem_nil)⟩

/-- `certifiedGhostXK_of_refines` with every hypothesis instantiated at this run, on `emptyB`. -/
theorem certifiedGhostXK_of_refines_nonvacuous : ∃ G, ∃ c, Certified.tok_xk.Lowering.contract? = .ok c ∧
    Shapes.Certified (solidCore Certified.tok_xk.Lowering.fuel) c Certified.tok_xk.Shape.code (Shapes.genericValid Certified.tok_xk.Lowering.fns Certified.tok_xk.Lowering.storageLit)
      (Shapes.bundleAllowed emptyB Shapes.ctxOfCall)
      (Shapes.bundlePost emptyB Shapes.ctxOfCall (Shapes.exportStep emptyB)) (fun _ => G) :=
  ⟨_, Certify.SpecToBytecode.certifiedGhostXK_of_refines (fuel := Certified.tok_xk.Lowering.fuel) (mirFuel := Certified.tok_xk.Lowering.mirFuel)
    (core := Certified.tok_xk.Lowering.coreLit) (m := Certified.tok_xk.gen.Tok.stage0) (fns := Certified.tok_xk.Lowering.fns) (b := emptyB)
    (entries := []) Certified.tok_xk.Lowering.shape_eq
    (by decide) Certified.tok_xk.Lowering.check_stage0 Certified.tok_xk.Lowering.checkValue_stage0
    (Certify.SpecToBytecode.Chain.Runs.refines (Certified.tok_xk.Shape._aux.runs Shapes.oracle) _) Certified.tok_xk.Shape.ends Certified.tok_xk.Shape.check_ok
    Certified.tok_xk.Shape.gas_le (by decide) rfl trivial⟩

/-- info: 'Certify.Tests.Footprint.Run.Xk.Check.compiledXK_of_refines_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledXK_of_refines_nonvacuous

/-- info: 'Certify.Tests.Footprint.Run.Xk.Check.certifiedXK_of_refines_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedXK_of_refines_nonvacuous

/-- info: 'Certify.Tests.Footprint.Run.Xk.Check.certifiedGhostXK_of_refines_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedGhostXK_of_refines_nonvacuous

end Certify.Tests.Footprint.Run.Xk.Check
