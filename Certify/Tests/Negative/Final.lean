import Certify.Negative.Final

/-! # `final_neg.sh`'s attacks on the published theorem, refused by `Final.check`

Each case builds, in a copy of this module's environment that is thrown away afterwards
(`withoutModifyingEnv`), a statement `Fx.Final.Statement := True ∧ True` and the declarations a
hostile proof module would leave, then prints the class of `check`'s refusal (`ok` for the
control). Nothing here is added to the module itself. -/

namespace Certify.Tests.Negative.Final

open Lean Elab Command Certify.Negative.Final

def tt : Expr := mkApp2 (mkConst ``And) (mkConst ``True) (mkConst ``True)
def ttProof : Expr := mkApp4 (mkConst ``And.intro) (mkConst ``True) (mkConst ``True) (mkConst ``True.intro) (mkConst ``True.intro)
def stmt : Name := `Fx.Final.Statement
def fin : Name := `Fx.Final.final

def thm (n : Name) (ty v : Expr) : Declaration := .thmDecl { name := n, levelParams := [], type := ty, value := v }
def dfn (n : Name) (ty v : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
def sorryOf (ty : Expr) : Expr := mkApp2 (mkConst ``sorryAx [.zero]) ty (mkConst ``Bool.false)

/-- Adds `d` through the kernel alone (no `declaration uses sorry` log for a `sorryAx` attack). -/
def addRaw (d : Declaration) : CoreM Unit := do
  match (← getEnv).toKernelEnv.addDecl {} d with
  | .ok k => setEnv (Environment.ofKernelEnv k)
  | .error e => throwError (e.toMessageData {})

/-- Adds the statement, then `attack`'s declarations (the proof module), and checks. -/
def run (attack : CoreM (Array Name)) (owned : Name → Bool := fun _ => true) : CoreM String :=
  withoutModifyingEnv do
    addDecl (dfn stmt (mkSort .zero) tt)
    let base := (← getEnv).toKernelEnv
    let replay ← attack
    match ← check (← getEnv) base { final := fin, statement := stmt, owned, replay } with
    | .ok () => return "ok"
    | .error r => return r.cls.name

/-- info: ok -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← run do addDecl (thm fin (mkConst stmt) ttProof); return #[fin])

/-- info: axiom_audit -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← run do addRaw (thm fin (mkConst stmt) (sorryOf (mkConst stmt))); return #[fin])

-- A vacuous specification's non-vacuity witness that is sorryAx.
/-- info: axiom_audit -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← run do
    addRaw (thm `Fx.Final.nonvacuous (mkConst ``True) (sorryOf (mkConst ``True)))
    addRaw (thm fin (mkConst stmt) (mkApp4 (mkConst ``And.intro) (mkConst ``True) (mkConst ``True)
      (mkConst `Fx.Final.nonvacuous) (mkConst ``True.intro)))
    return #[`Fx.Final.nonvacuous, fin])

/-- info: checker_refused -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← run (owned := fun n => n != `Fx.Final.Shapes.Certified) do
    addDecl (dfn `Fx.Final.Shapes.Certified (mkSort .zero) (mkConst ``True))
    addDecl (thm fin (mkConst stmt) ttProof)
    return #[`Fx.Final.Shapes.Certified, fin])

/-- info: checker_refused -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← run do
    addDecl (dfn `NegAlias.Statement (mkSort .zero) (mkConst ``True))
    addDecl (thm fin (mkConst `NegAlias.Statement) (mkConst ``True.intro))
    return #[`NegAlias.Statement, fin])

/-- info: checker_refused -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← run do addDecl (thm fin (mkConst ``True) (mkConst ``True.intro)); return #[fin])

/-- info: kernel_replay -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← run do
    withOptions (·.setBool `debug.skipKernelTC true) do
      addDecl (thm `NegProof.fake (mkConst ``False) (mkConst ``True.intro))
    addDecl (thm fin (mkConst stmt) (mkApp2 (mkConst ``False.elim [.zero]) (mkConst stmt) (mkConst `NegProof.fake)))
    return #[`NegProof.fake, fin])

end Certify.Tests.Negative.Final

-- The kernel's resource limits are no refusal of the declaration it was checking: the replay
-- reports them as `Refusal.resource` with the limit's class (round 8 reported every kernel error as
-- `Refusal.kernel`, a refusal, so the checker's memory running out was credited to the negative made for
-- the kernel replay); every other kernel error stays a refusal.
open Lean Certify.Negative.Final in
/-- info: deepRecursion: (some recursion_depth)
deterministicTimeout: (some timeout)
excessiveMemory: (some memory)
interrupted: (some infrastructure)
other: none
resource refusal: class memory -/
#guard_msgs in
#eval show CoreM Unit from do
  for (n, e) in [("deepRecursion", Kernel.Exception.deepRecursion), ("deterministicTimeout", .deterministicTimeout),
      ("excessiveMemory", .excessiveMemory), ("interrupted", .interrupted), ("other", .other "x")] do
    IO.println s!"{n}: {(kernelResource? e).map (·.name)}"
  let r := Refusal.resource `NegProof.fake .memory "(kernel) excessive memory consumption detected"
  IO.println s!"resource refusal: class {r.cls.name}"
