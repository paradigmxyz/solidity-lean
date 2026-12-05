import Certify.Loop.Resources

/-! `certify_loop_resources` writes its module inside `namespace N`, where a name resolves to a
declaration of `N` (or of a namespace around it) before the one it means. The module names its
inputs from the root (`codeCmd`, `_root_.<prog>`), and after elaborating it checks that its
statement is over them (`namesProblem`). Controls, on the inputs `G.prog` and `G.bytecode` and a
shadow `S.<the input's full name>` declared in the module namespace `S` beforehand:

* round 8's `code` (`⟨(<bytecode>.map UInt8.ofNat).toArray⟩`, unrooted) elaborated in `S` is the
  shadow's bytes (fail-first); `codeCmd`'s is the input's, exactly `codeValue`, and the kernel
  checks it is the input's bytes and not the shadow's;
* `namesProblem` accepts a module whose statement is over the inputs, and refuses one whose `code`
  is round 8's under the shadow, one whose statement names the shadow program, one that reaches a
  declaration of its namespace it did not write, and one that reaches a declaration of the
  namespace around it. -/

namespace Certify.Tests.Loop.ResourcesRoot

open Lean Elab Command Certify.Loop.Resources

set_option linter.dupNamespace false

namespace G

def prog : Nat := 7

def bytecode : List Nat := [0x5f, 0x5f, 0xfd]

end G

def progN : Name := `Certify.Tests.Loop.ResourcesRoot.G.prog
def bytecodeN : Name := `Certify.Tests.Loop.ResourcesRoot.G.bytecode

/-- The shadows, in the module namespaces `S` and `T`, under the inputs' full names. -/
def S.Certify.Tests.Loop.ResourcesRoot.G.bytecode : List Nat := [0x00]
def S.Certify.Tests.Loop.ResourcesRoot.G.prog : Nat := 8
def T.Certify.Tests.Loop.ResourcesRoot.G.bytecode : List Nat := [0x00]
def T.Certify.Tests.Loop.ResourcesRoot.G.prog : Nat := 8

/-- A declaration of the module namespace `U`, and one of the namespace around the modules. -/
def U.helper : Nat := 1
def helper2 : Nat := 2

set_option hygiene false in
/-- Round 8's `code` declaration (`Resources.lean` at ef318b232). -/
def round8Code (bytecode : Name) : MacroM Command := do
  let bc := mkIdent (bytecode ++ `map)
  `(command| abbrev code : ByteArray := ⟨($bc UInt8.ofNat).toArray⟩)

/-- Elaborates `cmds` in the namespace `ns` (relative to this one), as the command does, and gives
the namespace in full and `namesProblem` of the result. -/
def module (ns : Name) (cmds : Array Command) : CommandElabM (Name × Option String) := do
  let env0 ← getEnv
  elabCommand (← `(command| namespace $(mkIdent ns)))
  let full ← getCurrNamespace
  for c in cmds do elabCommand c
  elabCommand (← `(command| end $(mkIdent ns)))
  return (full, namesProblem env0 (← getEnv) full progN bytecodeN false)

/-- The value of `ns.code`. -/
def codeOf (full : Name) : CommandElabM Expr := do
  let some (.defnInfo d) := (← getEnv).find? (full ++ `code) | throwError "no {full ++ `code}"
  return d.value

def outcome : Option String → String
  | none => "accepted"
  | some w => s!"refused: {w}"

set_option hygiene false in
/-- info: round 8's code in S names the shadow Certify.Tests.Loop.ResourcesRoot.S.Certify.Tests.Loop.ResourcesRoot.G.bytecode: true, the input: false
---
info: round 8's code in S: refused: code: its value is not the bytes of Certify.Tests.Loop.ResourcesRoot.G.bytecode
---
info: codeCmd's code in T names the shadow: false, the input: true, is codeValue: true
---
info: codeCmd's module in T, over the inputs: accepted
---
info: a statement over the shadow program: refused: premises: its statement does not name the program Certify.Tests.Loop.ResourcesRoot.G.prog
---
info: a statement that reaches U.helper: refused: Certify.Tests.Loop.ResourcesRoot.U.Valid reaches Certify.Tests.Loop.ResourcesRoot.U.helper, a declaration the module did not write, under its namespace Certify.Tests.Loop.ResourcesRoot.U
---
info: a statement that reaches helper2: refused: Certify.Tests.Loop.ResourcesRoot.V.Valid reaches Certify.Tests.Loop.ResourcesRoot.helper2, a declaration the module did not write, under its namespace Certify.Tests.Loop.ResourcesRoot.V -/
#guard_msgs in run_cmd do
  let stmts : Array Command := #[
    ← `(command| theorem premises : _root_.Certify.Tests.Loop.ResourcesRoot.G.prog = 7 ∧ code = code := ⟨rfl, rfl⟩),
    ← `(command| theorem resources_evmir : _root_.Certify.Tests.Loop.ResourcesRoot.G.prog = 7 ∧ code = code := ⟨rfl, rfl⟩)]
  let shadowB := `Certify.Tests.Loop.ResourcesRoot.S.Certify.Tests.Loop.ResourcesRoot.G.bytecode
  -- round 8: the unrooted code in S
  let (s, ps) ← module `S (#[← liftMacroM (round8Code bytecodeN)] ++ stmts)
  let cs ← (·.getUsedConstants) <$> codeOf s
  logInfo m!"round 8's code in S names the shadow {shadowB}: {cs.contains shadowB}, the input: {cs.contains bytecodeN}"
  logInfo m!"round 8's code in S: {outcome ps}"
  -- the rooted code in T
  let shadowT := `Certify.Tests.Loop.ResourcesRoot.T.Certify.Tests.Loop.ResourcesRoot.G.bytecode
  let (t, pt) ← module `T (#[← liftMacroM (codeCmd bytecodeN false)] ++ stmts)
  let v ← codeOf t
  logInfo m!"codeCmd's code in T names the shadow: {v.getUsedConstants.contains shadowT}, the input: {v.getUsedConstants.contains bytecodeN}, is codeValue: {dropMData v == codeValue bytecodeN}"
  logInfo m!"codeCmd's module in T, over the inputs: {outcome pt}"
  -- a statement over the shadow program (round 8's unrooted prog), in W
  let (_, pw) ← module `W #[← liftMacroM (codeCmd bytecodeN false),
    ← `(command| def Certify.Tests.Loop.ResourcesRoot.G.prog : Nat := 8),
    ← `(command| theorem premises : Certify.Tests.Loop.ResourcesRoot.G.prog = 8 ∧ code = code := ⟨rfl, rfl⟩),
    ← `(command| theorem resources_evmir : Certify.Tests.Loop.ResourcesRoot.G.prog = 8 ∧ code = code := ⟨rfl, rfl⟩)]
  logInfo m!"a statement over the shadow program: {outcome pw}"
  -- a definition the module wrote that reaches U.helper, written before the module
  let reach : Array Command := #[← liftMacroM (codeCmd bytecodeN false),
    ← `(command| def Valid : Prop := helper = 1 ∨ helper2 = 2),
    ← `(command| theorem premises : (_root_.Certify.Tests.Loop.ResourcesRoot.G.prog = 7 ∧ code = code) ∨ Valid := .inl ⟨rfl, rfl⟩),
    ← `(command| theorem resources_evmir : _root_.Certify.Tests.Loop.ResourcesRoot.G.prog = 7 ∧ code = code := ⟨rfl, rfl⟩)]
  let (_, pu) ← module `U reach
  logInfo m!"a statement that reaches U.helper: {outcome pu}"
  -- in V, `helper` is not declared: the same text without it
  let (_, pv) ← module `V #[← liftMacroM (codeCmd bytecodeN false),
    ← `(command| def Valid : Prop := helper2 = 2),
    ← `(command| theorem premises : (_root_.Certify.Tests.Loop.ResourcesRoot.G.prog = 7 ∧ code = code) ∨ Valid := .inl ⟨rfl, rfl⟩),
    ← `(command| theorem resources_evmir : _root_.Certify.Tests.Loop.ResourcesRoot.G.prog = 7 ∧ code = code := ⟨rfl, rfl⟩)]
  logInfo m!"a statement that reaches helper2: {outcome pv}"

/-! The kernel's view of the two `code`s: round 8's in `S` is the shadow's bytes, `codeCmd`'s in `T`
the input's. -/

example : S.code = ⟨(S.Certify.Tests.Loop.ResourcesRoot.G.bytecode.map UInt8.ofNat).toArray⟩ := rfl
example : S.code ≠ ⟨(G.bytecode.map UInt8.ofNat).toArray⟩ := by decide +kernel
example : T.code = ⟨(G.bytecode.map UInt8.ofNat).toArray⟩ := rfl
example : T.code ≠ ⟨(T.Certify.Tests.Loop.ResourcesRoot.G.bytecode.map UInt8.ofNat).toArray⟩ := by decide +kernel

end Certify.Tests.Loop.ResourcesRoot

