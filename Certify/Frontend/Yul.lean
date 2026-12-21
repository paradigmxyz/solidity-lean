import Certify.Frontend.Ast
import SolidCore.Solidity.Ast

/-!
# Inline assembly from solc's typed tree

Decode the fragment of `SolidCore.Solidity.Yul`, using solc's reference at
*each occurrence*, not the spelling of a name. Require a bijection between
external occurrences and reference records. The later independent type check
also checks Yul scope, full-word locals, storage slots and scratch initialization.
A block may still be outside symbolic execution; translation is not a proof.
-/

namespace Certify.Frontend
open SolidCore.Solidity

namespace Translate

/-- Python's `int(value, 0)` for a Yul number literal: decimal (no leading zeros) or `0x` hex. -/
def pyIntBase0? (s : String) : Option Nat :=
  if s.startsWith "0x" || s.startsWith "0X" then
    let h := (s.drop 2).toString
    if !h.isEmpty && h.all Char.isHexDigit then
      some (h.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - '0'.toNat
        else (c.toLower.toNat - 'a'.toNat + 10))) 0)
    else none
  else match digits? s with
    | some n => if s.length > 1 && s.startsWith "0" && n != 0 then none else some n
    | none => none

end Translate

namespace Inline
private structure Reference where
  id : Int
  name : String
  slot : Bool
  constant : Bool

/-- A reference is consumed exactly once. The same declaration at different
locations shares one external index, in order of first use. -/
private structure Refs where
  pending : Std.HashMap String Reference := {}
  used : Array Reference := #[]
  seen : Std.HashSet String := {}

private abbrev Read := StateT Refs M

private def reject (msg : String) : Read α :=
  throw { kind := "translate", message := "inline assembly: " ++ msg }

/-- Bind to the declaration named by solc and check the suffix at the occurrence.
Do not turn a narrow Solidity value into a clean stack word. -/
private def references (ctx : Ctx) (rs : Node) : M Refs := do
  let some entries := rs.list? | fail "inline assembly: malformed externalReferences"
  let mut refs : Refs := {}
  for entry in entries do
    let .obj _ (.externalReference d off sl (.str src) size suffix) := entry
      | fail "inline assembly: malformed external reference"
    let some id := d.int? | fail "inline assembly: missing declaration"
    let some v := ctx.decls[id]? | fail "inline assembly: unknown variable declaration"
    let .str name := v.name | fail "inline assembly: unnamed declaration"
    unless !name.isEmpty && !src.isEmpty && !refs.pending.contains src do
      fail "inline assembly: missing name or duplicate source span"
    let slot := sl.isTrue
    unless size.int? == some 1 && !off.truthy &&
        (suffix == .null || suffix == .str (if slot then "slot" else "")) do
      fail s!"inline assembly: unsupported width or suffix at {name}"
    unless slot || (v.constant.isTrue && v.typeIdentifier == some "t_uint256") ||
        (!v.stateVariable.truthy && !v.constant.truthy &&
          v.typeIdentifier.any (["t_uint256", "t_int256", "t_bytes32"].contains ·)) do
      fail s!"inline assembly: {name} is not a full-word local or uint256 constant"
    refs := { refs with pending := refs.pending.insert src { id, name, slot, constant := v.constant.isTrue } }
  return refs

private def identifier (n : Node) (assigning : Bool) : Read Yul.Target := do
  let .obj h (.yulIdentifier (.str src)) := n | reject "expected an identifier"
  let .str name := h.name | reject "missing identifier name"
  if src.isEmpty || name.isEmpty then reject "empty identifier or source span"
  let s ← get
  if s.seen.contains src then reject "duplicate identifier source span"
  let some r := s.pending[src]? | do
    set { s with seen := s.seen.insert src }
    if name.contains '.' then reject s!"missing external reference for {name}"
    return .var name
  unless name == (if r.slot then r.name ++ ".slot" else r.name) do
    reject s!"declaration does not match {name}"
  if assigning && (r.slot || r.constant) then reject s!"cannot assign to {name}"
  let i := s.used.findIdx (fun a => a.name == r.name && a.slot == r.slot)
  if let some prev := s.used[i]? then
    unless prev.id == r.id do reject s!"ambiguous external reference {name}"
  set { s with
    pending := s.pending.erase src
    seen := s.seen.insert src
    used := if i < s.used.size then s.used else s.used.push r }
  return .ext i

private def literal (n : Node) : Read Nat := do
  let .obj _ (.yulLiteral (.str k) (.str "") (.str v)) := n | reject "expected a word literal"
  match k, v with
  | "bool", "true" => return 1
  | "bool", "false" => return 0
  | "number", s =>
    let some m := Translate.pyIntBase0? s | reject s!"malformed number {s}"
    if m ≥ 2 ^ 256 then reject "number is not a word"
    return m
  | _, _ => reject s!"unsupported {k} literal"

/-- Use the same names, arities and number of results as the source semantics. -/
private def builtins : List Yul.Op :=
  [.add, .sub, .mul, .div, .mod, .lt, .gt, .eq, .iszero, .and, .or, .xor, .not,
   .shl, .shr, .byte, .sload, .sstore, .mload, .mstore, .keccak256, .calldataload,
   .caller, .sdiv, .smod, .slt, .sgt, .sar, .signextend, .addmod, .mulmod]

private def expr : Nat → Bool → Node → Read Yul.Expr
  | 0, _, _ => throw depthRefusal
  | fuel + 1, word, n => do
    match n with
    | .obj _ (.yulFunctionCall fn args) =>
      let .obj h (.yulIdentifier (.str src)) := fn | reject "expected a builtin"
      let .str name := h.name | reject "unnamed builtin"
      if (← get).pending.contains src then reject s!"external name {name} is not a builtin"
      let some op := builtins.find? (·.name == name) | reject s!"unsupported builtin {name}"
      let some xs := args.list? | reject s!"missing arguments of {name}"
      unless op.arity == xs.length && op.returnsWord == word do reject s!"wrong arity or use of {name}"
      return .call op (← xs.mapM (expr fuel true))
    | .obj _ (.yulLiteral ..) =>
      unless word do reject "literal in statement position"
      return .lit (← literal n)
    | .obj _ (.yulIdentifier ..) =>
      unless word do reject "identifier in statement position"
      match ← identifier n false with
      | .var x => return .var x
      | .ext i => return .ext i
    | _ => reject s!"unsupported expression {n.typeRepr}"

mutual

private def block : Nat → Node → Read (List Yul.Stmt)
  | 0, _ => throw depthRefusal
  | fuel + 1, .obj _ (.yulBlock (.list stmts)) => stmts.toList.mapM (stmt fuel)
  | _ + 1, _ => reject "expected a Yul block"

private def stmt : Nat → Node → Read Yul.Stmt
  | 0, _ => throw depthRefusal
  | fuel + 1, n => do
    match n with
    | .obj _ (.yulLet vars init) =>
      let some [.obj h (.yulTypedName (.str ""))] := vars.list? | reject "expected exactly one let variable"
      let .str x := h.name | reject "missing let variable"
      if x.isEmpty then reject "empty let variable"
      let v ← if init.isNull then pure none else some <$> expr fuel true init
      return .letVar x v
    | .obj _ (.yulAssignment vars value) =>
      let some [lhs] := vars.list? | reject "expected exactly one assignment target"
      return .assign (← identifier lhs true) (← expr fuel true value)
    | .obj _ (.yulExpr e) => return .expr (← expr fuel false e)
    | .obj _ (.yulBlock ..) => return .block (← block fuel n)
    | .obj _ (.yulIf cond b) => return .ifStmt (← expr fuel true cond) (← block fuel b)
    | .obj _ (.yulSwitch e (.list cases)) =>
      let c ← expr fuel true e
      if cases.isEmpty then reject "empty switch"
      let mut out := #[]
      let mut dflt := none
      for arm in cases do
        let .obj _ (.yulCase pattern b) := arm | reject "expected a switch case"
        if dflt.isSome then reject "default must be last"
        if pattern.str? == some "default" then dflt := some (← block fuel b)
        else
          let k ← literal pattern
          if out.any (fun p : Nat × List Yul.Stmt => p.1 == k) then reject "duplicate case"
          out := out.push (k, ← block fuel b)
      return .switch c out.toList dflt
    | .obj _ (.yulFor pre cond post b) =>
      return .forLoop (← block fuel pre) (← expr fuel true cond) (← block fuel post) (← block fuel b)
    | _ =>
      if n.isNode "YulBreak" then return .brk
      if n.isNode "YulContinue" then return .cont
      reject s!"unsupported statement {n.typeRepr}"

end

/-- Translate one assembly block, without allowing a partially decoded tree. -/
def translate (ctx : Ctx) (fuel : Nat) (n : Node) : M Stmt := do
  let .obj _ (.inlineAssembly flags ast rs) := n | fail "expected inline assembly"
  unless !flags.truthy || flags == .compound "[\"memory-safe\"]" do
    fail "inline assembly: unsupported flags"
  let (body, r) ← (block fuel ast).run (← references ctx rs)
  unless r.pending.isEmpty do fail "inline assembly: unused external reference"
  return .yul (r.used.toList.map fun ref => (.ident ref.name, ref.slot)) body

end Inline
end Certify.Frontend
