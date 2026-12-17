import SolidCore.Solidity.Checked

/-!
An argument in a base specifier is not a method body. The name of the
base is visible but its unqualified functions are not. In either position
a base-qualified call must be available for internal dispatch.
-/

namespace SolidCore.Solidity.Tests.BaseArguments

private def fn (vis : Visibility) : ContractItem :=
  .function
    { name := some "two", visibility := some vis, mutability := .pure,
      returns := [{ ty := .uint 256 }],
      body := some (.block [.returnValues (some (.literal (.number "2")))]) }

private def qualified (name : String) : Expr := .member (.typeName (.user ⟨[name]⟩)) "two"

private def accepts (vis : Visibility) (target : Expr) (actual : List Arg := []) : Bool :=
  let ctor := ContractItem.function
    { kind := .constructor, params := [{ ty := .uint 256 }],
      body := some (.block []) }
  let call := Expr.call target actual
  let items := [
    SourceItem.contract { name := "Other", items := [fn .public_] },
    SourceItem.contract { name := "A", items := [ctor, fn vis] },
    SourceItem.contract { name := "Child", bases := [{ base := ⟨["A"]⟩, args := [.positional call] }] }]
  (TypeCheck.checkSourceUnit? ⟨items⟩).isSome

#guard accepts .public_ (qualified "A")
#guard accepts .internal_ (qualified "A")
#guard !accepts .private_ (qualified "A")
#guard !accepts .external_ (qualified "A")
#guard !accepts .public_ (qualified "Other")
#guard !accepts .public_ (.ident "two")
#guard !accepts .public_ (qualified "A") [.positional (.literal (.number "1"))]

-- Constructor-only helpers must be reachable even if the runtime never
-- mentions them. Dispatch statically to A.two, not the override returning 9.
private def installed : Bool := Id.run do
  let ctor : ContractItem := .function
    { kind := .constructor, params := [{ name := some "v", ty := .uint 256 }],
      body := some (.block [.expr (.assign (.ident "x") .assign (.ident "v"))]) }
  let some f := (match fn .public_ with | .function decl => some decl | _ => none)
    | return false
  let base : ContractDecl :=
    { name := "A", items := [.stateVar { name := "x", ty := .uint 256 }, ctor,
        .function { f with virtual := true }] }
  let overrideFn :=
    { f with
      override? := some {}
      body := some (.block [.returnValues (some (.literal (.number "9")))]) }
  let call := Expr.call (qualified "A") []
  let child : ContractDecl :=
    { name := "Child", bases := [{ base := ⟨["A"]⟩, args := [.positional call] }],
      items := [.function overrideFn] }
  let u : SourceUnit := ⟨[.contract base, .contract child]⟩
  let .ok c := TypeCheck.CheckedInput.contract u "Child" | return false
  match c.constructFrom? 512 Source.State.empty 1 0 [] with
  | some (.returned d _) => return d.storage.toList == [(0, 2)]
  | _ => return false

#guard installed

-- Inline initialization that reads storage written by an earlier constructor
-- is observably different across the two Solidity initialization orders.
private def inheritedValue (order : Executable.InitializationOrder) : Option Nat := do
  let x : ContractItem := .stateVar
    { name := "x", ty := .uint 256, init := some (.literal (.number "42")) }
  let init : ContractItem := .function
    { kind := .constructor, body := some (.block [
        .expr (.assign (.ident "x") .assign (.literal (.number "17")))]) }
  let y : ContractItem := .stateVar
    { name := "y", ty := .uint 256, init := some (.ident "x") }
  let u : SourceUnit := ⟨[
    .contract { name := "A", items := [x, init] },
    .contract { name := "B", bases := [{ base := ⟨["A"]⟩ }], items := [y] }]⟩
  let c ← (TypeCheck.CheckedInput.contract u "B").toOption
  let .returned d _ ← c.constructWithContext? 512 c.core.context Source.State.empty 1 0 [] order
    | none
  return d.loadSlot 1

#guard inheritedValue .legacy == some 42
#guard inheritedValue .perContract == some 17

end SolidCore.Solidity.Tests.BaseArguments
