import Certify.Frontend.Translate

/-! Regression tests at the solc-AST boundary. A call resolved by declaration ID
must not be re-resolved by its erased parameter type. No compiler output or
specification enters these tests. -/

namespace Certify.Tests.Bindings
open Certify.Frontend

private def fn (id : Int) (vis := "internal") (virt := false) (ovr := Node.null) : Node :=
  let params := Node.obj { nodeType := .str "ParameterList" } (.parameterList (.list #[]))
  let body := Node.obj { nodeType := .str "Block" } (.block (.list #[]))
  .obj { nodeType := .str "FunctionDefinition", id := .of id, name := .str "f" }
    (.functionDefinition (.str "function") (.str vis) (.str "pure") (.bool virt)
      params params (.list #[]) body ovr)

private def scope (id : Int) (fs : Array Node) (bases : Array Int := #[]) : Node :=
  let bs := bases.map fun base =>
    Node.obj { nodeType := .str "InheritanceSpecifier" }
      (.inheritanceSpecifier (.obj { nodeType := .str "IdentifierPath", referencedDeclaration := .of base } .none) .null)
  .obj { nodeType := .str "ContractDefinition", id := .of id }
    (.contractDefinition (.list fs) (.list bs) (.str "contract") (.bool false))

private def ref (id : Scalar) (name := "f") : Node :=
  .obj { nodeType := .str "Identifier", name := .str name, referencedDeclaration := id } .none

private def family := #[scope 1 #[fn 19], scope 2 #[fn 44] #[1]]

private def tags : M (Option String × Option String × String × String) := do
  let base := ref (.of (19 : Int))
  let member := Node.obj { nodeType := .str "MemberAccess", referencedDeclaration := .of (44 : Int) }
    (.memberAccess (ref (.of (-1 : Int)) "super") (.str "f"))
  let ctx : Ctx := { staticOverloads := ← Bindings.index 64 (.list (family ++ #[base, member])) }
  let a ← Translate.functionDecl ctx 64 (fn 19)
  let b ← Translate.functionDecl ctx 64 (fn 44)
  let .ident x ← Translate.exprOf ctx 64 base | fail "not an identifier"
  let .member (.ident "super") y ← Translate.exprOf ctx 64 member | fail "not a member"
  return (a.name, b.name, x, y)

#guard tags.toOption == some (some "f#19", some "f#44", "f#19", "f#44")

private def size (nodes : Array Node) : Option Nat :=
  ((Bindings.index 64 (.list nodes)).map fun keys => keys.size).toOption

-- Equal spellings in unrelated contracts, and a diamond reaching the same declaration twice.
#guard size #[scope 1 #[fn 19], scope 2 #[fn 44]] == some 0
#guard size #[scope 1 #[fn 19], scope 2 #[] #[1], scope 3 #[] #[1], scope 4 #[] #[2,3]] == some 0
#guard size #[scope 1 #[fn 19, fn 44 "private"]] == some 2
-- Externally visible and dynamically dispatched slots retain their source names.
#guard size #[scope 1 #[fn 19, fn 44 "public"]] == some 0
#guard size #[scope 1 #[fn 19, fn 44 "internal" true]] == some 0
#guard size #[scope 1 #[fn 19, fn 44 "internal" false (.obj {} .none)]] == some 0

#guard size #[scope 1 #[fn 19, fn 19]] == none
#guard size (family.push (ref .null)) == none
#guard size (family.push (ref (.bool true))) == none
#guard size (family.push (ref (.of (19 : Int)) "wrong")) == none
#guard size (family.push (ref .null "f#19")) == none
#guard size (family.push (.obj { id := .of (19 : Int) } .none)) == none
#guard (do
  let keys ← Bindings.index 64 (.list family)
  Bindings.resolve keys (.of (19 : Int)) "wrong").toOption == none

end Certify.Tests.Bindings
