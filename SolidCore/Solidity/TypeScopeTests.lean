import SolidCore.Solidity.Checked

/-! Test the ABI of the executable checked contract, not just the independently
typechecked surface. Both must resolve type names in the declaring scope. -/

namespace SolidCore.Solidity.Tests.TypeScopes
open Source.ABI

private def accept (name : String) (path : List String) : ContractItem :=
  .function
    { name := some name, visibility := some .external_,
      params := [{ name := some "x", ty := .user ⟨path⟩ }], body := some (.block []) }

private def has (items : List SourceItem) (name : String) (signatures : List String) : Bool :=
  match TypeCheck.CheckedInput.contract (SourceUnit.mk items) name with
  | .error _ => false
  | .ok c =>
    let found := c.core.functions.filterMap (·.selector?)
    found.length == signatures.length && signatures.all fun sig => found.contains (selectorFromSignature sig)

private def sibling : SourceItem := .contract
  { name := "I", kind := .interface,
    items := [.enumDecl { name := "T", cases := ["A", "B"] }] }

private def consumer : SourceItem := .contract
  { name := "C",
    items := [accept "raw" ["T"], accept "choice" ["I", "T"]] }

private def value : SourceItem := .freeUserValueType { name := "T", underlying := .uint 256 }

#guard has [sibling, value, consumer] "C" ["raw(uint256)", "choice(uint8)"]
#guard has [consumer, sibling, value] "C" ["raw(uint256)", "choice(uint8)"]
#guard has [sibling, .contract {name := "T"}, consumer] "C" ["raw(address)", "choice(uint8)"]

-- A sibling's bare alias cannot leak; an inherited type is still in scope.
private def parent : SourceItem := .contract
  { name := "B",
    items := [.enumDecl { name := "E", cases := ["A", "B"] }] }
private def child : SourceItem := .contract
  { name := "D", bases := [{ base := ⟨["B"]⟩ }],
    items := [accept "run" ["E"]] }
#guard has [parent, child] "D" ["run(uint8)"]
#guard !has [sibling, consumer] "C" ["raw(uint8)", "choice(uint8)"]

end SolidCore.Solidity.Tests.TypeScopes
