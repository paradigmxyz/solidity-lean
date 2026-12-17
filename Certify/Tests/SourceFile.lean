import Certify.Translation.Entry

/-! Source-file selection changes the literal theorem, not only the report. -/

namespace Certify.Tests.SourceFile
open Lean Certify.Translation

private def input : Request := { file := "staged", sha256 := String.ofList (List.replicate 64 'a') }
private def stricter := { input with sourceText := true }
private def reopen (r : Request) : Option Bool :=
  ((Request.decode r.json).map (·.sourceText)).toOption

#guard reopen input == some false
#guard reopen stricter == some true
#guard Store.inputList [stricter] != Store.inputList [input]
#guard !(Request.decode (input.json.setObjVal! "source_text" (.bool true))).isOk
#guard !(Request.decode (input.json.setObjVal! "sourceText" (.str "true"))).isOk
#guard !(Request.decode (input.json.setObjVal! "sourceText" .null)).isOk

private def setter (intro tag : String) : List Nat :=
  (intro ++ "contract C { uint256 public x;\n" ++ tag ++
    "\nfunction set(uint256 a) external { x = a; }\n}\n").toUTF8.data.toList.map UInt8.toNat

private def accepts (intro tag : String) : Bool := (SourceFile.parse (setter intro tag)).isSome

#guard accepts "" "/// @custom:ensures x == a"
#guard accepts "/// About C\n" "/// Put a value\n/// @custom:ensures x == a"
#guard !accepts "" "/// @custom:ensures x != a"
#guard !accepts "" "/// @custom:ensures x == other"
#guard !accepts "" "/// @custom:requires a == 0"
#guard !accepts "/// @custom:invariant x == 0\n" "/// @custom:ensures x == a"
#guard !accepts "" "/// prose @custom:ensures x == 0"
#guard !accepts "" "/// @custom:ensures x == a\r"
#guard !accepts "import './Base.sol';\n" ""
#guard SourceFile.order [(7, 1), (2, 2), (7, 1)] == [(2, 2), (7, 1), (7, 1)]

open SolidCore.Verify.SourceText SolidCore.Spec

-- Compare the same structural encoding as the linker, not printed strings.
local instance : BEq SolidCore.Spec.Term where
  beq a b := (toExpr a).equal (toExpr b)

private def bytes (s : String) := s.toUTF8.data.toList.map UInt8.toNat
private def term (s : String) := Words.condition ⟨[bytes "n", bytes "x"], [bytes "v"]⟩
  (some (bytes "r")) (bytes s)

-- Check the tree, not just success of the parser.
#guard term "n > 0 ==> r == old(v) - x - n * 25" == some
  (.bin .implies (.bin .gt (.arg 0) (.lit 0)) (.bin .eq (.ret 0)
    (.bin .sub (.bin .sub (.old (slotWord 0)) (.arg 1)) (.bin .mul (.arg 0) (.lit 25)))))
#guard term "r == (n + x) * 25" == some
  (.bin .eq (.ret 0) (.bin .mul (.bin .add (.arg 0) (.arg 1)) (.lit 25)))
#guard term "msg.value == 0 && msg.sender != n" == some
  (.bin .and (.bin .eq (.env .value) (.lit 0)) (.bin .ne (.env .sender) (.arg 0)))
#guard term "old(r) == x" == none
#guard term "n == > r" == none
#guard term "r == foo(n)" == none
#guard term "r == x garbage" == none
#guard term "n--x" == none
#guard term "n - -x" == some (.bin .sub (.arg 0) (.un .neg (.arg 1)))
#guard term "!(x == 1)" == some (.un .not (.bin .eq (.arg 1) (.lit 1)))
#guard term "true && false" == some (.bin .and (.lit 1) (.lit 0))

private def acceptsBody (stmt : String) (tag : String := "ensures r == x") :=
  (SourceFile.resolve (bytes ("contract C {\n/// @custom:" ++ tag ++
    "\nfunction f(uint256 x) external pure returns (uint256 r) { " ++ stmt ++ " } }"))).isSome

#guard acceptsBody "uint256 i; while (i < x) { ++i; } return i;"
#guard acceptsBody "for (uint256 i; i < x; i++) { r += 1; }"
#guard acceptsBody "return x == 0 ? 0 : x;"
#guard acceptsBody "if (x == 0) return 0; else return x;"
#guard acceptsBody "require(x > 0); return x;"
#guard !acceptsBody "return x;" "requires r > 0\n/// @custom:ensures r == x"
#guard !acceptsBody "return x;" "ensures x == r // @custom:requires x > 0"
#guard !acceptsBody "return x;" "ensures x == r\n/// @custom:unknown x"
#guard !acceptsBody "return x;" "ensures r == x\n/// @custom:ensures r == other"
#guard !acceptsBody "return x;" "ensures r == x\r"
#guard !acceptsBody "return x + ;"
#guard !acceptsBody "return g(x,);"
#guard !acceptsBody "return x ==> 1;"
#guard !acceptsBody "return x; } } contract Other { function f() external {"
#guard !acceptsBody "unchecked { return x + 1; }"
#guard !acceptsBody "assembly { r := x }"

private def ledger (v : String) := SourceFile.resolve (bytes
  ("contract L { uint256 private a; uint256 public b; " ++
   "constructor(uint256 x) { a = x; }\n" ++
   "/// @custom:requires n + 1 <= a\n/// @custom:ensures b == n\n" ++
   "function pay(uint256 n) " ++ v ++ " { b = n; a -= n; } }"))

-- Constructor and private field must not add selectors. The private field
-- must still advance the slot number of the public field.
#guard (ledger "external").any fun r =>
  r.interface.length == 2 && r.policy.spec.specs.length == 1 &&
  r.policy.spec.specs.any fun f =>
    f.ensures == [.bin .eq (slotWord 1) (.arg 0)] &&
    f.requires == [.bin .le (.bin .add (.arg 0) (.lit 1)) (slotWord 0)]
#guard (ledger "private").isNone

-- A literal-file translation without an external document still has to
-- account for every clause. Empty G0 function skeletons are not specs.
private def bare (intro tag : String) : Option Bool :=
  (SourceFile.resolve (setter intro tag)).map fun r => SourceFile.unannotated r.policy

#guard bare "" "" == some true
#guard bare "" "/// @custom:ensures x == a" == some false
#guard bare "" "/// @custom:succeeds-if a == 0" == some false
#guard bare "" "/// @custom:unknown x == a" == none
#guard bare "" "/// @custom:requires a > 0" == none
#guard bare "" "/// two @custom:ensures x == a" == none
#guard bare "" "/// @custom:ensures x == a @custom:ensures x == 12" == none
#guard bare "/// @custom:invariant true\n" "" != some true

private def echo (ty : String) :=
  SourceFile.resolve (bytes ("contract C {\n/// @custom:ensures r == x\nfunction pick(" ++
    ty ++ " x) external pure returns (" ++ ty ++ " r) { return x; }}"))

-- The parser must keep both the canonical ABI signature and the policy
-- decoder in sync. An address is not a uint160 in a Solidity signature.
private def readsAs (spelling canonical : String) (expected : SolidCore.Spec.Ty) :=
  (echo spelling).any fun r =>
    let key := selector (bytes ("pick(" ++ canonical ++ ")"))
    r.interface == [(key, 1)] && r.policy.spec.specs.any fun f =>
      f.selector == key && f.params == [expected] && f.rets == [expected]
#guard readsAs "uint" "uint256" (.uint 256)
#guard readsAs "int" "int256" (.int 256)
#guard readsAs "address" "address" .address
#guard readsAs "bool" "bool" .bool
#guard readsAs "uint24" "uint24" (.uint 24)
#guard readsAs "int16" "int16" (.int 16)
#guard ["uint0", "uint008", "uint257", "int7", "uint3", "int1024", "bool1", "address32"].all
  fun s => (echo s).isNone

-- A constructor has only the installed state, not a before/after pair.
private def ctorScope (tag : String) :=
  SourceFile.checkedContents (bytes ("contract Install { uint256 public x;\n" ++
    "/// @custom:ensures " ++ tag ++ "\nconstructor() { x = 1; }\n" ++
    "/// @custom:ensures x == n\nfunction set(uint256 n) external { x = n; } }"))

#guard (ctorScope "x == 1").isOk
#guard !(ctorScope "old(x) == 1").isOk
#guard !(ctorScope "x == 1 && (old(x) == 0)").isOk

private def runtimeScope (tag : String) :=
  SourceFile.checkedContents (bytes ("contract Store { uint256 public x;\n" ++
    "/// @custom:" ++ tag ++ "\n/// @custom:ensures x == n\n" ++
    "function set(uint256 n) external { x = n; } }"))

#guard (runtimeScope "succeeds-if msg.value == 0").isOk
#guard !(runtimeScope "succeeds-if old(x) == 0").isOk
#guard !(runtimeScope "ensures old(old(x)) == 0").isOk

end Certify.Tests.SourceFile
