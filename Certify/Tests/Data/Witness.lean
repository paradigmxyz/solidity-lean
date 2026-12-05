import Certify.Data.Witness

/-! Tests of the non-vacuity witness's decision (`Certify.Data.Witness`), generic.py's `spec_witness`
and `synth_witness`: the interface's functions in solc's ABI order, a function with succeeds-if
conditions (mutating first) before any zero call is run, else the first function with a spec
(mutating first) whose zero call succeeds, the refusals with every verdict, and the request's
`succeeds_witness`, which only confirms the decision. -/

namespace Certify.Tests.Data.Witness

open Lean Certify.Schema Certify.Data.Witness

/-- An interface with a view getter, a nonpayable function with `@custom:ensures` and one word, a
two-word function with `@custom:requires`, a public getter whose variable has NatSpec, and an
overload pair of `f`. -/
def ifaceText : String := r#"{"contract":"C","functions":[
  {"name":"inc","signature":"inc(uint256)","selector":2166751455,"kind":"function","mutability":"nonpayable",
   "inputs":[{"name":"d","abi_type":"uint256","words":[{"uint":{"bits":256}}]}],"outputs":[],
   "natspec":[{"tag":"custom:ensures","text":"x == old(x) + d"}],"declared_in":"C"},
  {"name":"get","signature":"get()","selector":1833756220,"kind":"function","mutability":"view",
   "inputs":[],"outputs":[],"natspec":[],"declared_in":"C"},
  {"name":"pair","signature":"pair(uint256[2])","selector":7,"kind":"function","mutability":"view",
   "inputs":[{"name":"p","abi_type":"uint256[2]","words":[{"uint":{"bits":256}},{"uint":{"bits":256}}]}],
   "outputs":[],"natspec":[{"tag":"custom:requires","text":"p[0] < 5"}],"declared_in":"C"},
  {"name":"x","signature":"x()","selector":3,"kind":"getter","mutability":"view","inputs":[],"outputs":[],
   "natspec":[{"tag":"custom:ensures","text":"true"}],"declared_in":"C"},
  {"name":"f","signature":"f(uint256)","selector":9,"kind":"function","mutability":"pure",
   "inputs":[{"name":"a","abi_type":"uint256","words":[{"uint":{"bits":256}}]}],"outputs":[],"natspec":[],"declared_in":"C"},
  {"name":"f","signature":"f()","selector":4,"kind":"function","mutability":"pure","inputs":[],"outputs":[],
   "natspec":[],"declared_in":"C"}],"events":[],"immutables":[]}"#

def fns : List Fn := match Json.parse ifaceText >>= (fromJson? · : Json → Except String Certify.Data.Doc.Interface) with
  | .ok i => fnsOf i
  | .error _ => []

-- solc's ABI order: by name, one name's overloads by selector.
#guard fns.map (·.sig) == ["f()", "f(uint256)", "get()", "inc(uint256)", "pair(uint256[2])", "x()"]
-- Head words, mutability and the tags; a getter has no NatSpec of its own.
#guard fns.map (fun f => (f.arity, f.mutates, f.specified, f.succeeds)) ==
  [(0, false, false, false), (1, false, false, false), (0, false, false, false), (1, true, true, false),
   (2, false, true, false), (0, false, false, false)]

def fn? (sig : String) : Fn := (fns.find? (·.sig == sig)).getD default
def inc : Fn := fn? "inc(uint256)"
def pair : Fn := fn? "pair(uint256[2])"

-- The counter's witness: inc's zero call, the only mutating function with a spec.
#guard choose fns (fun _ => .success) == (.zeroCall inc, [("inc(uint256)", .success)])
-- Mutating first: pair is first by name but a view; when inc reverts, pair's zero call is next.
#guard choose fns (fun f => if f.sig == "inc(uint256)" then .revert else .success) ==
  (.zeroCall pair, [("inc(uint256)", .revert), ("pair(uint256[2])", .success)])
-- No zero call succeeds: refused, with every verdict.
#guard match choose fns (fun f => if f.sig == "inc(uint256)" then .revert else .none) with
  | (.refused why, seen) => seen == [("inc(uint256)", .revert), ("pair(uint256[2])", .none)] &&
      (why.splitOn "(inc(uint256): revert, pair(uint256[2]): none)").length == 2
  | _ => false
-- No function with a spec: refused before any run.
#guard match choose (fns.map fun f => { f with specified := false }) (fun _ => .success) with
  | (.refused _, []) => true
  | _ => false

-- Succeeds-if conditions: the first mutating function with them, else the first; no zero call runs.
def sIf : List Fn := fns.map fun f =>
  if f.sig == "get()" || f.sig == "pair(uint256[2])" then { f with succeeds := true } else f
#guard choose sIf (fun _ => .revert) == (.succeedsIf (fn? "get()" |> fun f => { f with succeeds := true }), [])
#guard choose (sIf.map fun f => if f.sig == "pair(uint256[2])" then { f with mutates := true } else f) (fun _ => .revert) ==
  (.succeedsIf { pair with succeeds := true, mutates := true }, [])

-- The request's succeeds_witness only confirms the decision.
def reqWith (w : Option SucceedsWitness) : CertifyRequest := { (default : CertifyRequest) with succeedsWitness := w }
def wInc (args : Array Int) : SucceedsWitness :=
  { function := "C.inc", selector := 2166751455, arity := args.size, args := args.map (⟨·⟩), value := ⟨0⟩ }
#guard (checkRequest (reqWith none) (.zeroCall inc)).toBool
#guard (checkRequest (reqWith none) (.refused "r")).toBool
#guard (checkRequest (reqWith (some (wInc #[0]))) (.zeroCall inc)).toBool
#guard !(checkRequest (reqWith (some (wInc #[5]))) (.zeroCall inc)).toBool
#guard !(checkRequest (reqWith (some (wInc #[0, 0]))) (.zeroCall inc)).toBool
#guard !(checkRequest (reqWith (some { wInc #[0] with value := ⟨1⟩ })) (.zeroCall inc)).toBool
#guard !(checkRequest (reqWith (some (wInc #[0]))) (.zeroCall pair)).toBool
#guard !(checkRequest (reqWith (some (wInc #[0]))) (.succeedsIf inc)).toBool
#guard !(checkRequest (reqWith (some (wInc #[0]))) (.refused "r")).toBool

end Certify.Tests.Data.Witness
