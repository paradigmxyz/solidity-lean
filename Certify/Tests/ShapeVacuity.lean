import Certify.Shape.Part

/-! # Tests of the shape part's non-vacuity instance (`Certify.Shape.vacuityPlan`)

The shape part proves its `nonvacuous` theorem at one concrete instance, which it chooses before
it declares anything, and proves the precondition of that instance only. A synthetic export has
`id(uint256)`, which requires its argument to be 1 and has a succeeds-if condition, and `get()`,
with neither. `id`'s call on zero words fails its precondition and its call on words 1 meets it,
so the instance is words 1 and the part demands no function's precondition on zero words: neither
`id`'s, which fails there, nor `get`'s, which no witness uses. The controls: a function whose zero
call meets its conditions gets the zero instance and its `pre_sat`; a function that neither call
satisfies is refused with the part's message; the succeeds witness's zero call proves its own
function's precondition only; a witness the spec does not have is refused. -/

namespace Certify.Tests.ShapeVacuity

open Lean Elab Command SolidCore.Spec Certify.Shape

def getSpec : FnSpec :=
  { name := "C.get", selector := 9, params := [], rets := [], payable := false,
    requires := [], ensures := [], succeedsIf := [] }
/-- The identity, which requires its argument to be 1. -/
def idSpec : FnSpec :=
  { name := "C.id", selector := 7, params := [.uint 256], rets := [.uint 256], payable := false,
    requires := [.bin .eq (.arg 0) (.lit 1)], ensures := [], succeedsIf := [.lit 1] }
/-- A function whose zero call meets its precondition. -/
def zeroSpec : FnSpec :=
  { name := "C.zero", selector := 8, params := [.uint 256], rets := [], payable := false,
    requires := [.bin .eq (.arg 0) (.lit 0)], ensures := [], succeedsIf := [.lit 1] }
/-- A function neither the zero call nor the call on words 1 satisfies. -/
def twoSpec : FnSpec :=
  { name := "C.two", selector := 10, params := [.uint 256], rets := [], payable := false,
    requires := [.bin .eq (.arg 0) (.lit 2)], ensures := [], succeedsIf := [.lit 1] }

def bundle : Bundle :=
  { spec := { name := "C", fns := [], invariants := [], ghosts := [], specs := [getSpec, idSpec, zeroSpec, twoSpec] },
    fuel := 64 }

-- The Lowering module's names the witness reads: the constructor's slots and the functions.
namespace L
def storageLit : List (Nat × Nat) := []
def fn0 : SolidCore.Refinement.Abi.Fn := ⟨9, []⟩
def fn1 : SolidCore.Refinement.Abi.Fn := ⟨7, [.uint 256]⟩
def fn2 : SolidCore.Refinement.Abi.Fn := ⟨8, [.uint 256]⟩
def fn3 : SolidCore.Refinement.Abi.Fn := ⟨10, [.uint 256]⟩
end L

def getFn : Certify.Shape.SpecFn := { idx := 0, fid := "get", sel := 9, arity := 0, succeeds := false }
def idFn : Certify.Shape.SpecFn := { idx := 1, fid := "id", sel := 7, arity := 1, succeeds := true }
def zeroFn : Certify.Shape.SpecFn := { idx := 2, fid := "zero", sel := 8, arity := 1, succeeds := true }
def twoFn : Certify.Shape.SpecFn := { idx := 3, fid := "two", sel := 10, arity := 1, succeeds := true }
def fns : Array Certify.Shape.SpecFn := #[getFn, idFn, zeroFn, twoFn]

def B : Name := `Certify.Tests.ShapeVacuity.bundle
def Ln : Name := `Certify.Tests.ShapeVacuity.L

/-- An interface function of the decision. -/
def ifn (name : String) (sel arity : Nat) (succeeds := true) : Certify.Data.Witness.Fn :=
  { name, sig := s!"{name}(…)", sel, arity, mutates := true, specified := true, succeeds }

def wordsText : WitnessWords → String
  | .zeros => "zero words"
  | .ones fn => s!"words 1 ({fn})"
  | .none => "none"

/-- A plan as the test prints it: the instance, and the precondition it proves on zero words. -/
def planText : Except (String × String) VacuityPlan → String
  | .ok p@(.witnessCall f) => s!"{f.fid}: the succeeds witness's zero call; pre_sat: {(p.preSat?.map (·.fid)).getD "none"}"
  | .ok p@(.succeedsIf f w) => s!"{f.fid}: {wordsText w}; pre_sat: {(p.preSat?.map (·.fid)).getD "none"}"
  | .error (cls, msg) => s!"refused ({cls}): {msg}"

def plan (c : Certify.Data.Witness.Choice) : CommandElabM String :=
  return planText (← vacuityPlan fns c (witnessWords B Ln))

-- The identity's zero call fails its precondition (so no zero-call precondition of it can be
-- proved); its call on words 1 meets it.
/-- info: id: zero words false, words 1 true -/
#guard_msgs in
run_cmd do
  logInfo s!"id: zero words {← witnessMeets B Ln idFn [0]}, words 1 {← witnessMeets B Ln idFn [1]}"

-- The instance is words 1, and no function's precondition is demanded on zero words.
/-- info: id: words 1 (Certify.Tests.ShapeVacuity.L.fn1); pre_sat: none -/
#guard_msgs in
run_cmd do logInfo (← plan (.succeedsIf (ifn "id" 7 1)))

-- Control: the zero call meets the conditions, so the instance is zero words, with its pre_sat.
/-- info: zero: zero words; pre_sat: zero -/
#guard_msgs in
run_cmd do logInfo (← plan (.succeedsIf (ifn "zero" 8 1)))

-- Control: neither call meets the conditions: refused.
/-- info: refused (vacuity): two's call on zero words and on words 1 does not meet its precondition and succeeds-if conditions: no non-vacuity witness -/
#guard_msgs in
run_cmd do logInfo (← plan (.succeedsIf (ifn "two" 10 1)))

-- Control: the succeeds witness's zero call proves its own function's precondition only.
/-- info: get: the succeeds witness's zero call; pre_sat: get -/
#guard_msgs in
run_cmd do logInfo (← plan (.zeroCall (ifn "get" 9 0 (succeeds := false))))

-- Control: a witness the spec does not have, or with another selector, is refused.
/-- info: refused (witness): the succeeds witness nope is not a function of the spec -/
#guard_msgs in
run_cmd do logInfo (← plan (.zeroCall (ifn "nope" 9 0)))
/-- info: refused (witness): the succeeds witness's selector or arity is not its function's -/
#guard_msgs in
run_cmd do logInfo (← plan (.zeroCall (ifn "get" 8 0)))
/-- info: refused (vacuity): get has succeeds-if conditions in the interface's NatSpec but none in the export's spec -/
#guard_msgs in
run_cmd do logInfo (← plan (.succeedsIf (ifn "get" 9 0)))

end Certify.Tests.ShapeVacuity
