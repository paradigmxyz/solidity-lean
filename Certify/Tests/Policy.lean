import Certify.Translation.Entry

/-!
Check the boundary between the user-selected document and the literal
proposition. A change to the policy must never turn a request into a plain
translation, even when the bytecode and entry selector are unchanged.
-/

namespace Certify.Tests.Policy
open Certify.Translation Certify.Translation.Policy SolidCore.Spec
open Certify.SpecConnect.SpecJson

private def echo : FnSpec :=
  { name := "C.echo", selector := 7, params := [.uint 256], rets := [.uint 256], payable := false
    requires := [], ensures := [.bin .eq (.ret 0) (.arg 0)]
    succeedsIf := [.bin .eq (.env .value) (.lit 0)] }

private def bundle : Bundle :=
  ⟨{ name := "C", fns := [], ghosts := [], invariants := [], specs := [echo] }, 0⟩

private def exported : ContractExportJ :=
  { name := "C", bundle, facts := [], ctor_refused := none, ghost_refused := [], ghost_sets := []
    ctor_ghost_sets := [], ctor_ghost_sets_declared := false, ctor_export := none }

private def sha := String.ofList (List.replicate 64 'c')
private def doc : SpecExportJ :=
  { manifest := ⟨"C.sol", sha, "", [], ""⟩, contracts := [exported], trusted := [], closure := none }

private def accepts (d : SpecExportJ) : Bool := (select (Lean.toJson d) "C" sha sha).isOk

private def inputs (base : String) (remaps : List RemappingJ := []) : SpecClosureJ :=
  let u : SpecClosureJ :=
    ⟨remaps, "", [⟨"C.sol", sha⟩, ⟨"Other.sol", sha⟩, ⟨"Base.sol", base⟩]⟩
  { u with source_closure_sha256 := u.digest }

private def imports := inputs sha
private def fromFiles (d : SpecExportJ) : Bool :=
  (select (Lean.toJson d) "C" sha sha (some ("closure/C.sol", imports.source_closure_sha256))).isOk

private def withFiles := { doc with closure := some imports }
private def changed := String.ofList (List.replicate 64 'd')

#guard fromFiles withFiles
#guard !fromFiles doc
#guard !accepts withFiles
#guard !fromFiles { withFiles with manifest := { doc.manifest with source := "Other.sol" } }
#guard !fromFiles { doc with closure := some (inputs changed) }
#guard !fromFiles { doc with closure := some (inputs sha [⟨"", "pkg/", "deps/"⟩]) }
#guard !fromFiles { doc with closure := some { imports with sources := (inputs changed).sources } }

#guard accepts doc
#guard !accepts { doc with contracts := [] }
#guard !accepts { doc with contracts := [exported, exported] }
#guard !accepts { doc with manifest := { doc.manifest with sourceSha256 := "another" } }
#guard !accepts { doc with manifest := { doc.manifest with bytecodeSha256 := "another" } }
#guard !accepts { doc with trusted := ["assumption"] }
#guard !accepts { doc with contracts := [{ exported with ctor_refused := some "unsupported" }] }
#guard !accepts { doc with contracts := [{ exported with ghost_refused := [("C.echo", "unsupported")] }] }
#guard !(select (Lean.toJson doc) "D" sha sha).isOk

private def ok : SolidCore.Refinement.Generic.Tree := .halt true [] [] []
private def reverts : SolidCore.Refinement.Generic.Tree := .halt false [] [] []
private def partialEcho : FnSpec := { echo with succeedsIf := [] }
private def conditional : SolidCore.Refinement.Generic.Tree := .ite (.arg 0) ok reverts
private def narrow : FnSpec := { partialEcho with
  requires := [.bin .gt (.arg 0) (.lit 5000), .bin .lt (.arg 0) (.lit 5002)] }

#guard (suggest bundle echo ok).isSome
#guard (suggest bundle { echo with requires := [.lit 0] } ok).isNone
#guard (suggest bundle { echo with succeedsIf := [.lit 0] } ok).isNone
#guard (suggest bundle { echo with ensures := [.lit 1] } ok).isNone
#guard (suggest bundle { echo with ensures := [] } ok).isNone
#guard (suggest bundle partialEcho reverts).isNone
#guard (suggest bundle echo reverts).isNone
#guard ((suggest bundle partialEcho conditional).map (·.args)) == some [1]
#guard ((suggest bundle narrow conditional).map (·.args)) == some [5001]

#guard (selections ["--policy", "rules.json", "--contract", "C", "--", "-Osize"]).toOption ==
  some (some "C", some (.document "rules.json" false), ["-Osize"])
#guard (selections ["--contract", "C", "--source-policy", "a"]).toOption ==
  some (some "C", some (.document "a" true), ["-Ogas", "--evm-version", "osaka"])
#guard !(selections ["--source-policy", "a", "--policy", "a"]).isOk
#guard !(selections ["--policy", "a", "--source-policy", "b"]).isOk
#guard !(selections ["--source-policy"]).isOk
#guard (selections ["--from-source", "--contract", "C", "--", "-Osize"]).toOption ==
  some (some "C", some .fromSource, ["-Osize"])
#guard !(selections ["--from-source", "--from-source"]).isOk
#guard !(selections ["--from-source", "--source-policy", "doc"]).isOk
#guard !(selections ["--source-policy", "doc", "--from-source"]).isOk
#guard !(selections ["--policy", "--from-source"]).isOk
#guard !(selections ["--policy", "one", "--policy", "two"]).isOk
#guard !(selections ["--policy"]).isOk
#guard !(selections ["--contract", "C", "--contract", "D"]).isOk

-- The live argument 2 and a distinct, typed return make a valid pair.
-- Returning what the call promises is not a falsifying witness.
private def w : Witness := ⟨[2], [], [3], []⟩

example : w.succeeds conditional = true := by decide +kernel
example : w.succeeds reverts = false := by decide +kernel
example : w.check bundle partialEcho = true := by
  unfold partialEcho
  certify_policy_witness w echo bundle

example : w.check bundle echo = true := by certify_policy_witness w echo bundle
example : ({ w with bad := [2] } : Witness).check bundle echo = false := by certify_policy_witness w echo bundle
example : ({ w with args := [2 ^ 256] } : Witness).check bundle echo = false := by certify_policy_witness w echo bundle
example : w.check bundle { echo with «requires» := [.lit 0] } = false := by certify_policy_witness w echo bundle
example : w.check bundle { echo with succeedsIf := [.lit 0] } = false := by certify_policy_witness w echo bundle

private def store : FnSpec :=
  { name := "C.s", selector := 8, params := [.uint 256], rets := [], payable := false
    requires := [], succeedsIf := [.bin .eq (.env .value) (.lit 0)]
    ensures := [.bin .eq (.load (.slot 0) (.lit 0) 32 (.uint 256)) (.arg 0)] }
private def slots : Witness := ⟨[2], [], [], [(0, 3)]⟩

example : slots.check bundle store = true := by certify_policy_witness slots store bundle
example : ({ slots with after := [(0, 2)] } : Witness).check bundle store = false := by
  certify_policy_witness slots store bundle

open SolidCore.Refinement SolidCore.Refinement.Generic

-- On the call with the maximum uint256, adding one wraps to zero, so
-- the success branch below depends on the actual requirement.
private def inc : FnSpec :=
  { name := "C.succ", selector := 11, params := [.uint 256], rets := [], payable := false
    requires := [.bin .lt (.arg 0) (.lit 1000)], ensures := []
    succeedsIf := [.bin .eq (.env .value) (.lit 0)] }

private def step : Tree :=
  .ite (.bin .add (.lit 1) (.arg 0)) (.halt true [] [] []) (.halt false [] [] [])

theorem checkedSuccess : ∀ a, a < 2 ^ 160 → a ≠ selfAddress →
    TreeSucceedsAt a bundle inc (ctxAt a 0) 1 step := by
  certify_meets [step, inc, bundle, ctxAt]

/-- info: 'Certify.Tests.Policy.checkedSuccess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkedSuccess


private def guarded : Bundle :=
  ⟨{ name := "C", fns := [], ghosts := [], specs := [],
     invariants := [.bin .lt (.load (.slot 0) (.lit 0) 32 (.uint 256)) (.lit 1000)] }, 0⟩

private def increment : FnSpec :=
  { name := "C.step", selector := 12, params := [], rets := [], payable := false
    requires := [], ensures := [], succeedsIf := [.bin .eq (.env .value) (.lit 0)] }

private def storageStep : Tree :=
  .ite (.bin .add (.lit 1) (.init 0)) (.halt true [] [] []) (.halt false [] [] [])

theorem invariantSuccess : ∀ a, a < 2 ^ 160 → a ≠ selfAddress →
    TreeSucceedsAt a guarded increment (ctxAt a 0) 0 storageStep := by
  certify_meets [storageStep, increment, guarded, ctxAt]

/-- info: 'Certify.Tests.Policy.invariantSuccess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invariantSuccess

end Certify.Tests.Policy
