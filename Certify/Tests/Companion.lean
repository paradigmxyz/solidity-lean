import Certify.Statement.Companion
import Certify.Audit.NonVacuity
import Verify.Generic.Expected

/-! # Tests of `certify_sat` (Certify/Statement/Companion.lean)

Each instance is `certify_sat%`'s (`Certify.Audit.NonVacuity`) of a statement shaped as a run's
are: the default context and its `Ok`, a contract pinned by the source's check, a valid call a
closer names, a gas bound, an argument word below its width that the constructor's run pins, the
spec's empty assumptions, a fact derived from a call and paired with it, a valid call of a function
with no parameters, whole and by its parts. The controls: an unsatisfiable instance, and witnesses
that do not close a satisfiable one, are refused with the leaf left. -/

namespace Certify.Tests.Companion

open SolidCore.Verify.Generic

-- The every-caller shape: a context that is Ok, the contract the check gives, a valid call, a gas bound.
def check? : Except String Nat := .ok 7
def Valid (_ : Context) (n : Nat) : Prop := n % 2 = 1
theorem valid3 : Valid Context.default 3 := rfl
def s1 : Prop := ∀ ctx : Context, ctx.Ok → ∃ c, check? = .ok c ∧
  ∀ n, Valid ctx n → ∀ gas, (fun _ => 100) n ≤ gas → c + n ≤ gas + c + n
def s1Sat : Prop := certify_sat% s1
theorem claim1 : ∃ c, check? = .ok c ∧ c = 7 := ⟨7, rfl, rfl⟩
theorem s1_sat : s1Sat := by
  delta s1Sat
  certify_sat [Context.default_ok, claim1] using [valid3] with [Context.default]

-- Constructor arguments: the words the constructor's run is proved on, each below its width.
def Runs (ws : List Nat) : Prop := ws = [5, 9]
def s2 : Prop := ∀ (A0 A1 : Nat), A0 < 2 ^ 8 → A1 < 2 ^ 16 → Runs [A0, A1] → A0 + A1 = A1 + A0
def s2Sat : Prop := certify_sat% s2
theorem runs : Runs [5, 9] := rfl
theorem s2_sat : s2Sat := by
  delta s2Sat
  certify_sat [runs] with [0]

-- A spec's assumptions, none: `Spec.Assumed` holds of the empty list.
def spec0 : Spec where
  Contexts ctx := ctx = Context.default
  entries := [("f", fun _ _ => True)]
  Valid _ _ := True
  Allowed _ _ _ := True
  Post _ _ _ := True
  gas _ _ := 0
  assumptions := []
def s3 : Prop := spec0.Assumed → ∀ ctx, spec0.Contexts ctx → ∀ e ∈ spec0.entries, e.1 = "f"
def s3Sat : Prop := certify_sat% s3
theorem s3_sat : s3Sat := by
  delta s3Sat
  certify_sat

-- No hypothesis: True.
def s4 : Prop := 1 + 1 = 2
def s4Sat : Prop := certify_sat% s4
theorem s4_sat : s4Sat := by
  delta s4Sat
  certify_sat

-- Derived facts (`from`) and existentials matched whole: the instance keeps the bound on a call's
-- argument list whole, which only a lemma over the call states as an existential, and pairs that
-- call with the fact about it; the first derived fact is another call's, which the search leaves.
-- The lemma's side condition is closed by `decide`.
def W (c : Nat) : Prop := ∃ l : List Nat, l.length = 2 ∧ (∀ a ∈ l, a < 10) ∧ c = l.sum
theorem w_inst {c : Nat} (h : W c) (_ : 0 < 2) :
    ∃ l : List Nat, l.length = 2 ∧ (∀ a ∈ l, a < 10) ∧ c = l.sum := h
def Q (c : Nat) : Prop := c = 7
def R (c : Nat) : Prop := c = 2
theorem wq : ∃ c, W c ∧ Q c := ⟨7, ⟨[3, 4], rfl, by decide, rfl⟩, rfl⟩
theorem wr : ∃ c, W c ∧ R c := ⟨2, ⟨[1, 1], rfl, by decide, rfl⟩, rfl⟩
def s5 : Prop := ∀ c, W c → R c → c = c
def s5Sat : Prop := certify_sat% s5
theorem s5_sat : s5Sat := by
  delta s5Sat
  certify_sat [wq, wr] from [w_inst]

-- A function with no parameters (a getter): its valid call reaches no premise, so the instance keeps
-- it whole, as a run's `spec.Valid ctx call`, and the fact closes it.
def getter : SolidCore.Refinement.Abi.Fn := { sel := 0x6d4ce63c, params := [] }
def s6 : Prop := ∀ call, SolidCore.Refinement.Shapes.genericValid [getter] [] call → call = call
def s6Sat : Prop := certify_sat% s6
theorem valid_getter : ∃ call, SolidCore.Refinement.Shapes.genericValid [getter] [] call :=
  SolidCore.Refinement.Shapes.genericValid_inhabited getter [] []
theorem s6_sat : s6Sat := by
  delta s6Sat
  certify_sat [valid_getter] from [Certify.Statement.Companion.genericValid_inst]

-- The same call with its parts in the statement, so the instance holds them (with the bound on its
-- words kept whole), and pinned by a fact about the call: only the valid call's instance
-- (`genericValid_inst`, through `from`) closes it, for a function with no parameters.
def s7 : Prop := ∀ call : SolarTV.Call,
  (∃ (σ : List (Nat × Nat)) (v : Nat), SolidCore.Refinement.Generic.Covers [] σ ∧ v < 2 ^ 256 ∧
    ∃ fn ∈ [getter], ∃ args : List Nat, args.length = fn.params.length ∧ (∀ a ∈ args, a < 2 ^ 256) ∧
      call = { calldata := SolidCore.Refinement.Abi.calldata fn.sel args, callvalue := v, storage := σ }) →
  call.callvalue = 5 → True
def s7Sat : Prop := certify_sat% s7
theorem valid5 : ∃ call, SolidCore.Refinement.Shapes.genericValid [getter] [] call ∧ call.callvalue = 5 :=
  ⟨_, ⟨[], 5, fun kv hkv => ⟨kv, hkv, rfl⟩, by decide, getter, List.mem_cons_self, [], rfl,
    (fun _ ha => nomatch ha), rfl⟩, rfl⟩
theorem s7_sat : s7Sat := by
  delta s7Sat
  fail_if_success certify_sat [valid5]
  certify_sat [valid5] from [Certify.Statement.Companion.genericValid_inst]

-- Controls: an unsatisfiable instance, and a valid call nobody names.
def u1 : Prop := ∀ k : Nat, k < 0 → False
def u1Sat : Prop := certify_sat% u1
/-- error: certify_sat: the witnesses do not close the instance
  ∃ k, k < 0 -/
#guard_msgs in
example : u1Sat := by
  delta u1Sat
  certify_sat

def Odd' (n : Nat) : Prop := ∃ m, n = 2 * m + 1 ∧ m > 1000
def u2 : Prop := ∀ n, Odd' n → n > 0
def u2Sat : Prop := certify_sat% u2
/-- error: certify_sat: the witnesses do not close the instance
  ∃ n, Odd' n -/
#guard_msgs in
example : u2Sat := by
  delta u2Sat
  certify_sat

end Certify.Tests.Companion
