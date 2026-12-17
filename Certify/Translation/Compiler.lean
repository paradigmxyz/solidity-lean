import Certify.Translation.Statement
import SolidCore.Solidity.FuelExtension

/-!
# The checked compiler interface

The backend, its optimizations and the witness search are arbitrary functions. The
checked compiler releases a result only when the exact subject checks and there is
a representable bound. The caller supplies the independent source and contract name;
the backend does not get to change either one.

The public semantic relation mentions neither an execution tree, a pass order nor
a particular source fuel. Nontermination is not explained away as success. This is
a partial compiler: the theorem is about every successful output of this interface,
not a proof that every invocation of the unmodified backend can be certified.
-/

namespace Certify.Translation
open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal
open SolidCore.Refinement.Generic SolarTV

/-- An actual observable of the independent ABI dispatcher at some finite depth. -/
def SourceResult (c : TypeCheck.CheckedContract) (sender : Nat) (call : Call) (obs : Observable) : Prop :=
  ∃ fuel, Loop.runtimeRunFrom sender fuel c call = some obs

theorem extend {c : TypeCheck.CheckedContract} {a n m : Nat} {call : Call} {obs : Observable}
    (le : n ≤ m) (hr : Loop.runtimeRunFrom a n c call = some obs) :
    Loop.runtimeRunFrom a m c call = some obs := by
  simp only [Loop.runtimeRunFrom, Loop.runtimeResultFrom?, Option.map_eq_some_iff] at hr ⊢
  obtain ⟨r, ran, hit⟩ := hr
  exact ⟨r, SolidCore.Solidity.Source.ABI.Contract.callCalldataAtFromWithContext?_fuel_mono le ran, hit⟩

theorem SourceResult.unique {c : TypeCheck.CheckedContract} {a : Nat} {call : Call}
    {x y : Observable} (hx : SourceResult c a call x) (hy : SourceResult c a call y) : x = y := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact Option.some.inj ((extend (Nat.le_max_left n m) hn).symm.trans
    (extend (Nat.le_max_right n m) hm))

/-- One observable at the source, reproduced by the exact runtime at every sufficient
gas amount. At smaller budgets the additional behavior is a failure without effects.
The bound is uniform in the caller, arguments, call value and pre-state. -/
def Implements (unit : SourceUnit) (contract : String) (bytes : ByteArray) (bound : Nat) : Prop :=
  bound < 2 ^ 64 ∧ ∃ c, TypeCheck.CheckedInput.contract unit contract = .ok c ∧
    (∃ call, Certificate.valid c call) ∧
    ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call →
      ∃ obs, SourceResult c a call obs ∧
        (∀ gas ≥ bound, Final.Target.runWithFrom a gas bytes call = some obs) ∧
        ∀ gas out, Final.Target.runWithFrom a gas bytes call = some out →
          out = obs ∨ (Shapes.Inert call out ∧ gas < bound)

/-- One witnessed subject is sufficient. Nothing about the optimizer is assumed. -/
theorem Subject.implements {s : Subject} (h : s.Expected) {gas : Nat} (hg : s.bound = some gas) :
    Implements s.unit s.contract s.bytes gas := by
  obtain ⟨c, hc, _, tr, keep, _, bounds⟩ := h
  unfold Subject.Resources at bounds
  rw [hg] at bounds
  obtain ⟨rfl, comp, _⟩ := bounds
  obtain ⟨x, hx⟩ := tr.inhabited
  refine ⟨(comp.resources x hx).1, c, hc, tr.inhabited, ?_⟩
  intro a ha hne call hv
  obtain ⟨obs, src, _, _, hi, lo⟩ := keep a ha hne call hv
  exact ⟨obs, ⟨s.w.fuel, src⟩, hi, lo⟩

/-- Untrusted compiler output. The chosen source and contract are deliberately absent. -/
structure Proposal where
  abi : List (Nat × Nat)
  witness : Certificate
  bytes : ByteArray

def Proposal.bind (p : Proposal) (unit : SourceUnit) (name : String) : Subject :=
  ⟨unit, name, p.abi, p.witness, p.bytes, Subject.boundFor p.witness⟩

/-- The exact, checkable output relation. No unchecked fallback. -/
def compileWith {Options : Type} (backend : SourceUnit → String → Options → Option Proposal)
    (unit : SourceUnit) (name : String) (opts : Options) : Option (ByteArray × Nat) := do
  let p ← backend unit name opts
  let s := p.bind unit name
  guard s.check
  let g ← s.bound
  return (s.bytes, g)

theorem compileWith_correct {Options : Type}
    {backend : SourceUnit → String → Options → Option Proposal}
    {unit : SourceUnit} {name : String} {opts : Options} {code : ByteArray} {g : Nat}
    (h : compileWith backend unit name opts = some (code, g)) :
    Implements unit name code g := by
  unfold compileWith at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, guard,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨p, _, _, ok, _, bound, rfl, rfl⟩ := h
  split at ok <;> try contradiction
  exact Subject.implements (Subject.of_check _ ‹_›) bound

variable {unit : SourceUnit} {name : String} {x y : ByteArray} {gx gy : Nat}
    {c : TypeCheck.CheckedContract} {a : Nat} {call : Call}

/-- No functional specification language is baked into translation. Any relation on
calls and observations proved of the source transfers at adequate gas. Below that
bound the same holds of successes. -/
theorem Implements.transfer (hx : Implements unit name x gx)
    (decl : TypeCheck.CheckedInput.contract unit name = .ok c)
    (ha : a < 2 ^ 160) (hne : a ≠ selfAddress) (hc : Certificate.valid c call)
    (P : Nat → Call → Observable → Prop) (source : ∀ out, SourceResult c a call out → P a call out)
    {g : Nat} {out : Observable} (run : Final.Target.runWithFrom a g x call = some out)
    (budget : gx ≤ g ∨ out.success = true) : P a call out := by
  obtain ⟨_, _, h, _, every⟩ := hx
  cases h.symm.trans decl
  obtain ⟨obs, src, _, back⟩ := every a ha hne call hc
  rcases back g out run with rfl | ⟨inert, lt⟩
  · exact source _ src
  · exact (budget.elim (fun le => absurd lt (Nat.not_lt.mpr le))
      (fun ok => Bool.false_ne_true (inert.1.symm.trans ok))).elim

/-- The certificates can use different proof fuel, different IRs, different
optimization settings, and even different backends. They cannot disagree on
any observable of a call in scope once each has its own sufficient gas. -/
theorem Implements.agree (hx : Implements unit name x gx) (hy : Implements unit name y gy)
    (decl : TypeCheck.CheckedInput.contract unit name = .ok c)
    (ha : a < 2 ^ 160) (hne : a ≠ selfAddress) (hc : Certificate.valid c call)
    {g h : Nat} (left : gx ≤ g) (right : gy ≤ h) :
    ∃ obs, Final.Target.runWithFrom a g x call = some obs ∧
      Final.Target.runWithFrom a h y call = some obs := by
  obtain ⟨_, _, xdecl, _, xr⟩ := hx
  obtain ⟨_, _, ydecl, _, yr⟩ := hy
  cases xdecl.symm.trans decl
  cases ydecl.symm.trans decl
  obtain ⟨r1, sr1, h1, _⟩ := xr a ha hne call hc
  obtain ⟨r2, sr2, h2, _⟩ := yr a ha hne call hc
  exact ⟨r1, h1 g left, (h2 h right).trans (congrArg some (sr2.unique sr1))⟩

/-- An executable partial compiler has no unchecked path, not even when the optimizer
returns a byte sequence without any resource guarantee. -/
theorem compileWith_no_output {Options : Type}
    {backend : SourceUnit → String → Options → Option Proposal}
    {opts : Options} {p : Proposal}
    (suggested : backend unit name opts = some p)
    (failed : (p.bind unit name).check = false ∨ 2 ^ 64 ≤ p.witness.gas) :
    compileWith backend unit name opts = none := by
  unfold compileWith
  rw [suggested]
  rcases failed with bad | large
  · simp [bad, guard]
  · simp [Proposal.bind, Subject.boundFor, guard]
    exact fun _ _ => large

/-- Single statement used at replay. When the checked subject publishes a
representable bound, include the fuel-independent result too. The compiler
interface refuses to return code in the unbounded case. -/
def Subject.Output (s : Subject) : Prop :=
  s.Expected ∧ match s.bound with
    | some g => Implements s.unit s.contract s.bytes g
    | none => 2 ^ 64 ≤ s.w.gas

theorem Subject.output (s : Subject) (h : s.check = true) : s.Output := by
  have he := Subject.of_check s h
  refine ⟨he, ?_⟩
  cases hg : s.bound with
  | some g => exact Subject.implements he hg
  | none =>
    obtain ⟨c, _, _, _, _, _, bound⟩ := he
    unfold Subject.Resources at bound
    rw [hg] at bound
    exact bound

theorem Subject.output_inhabited (s : Subject) (h : s.Output) : s.InhabitedScope :=
  s.inhabited h.1

/-- info: 'Certify.Translation.compileWith_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileWith_correct

/-- info: 'Certify.Translation.Implements.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Implements.agree

/-- info: 'Certify.Translation.Implements.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Implements.transfer

/-- info: 'Certify.Translation.compileWith_no_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileWith_no_output

/-- info: 'Certify.Translation.Subject.output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Subject.output

end Certify.Translation
