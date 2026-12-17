import Certify.Translation.Passes

/-!
# Concrete executions as checkable data

A search may report the outcome of an invocation, including a sufficient
gas reserve and some slots of interest. Reexecute the final EVM IR, not
a symbolic approximation. A claim about that result then follows on the
source, every row and the exact bytes of any checked translation. Neither
success of the search nor the absence of a result is a proof.
-/

namespace Certify.Translation

open SolarTV SolidCore.Refinement SolidCore.Refinement.Universal SolidCore.Solidity.TypeCheck

structure Invocation where
  sender : Nat
  selector : Nat
  value : Nat
  args : List Nat
  storage : List (Nat × Nat)
  deriving Lean.ToExpr, Inhabited

structure Receipt where
  blocks : Nat
  reserve : Nat
  success : Bool
  output : List Nat
  logs : List (List Nat × List Nat)
  slots : List (Nat × Nat)
  deriving Lean.ToExpr, Inhabited

namespace Invocation

def call (x : Invocation) : Call := ⟨Abi.calldata x.selector x.args, x.value, x.storage⟩

def admissible (x : Invocation) (s : Subject) : Bool :=
  x.sender < 2 ^ 160 && x.sender != selfAddress && x.selector < 2 ^ 32 &&
  x.value < 2 ^ 256 && x.args.all (· < 2 ^ 256) &&
  s.abi.contains (x.selector, x.args.length)

def run (x : Invocation) (s : Subject) (n : Nat) : Option Observable :=
  (EVM.Program.run (oracleFrom x.sender) s.w.path.last x.call n).map
    fun r => Machine.observe x.call r.2 r.1

def count (x : Invocation) (s : Subject) (cap : Nat) : Option Nat :=
  Cost.count (EVM.Program.block (oracleFrom x.sender) x.call s.w.path.last) cap
    (0, [], Machine.State.initial x.call) 0

/-- Either report the actual halt and a sufficient budget or give no estimate. -/
def inspect (x : Invocation) (s : Subject) (cap : Nat) (slots : List Nat) : Option Receipt := do
  guard (x.admissible s)
  let n ← x.count s cap
  let o ← x.run s n
  return ⟨n, s.w.assembly.bound n, o.success, o.output, o.logs, slots.map (fun k => (k, o.storage k))⟩

variable {s : Subject} {x : Invocation} {c : CheckedContract} {o : Observable} {r : Receipt}

theorem valid (hi : matchesInterface s.abi c = true) (ok : x.admissible s = true) :
    x.sender < 2 ^ 160 ∧ x.sender ≠ selfAddress ∧ Certificate.valid c x.call := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    List.all_eq_true, List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨sender, ne⟩, _⟩, hv⟩, hw⟩, key⟩ := ok
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hi).1).2 _ key)
  obtain ⟨fn, hf, pair⟩ := List.mem_map.mp mem
  exact ⟨sender, ne, x.storage, x.value, by simp [Generic.Covers], hv, fn, hf, x.args,
    (congrArg Prod.snd pair).symm, hw, congrArg
      (fun sel : Nat => Call.mk (Abi.calldata sel x.args) x.value x.storage) (congrArg Prod.fst pair).symm⟩

theorem reached {n : Nat} (ran : x.run s n = some o) :
    rowResult (.evm s.w.path.last) x.sender x.call o := by
  obtain ⟨result, hit, rfl⟩ := Option.map_eq_some_iff.mp ran
  exact Option.map_eq_some_iff.mpr ⟨result, EVM.Program.layer.result_of_ends ⟨n, hit⟩, rfl⟩

/-- Every field here is about the actual transaction result. Slots not
listed in the receipt are still covered by equality of the observations. -/
def Records (x : Invocation) (s : Subject) (r : Receipt) (o : Observable) : Prop :=
  x.run s r.blocks = some o ∧ x.count s r.blocks = some r.blocks ∧
  s.reserve? x.sender x.call r.blocks = some r.reserve ∧
  o.success = r.success ∧ o.output = r.output ∧ o.logs = r.logs ∧
  ∀ p ∈ r.slots, o.storage p.1 = p.2

def check (x : Invocation) (s : Subject) (r : Receipt) : Bool :=
  x.admissible s && x.count s r.blocks == some r.blocks && s.w.assembly.bound r.blocks == r.reserve &&
    (x.run s r.blocks).any fun o => o.success == r.success && o.output == r.output &&
      o.logs == r.logs && r.slots.all (fun p => o.storage p.1 == p.2)

def Realizes (x : Invocation) (s : Subject) (c : CheckedContract) (r : Receipt)
    (o : Observable) : Prop :=
  x.sender < 2 ^ 160 ∧ x.sender ≠ selfAddress ∧ Certificate.valid c x.call ∧
  x.Records s r o ∧ SourceResult c x.sender x.call o ∧
  (∀ row ∈ s.stages, rowResult row x.sender x.call o) ∧
  (∀ g ≥ r.reserve, Final.Target.runWithFrom x.sender g s.bytes x.call = some o) ∧
  ∀ g out, Final.Target.runWithFrom x.sender g s.bytes x.call = some out →
    out = o ∨ (Shapes.Inert x.call out ∧ g < r.reserve)

theorem sound (correct : s.RuntimeCorrect) (decl : CheckedInput.contract s.unit s.contract = .ok c)
    (ok : x.check s r = true) : ∃ o, x.Realizes s c r o := by
  obtain ⟨d, hd, hi, _, all, _⟩ := correct.1.1
  cases hd.symm.trans decl
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨input, steps⟩, cost⟩, obs⟩ := ok
  have price : s.reserve? x.sender x.call r.blocks = some r.reserve :=
    (congrArg (Option.map s.w.assembly.bound) steps).trans (congrArg some cost)
  obtain ⟨ha, ne, hv⟩ := valid hi input
  cases ran : x.run s r.blocks with
  | none => simp [ran] at obs
  | some o =>
    simp only [ran, Option.any_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at obs
    have edge := all (.evm s.w.path.last) (by simp [Subject.stages, Universal.Path.tail])
    have src := (edge x.sender ha ne x.call hv o).mpr (reached ran)
    obtain ⟨out, src', high, low⟩ := correct.2.2.sound decl ha ne hv price
    cases src.unique src'
    exact ⟨o, ha, ne, hv, ⟨ran, steps, price, obs.1.1.1, obs.1.1.2, obs.1.2, obs.2⟩, src,
      fun row hr => (all row hr x.sender ha ne x.call hv o).mp src, high, low⟩

/-- A reserve returned by the interpreter can always be checked against
the same subject. This needs no totality assumption. -/
theorem inspect_ok {cap : Nat} {slots : List Nat} (hit : x.inspect s cap slots = some r) :
    x.check s r = true := by
  unfold inspect at hit
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure, Option.some.injEq] at hit
  obtain ⟨_, ok, n, counted, o, ran, rfl⟩ := hit
  have ad : x.admissible s = true := by split at ok <;> first | assumption | contradiction
  have steps : x.count s n = some n := by
    obtain ⟨res, ended, _⟩ := Option.map_eq_some_iff.mp ran
    obtain ⟨k, _, le, _, eq⟩ := Cost.counted ended
    simp only [count, eq, Nat.zero_add] at counted ⊢
    split at counted
    · obtain rfl := Option.some.inj counted
      simp
    · contradiction
  simp [check, ad, steps, ran]

/-- info: 'Certify.Translation.Invocation.inspect_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inspect_ok
/-- info: 'Certify.Translation.Invocation.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sound
end Invocation
end Certify.Translation
