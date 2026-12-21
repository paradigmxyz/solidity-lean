import Certify.Audit.Premises

/-! # Tests of the premise audit (Certify/Audit/Premises.lean)

Each case states a small statement over stub premises (named as the registry and the name patterns
recognise them) and checks the audit's verdict: refused or not, and the reason. The refusing cases
are the controls of each refusal: a runner premise assumed directly, through a definition, through
a structure field, through an `Iff`, inside data and through a "Named hypothesis" docstring; a
witness premise with no witness, with a witness of a weaker instance, with one branch of a
disjunction as its witness, with a witness that drops a
hypothesis constraining it, and an unsatisfiable one; a premise in a spec's assumption list. The
accepting cases are their twins: a runner premise the statement claims, a witness premise with its
exact instance proved, an empty assumption list. -/

namespace Certify.Tests.Premises

open Lean Meta Certify.Audit.Premises

namespace Stub
/-- A runner premise (matched by the registry's name pattern `*Runner`). -/
def StaticRunner (g : Nat) : Prop := g < 10
def CalleesRun (g : Nat) : Prop := g < 20
/-- **Named hypothesis on the stub's runner**: matched by its docstring. -/
def Mystery : Prop := 1 = 1
/-- A witness premise (`*Separated`), satisfiable. -/
def FootSeparated (k : Nat) : Prop := k < 3
/-- A witness premise with no instance, like a global separation over 2^320 keys. -/
def AllSeparated (k : Nat) : Prop := k < 0
structure Spec where
  assumptions : List Prop
def Spec.Assumed (s : Spec) : Prop := ∀ A ∈ s.assumptions, A
structure Shape (P : Nat → Prop) : Prop where
  inhabited : ∃ g : Nat, g = g
  equiv : ∀ g, P g → g = g
def Wrap (g : Nat) : Prop := StaticRunner g → g = g
/-- Data named like a premise (as EthLib's `MessageRunner` is a type): not a premise. -/
def MsgRunner : Type := Nat → Nat
/-- **Named hypothesis**-style docstring on data: not a premise either. -/
def dataHyp : Nat := 3
def runWith (r : MsgRunner) (g : Nat) : Nat := r g
/-- An indexed family whose constructor carries a runner premise. -/
inductive IBad : Nat → Prop
  | mk : StaticRunner 3 → IBad 0
/-- A recursive one. -/
inductive RBad : Prop
  | base : StaticRunner 3 → RBad
  | step : RBad → RBad
/-- An indexed family that reaches no premise. -/
inductive IGood : Nat → Prop
  | mk : IGood 0
mutual
/-- A cycle: `CycA` reaches `CycB` before the premise; `CycB` reaches it only through `CycA`. -/
inductive CycA : Prop
  | mk : CycB → StaticRunner 3 → CycA
inductive CycB : Prop
  | mk : CycA → CycB
end
/-- A wide witness premise, satisfiable on 0..9. -/
def WideSeparated (k : Nat) : Prop := k < 10
end Stub

/-- A stub of the certified shape under its real name, its valid calls at index 3, with its own
inhabited field. -/
structure _root_.SolidCore.Refinement.Shapes.Compiled (_a _b _c : Nat) (Valid : Nat → Prop) : Prop where
  inhabited : ∃ x, Valid x
  all : ∀ x, Valid x → x = x

open Stub

/-- The audit of NAME's value (its type for a theorem), with the theorems of NAME's namespace as
candidate witnesses: refused or not, and a word its reason must contain. -/
def expect (n : Name) (refused : Bool) (needle : String := "") : MetaM Unit := do
  let env ← getEnv
  let some ci := env.find? n | throwError "no constant {n}"
  let stmt := match ci with | .defnInfo d => d.value | _ => ci.type
  let ns := n.getPrefix
  let cands := env.constants.fold (init := #[]) fun acc k v =>
    match v with
    | .thmInfo t => if ns.isPrefixOf k then acc.push (k, t.type) else acc
    | _ => acc
  let (fs, err?) ← audit stmt cands
  let why := err?.getD ""
  let all := "; ".intercalate (fs.toList.map (·.describe))
  if err?.isSome != refused then
    throwError "{n}: expected refused = {refused}, got {err?.isSome}: {why} [{all}]"
  unless needle.isEmpty || ((why ++ all).splitOn needle).length > 1 do
    throwError "{n}: the reason does not say {needle}: {why} [{all}]"

-- Runner premises: assumed, refused wherever they hide.
def r1 : Prop := ∀ g, StaticRunner g → g < 10
#eval expect ``r1 true "runner premise Certify.Tests.Premises.Stub.StaticRunner is a hypothesis"
def r2 : Prop := Wrap 3
#eval expect ``r2 true "[unfold Certify.Tests.Premises.Stub.Wrap]"
def r3 : Prop := Shape CalleesRun
#eval expect ``r3 true "runner premise Certify.Tests.Premises.Stub.CalleesRun is a hypothesis"
def r4 : Prop := StaticRunner 3 ↔ True
#eval expect ``r4 true "StaticRunner is a hypothesis"
open Classical in
def r5 : Prop := (if StaticRunner 3 then 1 else 0) = 1
#eval expect ``r5 true "is a unknown"
def r6 : Prop := Mystery → 2 = 2
#eval expect ``r6 true "runner premise Certify.Tests.Premises.Stub.Mystery is a hypothesis"
def r7 : Prop := ¬ StaticRunner 30
#eval expect ``r7 true "StaticRunner is a hypothesis"
-- Data named or documented like a premise is not one: a run built on a runner type.
def d1 : Prop := ∀ r : MsgRunner, ∀ g, runWith r g = r g → dataHyp = 3
#eval expect ``d1 false ""
-- A premise inside an indexed or recursive family's constructors: polarity unknown, refused.
def i1 : Prop := IBad 0 → 1 = 1
#eval expect ``i1 true "[inductive Certify.Tests.Premises.Stub.IBad]"
def i2 : Prop := RBad → 1 = 1
#eval expect ``i2 true "[inductive Certify.Tests.Premises.Stub.RBad]"
-- Its twin: an indexed family that reaches none is no obstacle.
def i3 : Prop := IGood 0 → StaticRunner 3
#eval expect ``i3 false "is a claim"
-- Reachability across a cycle: asking about CycA first must not cache CycB as reaching nothing.
#eval show MetaM Unit from do
  let ((b, _), _) ← ((do let _ ← mentions ``CycA; mentions ``CycB).run {}).run {}
  unless b do throwError "CycB reaches StaticRunner through CycA, but mentions says no"
-- A premise inside the arguments of a recognised premise: its polarity is unknown.
open Classical in
def g1 : Prop := StaticRunner (if CalleesRun 1 then 1 else 0)
#eval expect ``g1 true "[argument of Certify.Tests.Premises.Stub.StaticRunner]"
-- Its twin: plain arguments.
def g2 : Prop := StaticRunner (1 + 2)
#eval expect ``g2 false "is a claim"
-- Their twins: claimed, so proved by the statement.
def a1 : Prop := StaticRunner 3 ∧ ∃ g, CalleesRun g
#eval expect ``a1 false "is a claim"
def a2 : Prop := (StaticRunner 3 → False) → False
#eval expect ``a2 false "is a claim"

-- Witness premises: assumed only with the exact instance proved.
namespace w1
def S : Prop := ∀ k, FootSeparated k → k < 3
end w1
#eval expect ``w1.S true "no theorem of the run proves its satisfiable instance"
namespace w2
def S : Prop := ∀ k, FootSeparated k → k < 3
theorem inst : ∃ k, FootSeparated k := ⟨0, (by decide : 0 < 3)⟩
end w2
#eval expect ``w2.S false "proved by Certify.Tests.Premises.w2.inst"
-- Jointly with the hypothesis that constrains it: k > 5 and k < 3 have no instance, and the
-- instance of FootSeparated alone does not count.
namespace w3
def S : Prop := ∀ k, k > 5 → FootSeparated k → k < 3
theorem weaker : ∃ k, FootSeparated k := ⟨0, (by decide : 0 < 3)⟩
end w3
#eval expect ``w3.S true "∃ (k : Nat), k > 5 ∧ FootSeparated k"
-- The obligation is the statement's whole instance: every hypothesis, on every binder.
namespace w4
def S : Prop := ∀ j, j > 5 → ∀ k, FootSeparated k → k < 3
theorem inst : ∃ j, j > 5 ∧ ∃ k, FootSeparated k := ⟨6, by decide, 0, (by decide : 0 < 3)⟩
end w4
#eval expect ``w4.S false "proved by Certify.Tests.Premises.w4.inst"
-- An unsatisfiable premise (no witness can be proved) is refused.
namespace w5
def S : Prop := ∀ k, AllSeparated k → False
theorem weaker : ∃ k, AllSeparated k ∨ True := ⟨0, Or.inr trivial⟩
end w5
#eval expect ``w5.S true "AllSeparated is a hypothesis"
-- Inside a structure field, through its parameter.
namespace w6
def S : Prop := Shape FootSeparated
theorem inst : ∃ g, FootSeparated g := ⟨0, (by decide : 0 < 3)⟩
end w6
#eval expect ``w6.S false "proved by Certify.Tests.Premises.w6.inst"
namespace w7
def S : Prop := Shape FootSeparated
end w7
#eval expect ``w7.S true "field Certify.Tests.Premises.Stub.Shape.mk.equiv"

-- A claim the statement makes outright is a witness too; a claim under a binder is not.
namespace w8
def S : Prop := (∃ k, FootSeparated k) ∧ ∀ k, FootSeparated k → k < 3
end w8
#eval expect ``w8.S false "proved by statement_claim"
namespace w9
def S : Prop := ∀ _j : Nat, (∃ k, FootSeparated k) ∧ ∀ k, FootSeparated k → k < 3
end w9
#eval expect ``w9.S true "no theorem of the run proves"
-- A later hypothesis on the same binder is part of the instance: FootSeparated 0 holds, but no k
-- with FootSeparated k has k > 5, so the weaker theorem is no witness.
namespace w13
def S : Prop := ∀ k, FootSeparated k → k > 5 → k < 3
theorem weaker : ∃ k, FootSeparated k := ⟨0, (by decide : 0 < 3)⟩
end w13
#eval expect ``w13.S true "∃ (k : Nat), FootSeparated k ∧ k > 5"
-- Its twin: the joint instance proved.
namespace w14
def S : Prop := ∀ k, FootSeparated k → k < 2 → k < 3
theorem inst : ∃ k, FootSeparated k ∧ k < 2 := ⟨0, (by decide : 0 < 3), by decide⟩
end w14
#eval expect ``w14.S false "proved by Certify.Tests.Premises.w14.inst"
-- A later hypothesis inside a conjunction of the conclusion is part of the instance too.
namespace w15
def S : Prop := ∀ k, FootSeparated k → (k > 5 → k < 3) ∧ True
theorem weaker : ∃ k, FootSeparated k := ⟨0, (by decide : 0 < 3)⟩
end w15
#eval expect ``w15.S true "∃ (k : Nat), FootSeparated k ∧ k > 5"

-- A later hypothesis under an applied lambda is read through, as the main walk reads it.
namespace w16
def S : Prop := ∀ k, FootSeparated k → (fun Q : Prop => Q) (k > 5 → k < 3)
theorem weaker : ∃ k, FootSeparated k := ⟨0, (by decide : 0 < 3)⟩
end w16
#eval expect ``w16.S true "∃ (k : Nat), FootSeparated k ∧ k > 5"

-- Opening an existential keeps its sibling constraints: the obligation of Sep x below
-- `∃ x, x > 5 ∧ (Sep x → …)` is `∃ x, x > 5 ∧ Sep x`, which no x meets.
namespace w17
def S : Prop := ∃ x, x > 5 ∧ (FootSeparated x → x < 3)
theorem weaker : ∃ x, FootSeparated x := ⟨0, (by decide : 0 < 3)⟩
end w17
#eval expect ``w17.S true "> 5 ∧ FootSeparated"
-- Its twin: a satisfiable sibling constraint with its joint witness.
namespace w18
def S : Prop := ∃ x, x < 2 ∧ (FootSeparated x → x < 3)
theorem inst : ∃ x, x < 2 ∧ FootSeparated x := ⟨0, by decide, (by decide : 0 < 3)⟩
end w18
#eval expect ``w18.S false "proved by Certify.Tests.Premises.w18.inst"

-- A disjunct is not entailed: one branch of an `Or` the statement claims is no witness.
namespace w11
def S : Prop := ((∃ k, FootSeparated k) ∨ True) ∧ ∀ k, FootSeparated k → k < 3
end w11
#eval expect ``w11.S true "no theorem of the run proves"
-- The same claim as a conjunct is.
namespace w12
def S : Prop := ((∃ k, FootSeparated k) ∧ True) ∧ ∀ k, FootSeparated k → k < 3
end w12
#eval expect ``w12.S false "proved by statement_claim"
-- A closed hypothesis needs a proof of itself: an unsatisfiable one never has one.
namespace w10
def S : Prop := AllSeparated 0 → False
theorem near : AllSeparated 0 ∨ True := Or.inr trivial
end w10
#eval expect ``w10.S true "satisfiable instance AllSeparated 0"

-- A spec's assumption list: a premise in it is refused; the empty list says nothing.
def specBad : Spec := ⟨[StaticRunner 3]⟩
def s1 : Prop := specBad.Assumed → 1 = 1
#eval expect ``s1 true "is a unknown"
def specGood : Spec := ⟨[]⟩
def s2 : Prop := specGood.Assumed → StaticRunner 3
#eval expect ``s2 false "is a claim"

-- The instance walk (sat) reads what the premise walk reads: projections, applied lambdas, and
-- pins under a definition.
def expectSat (n : Name) (want : String) : MetaM Unit := do
  let some (.defnInfo d) := (← getEnv).find? n | throwError "no definition {n}"
  let got := toString (← ppExpr (← instanceOfStatement d.value))
  unless got == want do throwError "{n}: instance {got}, expected {want}"
structure Wrap where
  P : Prop
def f1 : Prop := (Wrap.mk (∀ k : Nat, k < 0 → True)).P
#eval expectSat ``f1 "∃ k, k < 0"
def f2 : Prop := (fun Q : Prop => Q) (∀ k : Nat, k < 0 → True)
#eval expectSat ``f2 "∃ k, k < 0"
def Pin (c : Nat) : Prop := c = 5 ∧ ∀ x : Nat, x < c → True
def f3 : Prop := ∃ c : Nat, Pin c
#eval expectSat ``f3 "∃ c, c = 5 ∧ ∃ x, x < c"

-- One witness for every guard together: two guarded siblings, each satisfiable alone (x = 6,
-- x = 1), never together. Separate theorems for each do not count.
namespace j1
def S : Prop := ∃ x, (x > 5 → WideSeparated x → True) ∧ (x < 2 → WideSeparated x → True)
-- Each guard's own obligation, with the sibling read as a constraint, as r6 built them: met by
-- w = 6 and w = 1, never one w.
theorem a : ∃ w, (w < 2 → WideSeparated w → True) ∧ w > 5 ∧ WideSeparated w :=
  ⟨6, fun _ _ => trivial, by decide, (by decide : 6 < 10)⟩
theorem b : ∃ w, (w > 5 → WideSeparated w → True) ∧ w < 2 ∧ WideSeparated w :=
  ⟨1, fun _ _ => trivial, by decide, (by decide : 1 < 10)⟩
end j1
#eval expect ``j1.S true "no theorem of the run proves"
-- Its twin: guards that hold together, with their joint witness.
namespace j2
def S : Prop := ∃ x, (x > 5 → WideSeparated x → True) ∧ (x < 8 → WideSeparated x → True)
theorem inst : ∃ x, (x > 5 ∧ WideSeparated x) ∧ (x < 8 ∧ WideSeparated x) :=
  ⟨6, ⟨by decide, (by decide : 6 < 10)⟩, by decide, (by decide : 6 < 10)⟩
end j2
#eval expect ``j2.S false "proved by Certify.Tests.Premises.j2.inst"
-- A dependent data binder constrains the witness: Fin 0 is empty, so x = 0 does not count.
namespace dd1
def S : Prop := ∃ x, ∃ (_ : Fin x), (FootSeparated x → True)
theorem weaker : ∃ x, FootSeparated x := ⟨0, (by decide : 0 < 3)⟩
end dd1
#eval expect ``dd1.S true "no theorem of the run proves"
namespace dd2
def S : Prop := ∃ x, ∃ (_ : Fin x), (FootSeparated x → True)
theorem inst : ∃ x, ∃ (_ : Fin x), FootSeparated x := ⟨1, 0, (by decide : 1 < 3)⟩
end dd2
#eval expect ``dd2.S false "proved by Certify.Tests.Premises.dd2.inst"
-- A constraint inside a proposition-valued structure stays in the instance.
structure PS (x : Nat) : Prop where
  a : x = 5
  b : x < 3 → True
def ps : Prop := ∃ x, PS x
#eval expectSat ``ps "∃ x, x = 5 ∧ x < 3"

-- A bounded quantifier over a closed list literal is its finite conjunction: over the empty list
-- it asks for nothing, over [1, 2] for each member; over a list the statement does not fix it is
-- read as an existential.
def b1 : Prop := ∀ x ∈ ([] : List Nat), x < 0 → True
#eval expectSat ``b1 "True"
def b2 : Prop := ∀ x ∈ [1, 2], x > 0 → True
#eval expectSat ``b2 "1 > 0 ∧ 2 > 0"
def b3 : Prop := ∀ l : List Nat, ∀ x ∈ l, x > 0 → True
#eval expectSat ``b3 "∃ l x, x ∈ l ∧ x > 0"
-- A field of a bound variable applied to data is an atom, as a local predicate is.
def l1 : Prop := ∀ e : Nat × (Nat → Prop), ∃ n, e.2 n ∧ (n > 3 → True)
#eval expectSat ``l1 "∃ e n, e.snd n ∧ n > 3"

-- Coverage by construction: a premise inside an atom the instance does not open (an Iff) is not
-- covered by a conjunct about another value (Sep 0), and the instance is not built at all.
namespace cv1
def S : Prop := (FootSeparated 0 → True) ∧ ∀ x : Nat, (True ↔ (FootSeparated x → True))
-- r7 matched the Iff's Sep x to this conjunct and accepted the statement with it.
theorem inst : FootSeparated 0 := (by decide : 0 < 3)
end cv1
#eval expect ``cv1.S true "the statement's instance does not cover it"
-- Its twin: the same premise where the instance opens it.
namespace cv2
def S : Prop := (FootSeparated 0 → True) ∧ ∀ x : Nat, (FootSeparated x → True)
theorem inst : FootSeparated 0 ∧ ∃ x, FootSeparated x := ⟨(by decide : 0 < 3), 0, (by decide : 0 < 3)⟩
end cv2
#eval expect ``cv2.S false "proved by Certify.Tests.Premises.cv2.inst"
-- A bounded quantifier over a closed list that does not reduce to a literal is not read as one
-- witness: the instance is refused.
def expectSatThrows (n : Name) (needle : String) : MetaM Unit := do
  let some (.defnInfo d) := (← getEnv).find? n | throwError "no definition {n}"
  let r ← try let i ← instanceOfStatement d.value; pure (some (toString (← ppExpr i))) catch e => do
    let m ← e.toMessageData.toString
    unless (m.splitOn needle).length > 1 do throwError "{n}: refused, but not for {needle}: {m}"
    pure none
  if let some i := r then throwError "{n}: expected a refusal, got {i}"
opaque OL : List Nat
def bo : Prop := ∀ x ∈ OL, x > 0 → True
#eval expectSatThrows ``bo "does not reduce to a list literal"

-- A premise nested under an implication inside a hypothesis: a witness of the hypothesis (with P
-- false) does not establish it, so the instance is refused.
namespace ne1
def S : Prop := ∀ x : Nat, (x > 5 → FootSeparated x) → True
theorem inst : ∃ x : Nat, x > 5 → FootSeparated x := ⟨0, fun h => absurd h (by decide)⟩
end ne1
#eval expect ``ne1.S true "the statement's instance does not cover it"
-- Its twin: the premise opened through a conjunction and an existential inside the hypothesis.
namespace ne2
def S : Prop := ∀ x : Nat, (x < 2 ∧ ∃ y : Nat, y = x ∧ FootSeparated y) → True
theorem inst : ∃ x : Nat, x < 2 ∧ ∃ y : Nat, y = x ∧ FootSeparated y :=
  ⟨0, by decide, 0, rfl, (by decide : 0 < 3)⟩
end ne2
#eval expect ``ne2.S false "proved by Certify.Tests.Premises.ne2.inst"
-- A bounded quantifier whose membership is not List's own is not expanded as a list literal.
def OddMem : Membership Nat (List Nat) := ⟨fun _ _ => False⟩
def bm : Prop := ∀ x, @Membership.mem Nat (List Nat) OddMem [1] x → x > 0 → True
#eval expectSat ``bm "∃ x, x ∈ [1] ∧ x > 0"

-- A bounded quantifier over a list the instance fixes, whose body is only a constraint: kept
-- whole, so a list of length 0 asks for no member (a function with no parameters).
def f5 : Prop := ∀ n : Nat, n = 0 → ∃ args : List Nat, args.length = n ∧ ∀ a ∈ args, a < 5
#eval expectSat ``f5 "∃ n, n = 0"
def f5b : Prop := ∀ n : Nat, n = 0 → ∃ args : List Nat, args.length = n ∧ (∀ a ∈ args, a < 5) ∧ (n < 3 → True)
#eval expectSat ``f5b "∃ n, n = 0 ∧ ∃ args, args.length = n ∧ (∀ (a : Nat), a ∈ args → a < 5) ∧ n < 3"
-- Its control: a body with a hypothesis still asks for one member.
def f5c : Prop := ∀ l : List Nat, ∀ a ∈ l, a > 0 → True
#eval expectSat ``f5c "∃ l a, a ∈ l ∧ a > 0"

-- Inside a shape's valid calls only the shape's inhabited field covers a premise: valid calls
-- that do not open (a premise under an implication) are refused, not credited to the instance.
namespace sh1
def S : Prop := SolidCore.Refinement.Shapes.Compiled 0 0 0 (fun x => x > 5 → FootSeparated x)
theorem inst : True := trivial
end sh1
#eval expect ``sh1.S true "the statement's instance does not cover it"
-- Its twin: valid calls that open.
namespace sh2
def S : Prop := SolidCore.Refinement.Shapes.Compiled 0 0 0 (fun x => x < 2 ∧ FootSeparated x)
theorem inst : True := trivial
end sh2
#eval expect ``sh2.S false "proved by Certify.Tests.Premises.sh2.inst"
-- A proof binder's type is in the instance: ∃ (h : Sep 0 → True), True needs Sep 0.
namespace pb1
def S : Prop := ∃ (_ : FootSeparated 0 → True), True
theorem inst : True := trivial
end pb1
#eval expect ``pb1.S true "no theorem of the run proves"
namespace pb2
def S : Prop := ∃ (_ : FootSeparated 0 → True), True
theorem inst : FootSeparated 0 := (by decide : 0 < 3)
end pb2
#eval expect ``pb2.S false "proved by Certify.Tests.Premises.pb2.inst"
-- A data binder whose type reaches a premise is refused, under ∀ and under ∃: the instance would
-- not hold the premise's hypotheses. Their twins, over a type that reaches none, have instances.
def db1 : Prop := ∀ x : {k : Nat // FootSeparated k}, x.1 = x.1
#eval expectSatThrows ``db1 "a premise inside the type of a binder"
def db2 : Prop := ∃ x : {k : Nat // FootSeparated k}, x.1 = 0
#eval expectSatThrows ``db2 "a premise inside the type of an existential binder"
def db3 : Prop := ∀ x : {k : Nat // k < 3}, x.1 = x.1
#eval expectSat ``db3 "∃ x, True"
def db4 : Prop := ∃ x : {k : Nat // k < 3}, x.1 = 0 ∧ ∀ j : Nat, j < x.1 → True
#eval expectSat ``db4 "∃ x, x.val = 0 ∧ ∃ j, j < x.val"

-- Inside a hypothesis, an existential's proof binder type is opened too: a witness with x = 0
-- satisfies ∃ (_ : x > 5 → Sep x), True without Sep, so it is refused.
namespace hb1
def S : Prop := ∀ x : Nat, (∃ (_ : x > 5 → FootSeparated x), True) → True
theorem inst : ∃ x : Nat, ∃ (_ : x > 5 → FootSeparated x), True := ⟨0, fun h => absurd h (by decide), trivial⟩
end hb1
#eval expect ``hb1.S true "the statement's instance does not cover it"
-- Its twin: a proof binder type that opens.
namespace hb2
def S : Prop := ∀ x : Nat, (∃ (_ : x < 2 ∧ FootSeparated x), True) → True
theorem inst : ∃ x : Nat, (x < 2 ∧ FootSeparated x) ∧ ∃ (_ : x < 2 ∧ FootSeparated x), True :=
  ⟨0, ⟨by decide, (by decide : 0 < 3)⟩, ⟨by decide, (by decide : 0 < 3)⟩, trivial⟩
end hb2
#eval expect ``hb2.S false "proved by Certify.Tests.Premises.hb2.inst"
-- Inside a hypothesis, a data binder's type that reaches a premise is refused: the instance
-- would hide the premise in the subtype. Its twin, a premise in the body, is a conjunct.
def hd1 : Prop := ∀ y : Nat, (∃ _ : {k : Nat // FootSeparated k}, y = 0) → True
#eval expectSatThrows ``hd1 "the type of an existential binder inside a hypothesis"
def hd2 : Prop := ∀ y : Nat, (∃ x : {k : Nat // k < 3}, x.1 = y ∧ FootSeparated y) → True
#eval expectSat ``hd2 "∃ y x, x.val = y ∧ FootSeparated y"
-- A shape that is one branch of a disjunction is not asserted: its inhabited field covers nothing.
namespace so1
def S : Prop := SolidCore.Refinement.Shapes.Compiled 0 0 0 (fun x => x < 2 ∧ FootSeparated x) ∨ True
theorem inst : True := trivial
end so1
#eval expect ``so1.S true "the statement's instance does not cover it"

-- A premise under a bounded quantifier over a literal list is not expanded away: over the empty
-- list the statement asks for a member it cannot have, so a witness of True does not count.
namespace bl1
def S : Prop := ∀ x ∈ ([] : List Nat), FootSeparated x → True
theorem inst : True := trivial
end bl1
#eval expect ``bl1.S true "no theorem of the run proves"
-- Its twin: a nonempty list, with the premise stated for one member.
namespace bl2
def S : Prop := ∀ x ∈ [1], FootSeparated x → True
theorem inst : ∃ x, x ∈ [1] ∧ FootSeparated x := ⟨1, by simp, (by decide : 1 < 3)⟩
end bl2
#eval expect ``bl2.S false "proved by Certify.Tests.Premises.bl2.inst"

-- An invariant premise: clean high bits of lone slots, assumed only as the conjunct of
-- `cleanValid R lone call` in a certified shape's valid calls, with the claim and the lifecycle
-- statement that bind it, stubbed under their real names. The shape's semantics, program and code
-- are its arguments 0, 1 and 3, its valid calls argument 4.
def _root_.SolidCore.Refinement.Shapes.CleanHigh (lone : List (Nat × Nat)) (st : Nat → Nat) : Prop :=
  ∀ p ∈ lone, st p.1 < 2 ^ p.2
def _root_.SolidCore.Refinement.Shapes.genericValid (fns : Nat) (s st : Nat → Nat) : Prop :=
  st 1 ≤ s 1 + fns
def _root_.SolidCore.Refinement.Shapes.cleanValid (R : (Nat → Nat) → Prop) (lone : List (Nat × Nat))
    (st : Nat → Nat) : Prop :=
  R st ∧ SolidCore.Refinement.Shapes.CleanHigh lone st
structure _root_.SolidCore.Verify.Generic.TranslationAt (S p ctx code : Nat) (Valid : (Nat → Nat) → Prop)
    (G : Nat) : Prop where
  inhabited : ∃ st, Valid st
  all : ∀ st, Valid st → st 0 < 2 ^ 160
structure _root_.SolidCore.Refinement.Shapes.StorageInvariant (S p : Nat) (Valid : (Nat → Nat) → Prop)
    (Inv : (Nat → Nat) → Prop) (init : Nat → Nat) : Prop where
  init : Inv init
  step : ∀ st, Valid st → Inv st
structure _root_.Verify.Lifecycle.Statement (fuel c initcode code ws : Nat) (s : Nat → Nat) : Prop where
  ok : c = c
namespace iv
open SolidCore.Refinement.Shapes SolidCore.Verify.Generic
/-- Valid calls from the constructor storage `s`, with clean high bits. -/
def V (s : Nat → Nat) (lone : List (Nat × Nat)) : (Nat → Nat) → Prop :=
  cleanValid (genericValid 0 s) lone
/-- The certified valid calls. -/
def Vc : (Nat → Nat) → Prop := V (fun _ => 0) [(0, 160)]
/-- The certified valid calls' CleanHigh as a plain conjunct, not through `cleanValid`. -/
def Vd : (Nat → Nat) → Prop := fun st => genericValid 0 (fun _ => 0) st ∧ CleanHigh [(0, 160)] st
/-- `cleanValid` about another storage than the call's. -/
def Vo : (Nat → Nat) → Prop := fun _ => cleanValid (genericValid 0 (fun _ => 0)) [(0, 160)] (fun _ => 0)
/-- The deployment of program 2 with code 0 leaving the storage `fun _ => 0`. -/
def LC : Prop := Verify.Lifecycle.Statement 0 2 0 0 0 (fun _ => 0)
end iv
section
open SolidCore.Refinement.Shapes SolidCore.Verify.Generic iv
-- Assumed in the shape's valid calls with no invariant claim: refused.
def iv1.S : Prop := TranslationAt 1 2 0 0 Vc 0
#eval expect ``iv1.S true "not proved invariant"
-- With the claim of the same semantics, program, valid calls and predicate beside the shape, from
-- the storage the lifecycle statement of that program and code deploys: accepted.
def iv2.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC
#eval expect ``iv2.S false "proved a storage invariant by SolidCore.Refinement.Shapes.StorageInvariant"
-- Without the lifecycle statement, its initial storage is not the deployed one: refused.
def iv2a.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0)
#eval expect ``iv2a.S true "lifecycle statement"
-- A lifecycle statement of another storage, program or code: refused.
def iv2b.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0) ∧
  Verify.Lifecycle.Statement 0 2 0 0 0 (fun _ => 1)
#eval expect ``iv2b.S true "not proved invariant"
def iv2c.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0) ∧
  Verify.Lifecycle.Statement 0 3 0 0 0 (fun _ => 0)
#eval expect ``iv2c.S true "not proved invariant"
def iv2d.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0) ∧
  Verify.Lifecycle.Statement 0 2 0 5 0 (fun _ => 0)
#eval expect ``iv2d.S true "not proved invariant"
-- The claim is for another lone list: refused.
def iv3.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ StorageInvariant 1 2 Vc (CleanHigh [(1, 8)]) (fun _ => 0) ∧ LC
#eval expect ``iv3.S true "not proved invariant"
-- The claim is only one branch of a disjunction: refused.
def iv4.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ (StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0) ∨ True) ∧ LC
#eval expect ``iv4.S true "not proved invariant"
-- The claim is of another program: refused.
def iv5.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ StorageInvariant 1 3 Vc (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC
#eval expect ``iv5.S true "not proved invariant"
-- The claim is of another semantics: refused.
def iv6.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ StorageInvariant 4 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC
#eval expect ``iv6.S true "not proved invariant"
-- The claim starts from another storage than the valid calls name, though one deployed: refused.
def iv7.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 1) ∧
  Verify.Lifecycle.Statement 0 2 0 0 0 (fun _ => 1)
#eval expect ``iv7.S true "not proved invariant"
-- The claim is of other valid calls: refused.
def iv8.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ StorageInvariant 1 2 (V (fun _ => 1) [(0, 160)]) (CleanHigh [(0, 160)]) (fun _ => 1) ∧ LC
#eval expect ``iv8.S true "not proved invariant"
-- The claim is under a hypothesis the shape is not under: refused.
def iv9.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ (∀ n : Nat, n > 7 → StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0)) ∧ LC
#eval expect ``iv9.S true "not proved invariant"
-- Assumed outside any certified shape, with a claim: refused.
def iv10.S : Prop := StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC ∧
  ∀ st : Nat → Nat, CleanHigh [(0, 160)] st → st 0 < 2 ^ 160
#eval expect ``iv10.S true "only the conjunct of SolidCore.Refinement.Shapes.cleanValid"
-- The shape, the claim and the lifecycle statement under the same program binder: accepted.
def iv11.S : Prop := ∃ c : Nat, c = 2 ∧ TranslationAt 1 c 0 0 Vc 0 ∧ StorageInvariant 1 c Vc (CleanHigh [(0, 160)]) (fun _ => 0) ∧
  Verify.Lifecycle.Statement 0 c 0 0 0 (fun _ => 0)
#eval expect ``iv11.S false "proved a storage invariant"
-- The claim outside that binder, of a fixed program, does not bind the shape's: refused.
def iv12.S : Prop := StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC ∧ ∃ c : Nat, c = 2 ∧ TranslationAt 1 c 0 0 Vc 0
#eval expect ``iv12.S true "not proved invariant"
-- CleanHigh as a plain conjunct of the valid calls, not through cleanValid: refused.
def iv13.S : Prop := TranslationAt 1 2 0 0 Vd 0 ∧ StorageInvariant 1 2 Vd (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC
#eval expect ``iv13.S true "only the conjunct of SolidCore.Refinement.Shapes.cleanValid"
-- cleanValid about another storage than the call's own: refused.
def iv14.S : Prop := TranslationAt 1 2 0 0 Vo 0 ∧ StorageInvariant 1 2 Vo (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC
#eval expect ``iv14.S true "only the conjunct of SolidCore.Refinement.Shapes.cleanValid"
-- A claim of StorageInvariant is walked like any claim: a runner premise its valid calls assume
-- is refused, whether or not the claim binds a shape.
def iv15.S : Prop := StorageInvariant 9 9 (fun _ => StaticRunner 3) (fun _ => True) (fun _ => 0)
#eval expect ``iv15.S true "runner premise Certify.Tests.Premises.Stub.StaticRunner is a hypothesis"
-- Valid calls that ignore their call, assuming cleanValid of another bound variable: the hypothesis
-- is not the valid calls applied to that variable, so nothing fills in the call: refused.
def Vz : (Nat → Nat) → Prop := fun _ => ∃ y : Nat → Nat, cleanValid (genericValid 0 (fun _ => 0)) [(0, 160)] y
def iv16.S : Prop := TranslationAt 1 2 0 0 Vz 0 ∧ StorageInvariant 1 2 Vz (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC
#eval expect ``iv16.S true "not proved invariant"
-- An identical claim in another scope (under a hypothesis) gets no credit from the bound one: its
-- own valid calls' conjunct is refused.
def iv17.S : Prop := TranslationAt 1 2 0 0 Vc 0 ∧ StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC ∧
  ∀ n : Nat, n > 7 → StorageInvariant 1 2 Vc (CleanHigh [(0, 160)]) (fun _ => 0)
#eval expect ``iv17.S true "bound to no certified shape"
-- A lifecycle claim's arguments are audited as data: a premise inside one is refused.
open Classical in
def iv18.S : Prop := Verify.Lifecycle.Statement 0 2 0 0 0 (fun _ => if StaticRunner 3 then 0 else 0)
#eval expect ``iv18.S true "is a unknown"
-- Valid calls about an outer variable, not the shape's call binder: the hypothesis is the valid
-- calls applied to the binder, and matches after reduction, but cleanValid's call is another
-- variable: refused.
def iv19.S : Prop := ∀ y : Nat → Nat,
  TranslationAt 1 2 0 0 (fun _ => cleanValid (genericValid 0 (fun _ => 0)) [(0, 160)] y) 0 ∧
  StorageInvariant 1 2 (fun _ => cleanValid (genericValid 0 (fun _ => 0)) [(0, 160)] y) (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC
#eval expect ``iv19.S true "not proved invariant"
-- cleanValid in one branch of a disjunction of the valid calls: not a required conjunct, refused.
def Vor : (Nat → Nat) → Prop := fun st => cleanValid (genericValid 0 (fun _ => 0)) [(0, 160)] st ∨ st 2 = 0
def iv20.S : Prop := TranslationAt 1 2 0 0 Vor 0 ∧ StorageInvariant 1 2 Vor (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC
#eval expect ``iv20.S true "not proved invariant"
-- cleanValid as the consequent of an implication inside the valid calls: the hypothesis asserts
-- neither side, so storage need not be clean: refused.
def Vimp : (Nat → Nat) → Prop := fun st => False → cleanValid (genericValid 0 (fun _ => 0)) [(0, 160)] st
def iv21.S : Prop := TranslationAt 1 2 0 0 Vimp 0 ∧ StorageInvariant 1 2 Vimp (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC
#eval expect ``iv21.S true "not proved invariant"
-- cleanValid under a binder inside the valid calls, over an empty type: not asserted, refused.
def Vall : (Nat → Nat) → Prop := fun st => ∀ _ : Empty, cleanValid (genericValid 0 (fun _ => 0)) [(0, 160)] st
def iv22.S : Prop := TranslationAt 1 2 0 0 Vall 0 ∧ StorageInvariant 1 2 Vall (CleanHigh [(0, 160)]) (fun _ => 0) ∧ LC
#eval expect ``iv22.S true "not proved invariant"
end

end Certify.Tests.Premises
