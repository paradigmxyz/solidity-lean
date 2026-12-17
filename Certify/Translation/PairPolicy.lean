import Certify.Translation.PairWitness
import Certify.Translation.Paired
import Certify.Translation.SpecVC

/-!
# Policies over relational loop exits

The policy uses the same cut proof as the translation. It requires a
second inductive invariant and checks the user's postcondition for every
exit satisfying it. Header words are quantified, not guessed results.
A short concrete trace is only a witness for non-vacuity.
-/

namespace Certify.Translation.Policy
open SolarTV SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal
open SolidCore.Refinement.Generic SolidCore.Refinement.Generic.Loop SolidCore.Spec
open Verify.LoopSource.Equiv Verify.LoopSource.Multi Verify.LoopSource.Invariant
open Certify.Translation.Paired

def exitTree (s : Subject) (k : Subject.Key) (path : List Nat) (w : WhileData) :
    Option Tree := do
  let c ← (TypeCheck.CheckedInput.contract s.unit s.contract).toOption
  let fn ← c.core.findFunctionBySelector? k.1
  let E := { envOf c.core with facts := [callerFact] }
  let b ← blockAt E w path s.w.fuel fn.body (initFrom fn)
  brTreeR fn E.facts b

/-- The additional words range over all headers; only the prefix of
call words is ever sent to the ABI decoder. -/
def MeetsExit (b : Bundle) (f : FnSpec) (n : Nat) (K : List Inv.F) (T : Tree) : Prop :=
  ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ (extra args : List Nat) (s : Storage)
    (iargs : List Int) (pre : State), args.length = n → (∀ x ∈ args, x < 2 ^ 256) →
    (∀ k, s k < 2 ^ 256) → decodeWords f.params args = some iargs →
    pre.storage = s → pre.time ≤ (ctxAt a 0).timestamp →
    b.satAll f.requires (mkEnv (ctxAt a 0) iargs [] pre pre) →
    b.satAll b.spec.invariants (mkEnv (ctxAt a 0) iargs [] pre pre) →
    All K ⟨args ++ extra, s, solHash, a⟩ →
    Post b f (ctxAt a 0) pre pre.ghost (T.eval ⟨args ++ extra, s, solHash, a⟩).obs iargs

/-- A separate obligation for a user-supplied success condition. When
there is none, a conditional postcondition still needs a live witness. -/
def SucceedsExit (b : Bundle) (f : FnSpec) (n : Nat) (K : List Inv.F) (T : Tree) : Prop :=
  ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ (extra args : List Nat) (s : Storage)
    (iargs : List Int) (pre : State), args.length = n → (∀ x ∈ args, x < 2 ^ 256) →
    (∀ k, s k < 2 ^ 256) → decodeWords f.params args = some iargs →
    pre.storage = s → pre.time ≤ (ctxAt a 0).timestamp →
    b.satAll f.requires (mkEnv (ctxAt a 0) iargs [] pre pre) →
    b.satAll b.spec.invariants (mkEnv (ctxAt a 0) iargs [] pre pre) →
    All K ⟨args ++ extra, s, solHash, a⟩ →
    b.satAll f.succeedsIf (mkEnv (ctxAt a 0) iargs [] pre pre) →
    (T.eval ⟨args ++ extra, s, solHash, a⟩).success = true

theorem meetsOf {b : Bundle} {f : FnSpec} {n : Nat} {K : List Inv.F} {T : Tree}
    (post : MeetsExit b f.noSucc n K T) (live : SucceedsExit b f n K T) :
    MeetsExit b f n K T := by
  intro a ha hn vs xs s args pre len ok clean dec state time req inv holds
  exact ⟨(post a ha hn vs xs s args pre len ok clean dec state time req inv holds).1,
    fun _ => live a ha hn vs xs s args pre len ok clean dec state time req inv holds⟩

def RealizesExit (s : Subject) (k : Subject.Key) (w : WhileData) (T : Tree) : Prop :=
  ∃ E, w.base E = k.2 ∧ ∀ a, a < 2 ^ 160 → k.1 < 2 ^ 32 →
    ∀ (xs : List Nat) (σ : List (Nat × Nat)), xs.length = k.2 → (∀ x ∈ xs, x < 2 ^ 256) →
    ∃ o, rowResult (.mir s.w.path.first) a ⟨Abi.calldata k.1 xs, 0, σ⟩ o ∧
      Same E w T ⟨xs, slotValue σ, solHash, a⟩ o

/-- Reuse the discharged translation sequents, including cases where an
overflow ends the computation before an update. -/
theorem realizesExit (s : Subject) (k : Subject.Key) (C : Cut) (path : List Nat)
    (w : WhileData) (p : Hint) (ss : List Inv.Seq) (T : Tree)
    (ok : s.describePair k C path w p = some ss) (valid : Paired.Valid ss)
    (tree : exitTree s k path w = some T) : RealizesExit s k w T := by
  simp only [Subject.describePair, Option.bind_eq_bind, Option.bind_eq_some_iff, guard,
    Bool.and_eq_true, decide_eq_true_eq, pure, Option.some.injEq] at ok
  obtain ⟨c, hcheck, fn, hf, ws, hw, _, g, _, g', b, hblock, t, hT, ⟨le, li⟩, hc, rfl⟩ := ok
  split at g' <;> try contradiction
  rename_i shape
  let E := { envOf c.core with facts := [callerFact] }
  have hb : w.base E = k.2 := shape.1
  simp only [exitTree, hcheck, Option.bind_eq_bind, Option.bind_some, hf, hblock, hT,
    Option.some.injEq] at tree
  subst t
  refine ⟨E, hb, ?_⟩
  intro a ha short xs σ len wordsOk
  have hcf := (callFactsFrom k.1 short xs wordsOk σ a).at
  rw [len] at hcf
  exact loop_mir_runsR hc (sequent_sound hb valid) hcf len trivial (oracleFrom a) (EnvAsk.off _ _)

def Witness.reaches (w : Witness) (f : FnSpec) (wd : WhileData) (T : Tree) (limit : Nat) : Bool :=
  Paired.succeeds wd f.params.length T limit ⟨w.args, slotValue w.before, solHash, callerAddress⟩

theorem pairedPolicy (s : Subject) (b : Bundle) (f : FnSpec) (w : Witness)
    (wd : WhileData) (T : Tree) (I : List Inv.F) (limit : Nat)
    (key : identifies s f = true) (exampleOk : w.check b f = true)
    (runs : RealizesExit s (f.selector, f.params.length) wd T)
    (inv : Paired.Valid (invariantGoals f.params.length wd I))
    (reached : w.reaches f wd T limit = true) (reject : rejectsValue s f = true)
    (post : MeetsExit b f f.params.length (stopped wd :: I) T)
    (paid : ValueRefuses b f) : Entry s b f := by
  obtain ⟨E, hb, run⟩ := runs
  refine entryBy s b f w key exampleOk ?_ reject ?_ paid
  · intro short arity good
    obtain ⟨o, hit, τ, trace, eq⟩ := run callerAddress (by decide) short w.args w.before arity good
    refine ⟨o, hit, ?_⟩
    rw [← eq]
    exact trace.succeeds (T := T) (k := limit) hb reached
  · intro a ha hn sel xs σ args pre hlen wordsOk hd hs htime hreq hinv
    obtain ⟨o, hit, τ, trace, eq⟩ := run a ha sel xs σ hlen wordsOk
    have facts := trace.invariant hb inv
    obtain ⟨extra, hτ⟩ := trace.prefix (hb.trans hlen.symm)
    subst τ
    refine ⟨o, hit, ?_⟩
    rw [← eq]
    exact post a ha hn extra xs (slotValue σ) args pre hlen wordsOk
      (fun i => SolidCore.Refinement.Evm.Wide.slotValue_lt σ i) hd hs htime hreq hinv facts

/-- info: 'Certify.Translation.Policy.realizesExit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realizesExit
/-- info: 'Certify.Translation.Policy.pairedPolicy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedPolicy

end Certify.Translation.Policy
