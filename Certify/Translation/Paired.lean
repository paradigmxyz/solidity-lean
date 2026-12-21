import Certify.Translation.PairVC
import Certify.Translation.Cycles

/-!
# From paired loop invariants to a selector proof

A cut in the first MIR program fixes the entry and iteration leaves.
The source check fixes the loop, including its lexical context, updates,
arithmetic guards and the code after it. The witness only proposes how
to recover source words and which measure decreases. Neither a source
result nor a bound on the number of iterations is an input.
-/

namespace Certify.Translation.Subject
open SolarTV SolidCore.Solidity SolidCore.Solidity.Source SolidCore.Refinement
open SolidCore.Refinement.Universal SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop Verify.LoopSource.Invariant
open Verify.LoopSource.Equiv Verify.LoopSource.Multi Certify.Translation.Paired

def describePair (s : Subject) (k : Key) (C : Cut) (path : List Nat)
    (w : WhileData) (p : Hint) : Option (List Inv.Seq) := do
  let c ← (TypeCheck.CheckedInput.contract s.unit s.contract).toOption
  let fn ← c.core.findFunctionBySelector? k.1
  let ws ← widthsOfT fn.params fn.paramAbiCleanups
  guard (decide (k.1 < 2 ^ 32) && decide (fn.params.length = k.2) &&
    checkValueFn s.w.blocks c.core s.w.path.first .allSym (keyFn k) &&
    fn.returns.all retBinding && tagsOk fn && ws.all (· == 2 ^ 256 - 1))
  let E := { envOf c.core with facts := [callerFact] }
  guard (decide (w.base E = k.2) && factsBelow (w.base E) E.facts)
  let b ← blockAt E w path s.w.fuel fn.body (initFrom fn)
  let T ← brTreeR fn E.facts b
  let (le, li) ← C.check .off s.w.path.first k.1 k.2
  return sequents w k.2 p T C.cases le li

theorem fullClean {ws args : List Nat} (hw : ws.all (· == 2 ^ 256 - 1) = true)
    (ha : ∀ a ∈ args, a < 2 ^ 256) : argsClean ws args = true := by
  induction ws generalizing args with
  | nil => simp [argsClean]
  | cons w ws ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hw
    cases args with
    | nil => rfl
    | cons a args =>
      have h := ha a List.mem_cons_self
      have le : a ≤ 2 ^ 256 - 1 := by omega
      rw [argsClean, hw.1, argOk, ite_eq_left (by decide), decide_eq_true le,
        ih hw.2 (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
      rfl

theorem pairedEntry (s : Subject) (k : Key) (C : Cut) (path : List Nat)
    (w : WhileData) (p : Hint) (ss : List Inv.Seq)
    (ok : s.describePair k C path w p = some ss) (hv : Paired.Valid ss) : s.Entry k := by
  intro c decl a ha call valid initial hi
  simp only [describePair, decl, Except.toOption, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, guard, Bool.and_eq_true, decide_eq_true_eq, pure, Option.some.injEq] at ok
  obtain ⟨fn, hf, ws, hw, _, g, _, g', b, hblock, T, hT, ⟨le, li⟩, hc, rfl⟩ := ok
  split at g <;> try contradiction
  rename_i pre
  obtain ⟨⟨⟨⟨⟨hs, hn⟩, paid⟩, hret⟩, tags⟩, widths⟩ := pre
  split at g' <;> try contradiction
  rename_i validW
  let E := { envOf c.core with facts := [callerFact] }
  have hb : w.base E = k.2 := validW.1
  have below : factsBelow (w.base E) E.facts = true := validW.2
  refine allValues hf hs hn hw paid a ha initial ?_ call valid hi
  intro σ init args len hargs
  let ρ : Val := ⟨args, slotValue σ, solHash, a⟩
  have hcf := (callFactsFrom k.1 hs args hargs σ a).at
  rw [len] at hcf
  obtain ⟨o, hit, τ, trace, equal⟩ := loop_mir_runsR hc (sequent_sound hb hv) hcf len trivial
    (oracleFrom a) (EnvAsk.off _ _)
  refine ⟨o, ?_, hit⟩
  have hK : E.facts.Hold ρ := (Facts.hold_nil ρ).cons (callerFact_eval ρ ha)
  have hinit : E.facts.Hold (start E w ρ) :=
    (hold_extV ρ (w.base E) w.len _ below).mpr hK
  obtain ⟨eq, hend⟩ := trace.extends below hinit
  change τ = ⟨τ.args, slotValue σ, solHash, a⟩ at eq
  rw [eq] at hend equal
  have hdec := decode_argsT hw args (len.trans hn.symm) hargs
  rw [ite_eq_left (fullClean widths hargs)] at hdec
  rw [← equal]
  unfold dispatch
  simp only [Dirty.bytes_calldata]
  exact (abi_cleanR_exit hs hf hw hret s.w.fuel _ rfl a init.store init.events .caller
    (len.trans hn.symm) hargs hK τ.args hend rfl tags hdec hT (fun rt rel => by
      obtain ⟨r, hr, hl⟩ := blockAt_sound path trace hblock rt rel
      rw [eq] at hl
      exact ⟨r, hr, hl⟩) _ rfl).2

/-- info: 'Certify.Translation.Subject.pairedEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedEntry

end Certify.Translation.Subject
