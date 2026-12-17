import Verify.Spec.Contract

/-!
# Session-independent state invariants

A formula asserted at the end of one call may be used on entry to a
*different* call only when it is insensitive to sender, arguments, return
data, and other context. Check the addresses as well as the values of
storage reads. Bound variables of quantifiers keep the same meanings.
-/

namespace Certify.Translation.Policy
open SolidCore.Spec

mutual
def stateOnly : Term → Bool
  | .lit _ | .var _ => true
  | .load p off _ _ => statePlace p && stateOnly off
  | .len p => statePlace p
  | .old t | .un _ t | .shl t _ | .shr t _ | .all _ _ t | .ex _ _ t => stateOnly t
  | .bin _ a b => stateOnly a && stateOnly b
  | .ite c a b => stateOnly c && stateOnly a && stateOnly b
  | .arg _ | .ret _ | .env _ | .ghost .. | .call .. => false

def statePlace : Place → Bool
  | .slot _ => true
  | .offset p k | .entry p k | .elem p k _ | .packedElem p k _ =>
    statePlace p && stateOnly k
end

private structure Alike (e d : Env) : Prop where
  vars : e.vars = d.vars
  pre : e.pre.storage = d.pre.storage
  post : e.post.storage = d.post.storage
  old : e.inOld = d.inOld

private theorem Alike.cur {e d : Env} (h : Alike e d) : e.cur.storage = d.cur.storage := by
  simp only [Env.cur, h.old]
  split
  · exact h.pre
  · exact h.post

variable {fns : List SpecFn} {fuel : Nat}

mutual
private theorem sameValue : ∀ (t : Term), stateOnly t = true →
    ∀ e d, Alike e d → eval fns fuel t e = eval fns fuel t d
  | .lit _, _, _, _, _ => by simp only [eval]
  | .var _, _, _, _, h => by simp only [eval, h.vars]
  | .arg _, ok, _, _, _ | .ret _, ok, _, _, _ | .env _, ok, _, _, _
  | .ghost .., ok, _, _, _ | .call .., ok, _, _, _ => by simp [stateOnly] at ok
  | .load p off _ _, ok, e, d, h => by
    simp only [stateOnly, Bool.and_eq_true] at ok
    simp only [eval, h.cur, samePlace p ok.1 e d h, sameValue off ok.2 e d h]
  | .len p, ok, e, d, h => by
    simp only [stateOnly] at ok
    simp only [eval, h.cur, samePlace p ok e d h]
  | .old t, ok, e, d, h => by
    simp only [stateOnly] at ok
    simp only [eval]
    exact sameValue t ok _ _ ⟨h.vars, h.pre, h.post, rfl⟩
  | .un op t, ok, e, d, h => by
    simp only [stateOnly] at ok
    cases op <;> simp only [eval, sameValue t ok e d h]
  | .shl t _, ok, e, d, h | .shr t _, ok, e, d, h => by
    simp only [stateOnly] at ok
    simp only [eval, sameValue t ok e d h]
  | .bin _ a b, ok, e, d, h => by
    simp only [stateOnly, Bool.and_eq_true] at ok
    simp only [eval, sameValue a ok.1 e d h, sameValue b ok.2 e d h]
  | .ite c a b, ok, e, d, h => by
    simp only [stateOnly, Bool.and_eq_true] at ok
    simp only [eval, sameValue c ok.1.1 e d h, sameValue a ok.1.2 e d h, sameValue b ok.2 e d h]
  | .all x _ body, ok, e, d, h | .ex x _ body, ok, e, d, h => by
    simp only [stateOnly] at ok
    have eq : ∀ v, eval fns fuel body (e.bind x v) = eval fns fuel body (d.bind x v) :=
      fun v => sameValue body ok _ _ ⟨by simp [Env.bind, h.vars], h.pre, h.post, h.old⟩
    simp only [eval, eq]

private theorem samePlace : ∀ (p : Place), statePlace p = true →
    ∀ e d, Alike e d → slotOf fns fuel p e = slotOf fns fuel p d
  | .slot _, _, _, _, _ => by simp only [slotOf]
  | .offset p k, ok, e, d, h | .entry p k, ok, e, d, h
  | .elem p k _, ok, e, d, h | .packedElem p k _, ok, e, d, h => by
    simp only [statePlace, Bool.and_eq_true] at ok
    simp only [slotOf, sameValue k ok.2 e d h, samePlace p ok.1 e d h]
end

/-- Invariants hold for the given store, under *any* call context. -/
def HoldsAt (b : Bundle) (σ : Storage) : Prop :=
  ∀ (ctx : Ctx) args rets (st : State), st.storage = σ →
    b.satAll b.spec.invariants (mkEnv ctx args rets st st)

theorem holdsAt {b : Bundle} {ctx : Ctx} {args rets : List Int} {st : State}
    (stable : b.spec.invariants.all stateOnly = true)
    (h : b.satAll b.spec.invariants (mkEnv ctx args rets st st)) :
    HoldsAt b st.storage := by
  intro ctx' args' rets' st' eq t mem
  have same : Alike (mkEnv ctx' args' rets' st' st') (mkEnv ctx args rets st st) :=
    ⟨rfl, eq, eq, rfl⟩
  unfold Bundle.sat
  rw [sameValue t (List.all_eq_true.mp stable t mem) _ _ same]
  exact h t mem

/-- info: 'Certify.Translation.Policy.holdsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms holdsAt

end Certify.Translation.Policy
