import W1Proofs.Segment

/-!
The EVM optimizer spells a decrement as addition of the all-ones word.
Normalize the two spellings when a segment arrives at another cut. Do
this before unifying the relation's variables: one side can determine a
variable even when the other side uses a different word expression.
-/

namespace Certify.Rules
open SolarTV SolarTV.Machine SolarTV.Milestone.W1

theorem addMax (x : EvmRules.Word) :
    EvmRules.Evm.add x 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff =
    EvmRules.Evm.sub x 1 := by
  exact (BitVec.sub_eq_add_neg x 1).symm

theorem maxAdd (x : EvmRules.Word) :
    EvmRules.Evm.add 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff x =
    EvmRules.Evm.sub x 1 :=
  (word_add_comm _ _).trans (addMax x)

/-- info: 'Certify.Rules.addMax' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms addMax
/-- info: 'Certify.Rules.maxAdd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms maxAdd

/- Like `sym_seg`, with a local word-normalization step at the leaves.
Keep symbolic execution, case splitting and the cut lemmas unchanged.
The normalizer never unfolds an arbitrary word into natural arithmetic. -/
set_option hygiene false in
macro "certify_segment" "[" us:Lean.Parser.Tactic.simpLemma,* "]" "[" ms:ident,* "]" :
    tactic => `(tactic| (
  obtain ⟨cd, hcd⟩ : ∃ cd, cd = calldataWord call := ⟨_, rfl⟩
  seg_norm [$us,*]
  repeat' (split_cond <;> seg_norm [$us,*])
  all_goals try simp only [Certify.Rules.addMax, Certify.Rules.maxAdd] at *
  all_goals first
    | exact True.intro
    | (apply agree_of_eq; seg_eq)
    | seg_cut [$ms,*]
    | (exfalso; bv_omega)
    | (exfalso; sym_omega)
    | (exfalso; sym_comm_contra)
    | fail "sym_seg: the segments end differently on this path, or the procedure cannot tell"))

end Certify.Rules
