import Verify.Spec.HashScopeCheck
import Verify.Spec.TreeSplit
import Verify.Spec.TreeSucceeds

/-!
# A call's hash footprint for mappings of mappings

`NestedSlotsSeparated ms ns` asks keccak256 to be injective on the slots `n[o][k]` of every pair of
addresses, `2 ^ 320` preimages into words below `2 ^ 256`: `not_nestedSlotsSeparated` refutes it
for every `ns` with a mapping slot, so a statement that assumes it is vacuous and no non-vacuity
companion can exist for it. This module states the premise a call needs instead, as
`FootprintSep` (Verify/Spec/TreeFrom.lean) does for single-level mappings: keccak256 separated
(`ScopedSep`: injective, every image at least `2 ^ 128`) on the finite list of preimages the call
hashes and nothing else.

* `nestedFootprintBy h K ms ns`: for the keys `K`, the preimages `k . m` of `m[k]` for
  `m ∈ ms ++ ns`, and the outer preimages `k . h(o . n)` of `n[o][k]` for `o, k ∈ K` and `n ∈ ns`,
  the inner key computed by the hash `h` itself; `nestedFootprint` is its case `keccakWord`.
* `NestedFootprintSep a idx ms ns args`: the premise of one call sent by `a`, its keys the caller
  and the address arguments at the positions `idx` (`callKeys`). It has
  `K.length * (ms.length + ns.length) + K.length ^ 2 * ns.length` entries.
* `nfp_inj`, `nfp_ge`, `nfp_gn`, `nfp_ln`, `nfp_nn`: the slot facts a spec needs, each for keys in
  `K` only. `tree_meets_footprint2` proves `TreeMeetsFixedOn` of the call's premise with them.
* `nestedFootprintSep_witness`: the premise holds of a concrete call at the real keccak256 (one
  kernel evaluation), so it is satisfiable. `not_nestedFootprintSepBy_pair` and
  `not_nestedFootprintSepBy_flat` are its controls: under a hash that makes two key pairs reach one
  nested slot, or a nested slot alias a first-level slot, the premise fails.
-/

namespace SolidCore.Spec

open SolidCore.Refinement SolidCore.Refinement.Generic TrustedBase

/-- The preimages a call hashes for the keys `K`, single-level mappings at `ms` and mappings of
mappings at `ns`, for the hash `h`: `k . m` for `m ∈ ms ++ ns`, and `k . h(o . n)` for `n ∈ ns`. -/
def nestedFootprintBy (h : List Nat → Nat) (K ms ns : List Nat) : List (List Nat) :=
  mapScope K (ms ++ ns) ++
    K.flatMap fun o => K.flatMap fun k => ns.map fun n => mappingPreimage k (h (mappingPreimage o n))

/-- `nestedFootprintBy` at the real keccak256. -/
abbrev nestedFootprint (K ms ns : List Nat) : List (List Nat) := nestedFootprintBy keccakWord K ms ns

/-- **The finite keccak256 premise of one call sent by `a`** over mappings at `ms` and mappings of
mappings at `ns`: keccak256 injective, with images at least `2 ^ 128`, on the call's footprint and
nothing else. -/
def NestedFootprintSep (a : Nat) (idx ms ns args : List Nat) : Prop :=
  ScopedSep (nestedFootprint (callKeys a idx args) ms ns)

/-- A first-level preimage of a key in `K` is in the footprint. -/
theorem mem_nestedFootprint_flat {K ms ns : List Nat} {k m : Nat} (hk : k ∈ K) (hm : m ∈ ms ++ ns) :
    mappingPreimage k m ∈ nestedFootprint K ms ns :=
  List.mem_append_left _ (mem_mapScope hk hm)

/-- The outer preimage of `n[o][k]` for keys in `K` is in the footprint. -/
theorem mem_nestedFootprint_nested {K ms ns : List Nat} {o k n : Nat} (ho : o ∈ K) (hk : k ∈ K)
    (hn : n ∈ ns) : mappingPreimage k (solHash o n) ∈ nestedFootprint K ms ns := by
  rw [solHash_eq]
  exact List.mem_append_right _
    (List.mem_flatMap.2 ⟨o, ho, List.mem_flatMap.2 ⟨k, hk, List.mem_map.2 ⟨n, hn, rfl⟩⟩⟩)

/-- Two first-level slots of keys in `K` are equal only for the same key and mapping slot. -/
theorem nfp_inj {K ms ns : List Nat} (h : ScopedSep (nestedFootprint K ms ns)) (m n : Nat)
    (hm : m ∈ ms ++ ns) (hn : n ∈ ms ++ ns) (hmw : m < 2 ^ 256) (hnw : n < 2 ^ 256) (a b : Nat)
    (ha : a ∈ K) (hb : b ∈ K) :
    a < 2 ^ 256 → b < 2 ^ 256 → solHash a m = solHash b n → a = b ∧ m = n := fun haw hbw he =>
  scoped_inj h haw hbw hmw hnw (mem_nestedFootprint_flat ha hm) (mem_nestedFootprint_flat hb hn) he

/-- A first-level slot of a key in `K` is at least `2 ^ 128`. -/
theorem nfp_ge {K ms ns : List Nat} (h : ScopedSep (nestedFootprint K ms ns)) (m : Nat)
    (hm : m ∈ ms ++ ns) (a : Nat) (ha : a ∈ K) : 2 ^ 128 ≤ solHash a m :=
  scoped_ge h (mem_nestedFootprint_flat ha hm)

/-- A second-level slot of keys in `K` is at least `2 ^ 128`. -/
theorem nfp_gn {K ms ns : List Nat} (h : ScopedSep (nestedFootprint K ms ns)) (n : Nat) (hn : n ∈ ns)
    (a c : Nat) (ha : a ∈ K) (hc : c ∈ K) : 2 ^ 128 ≤ solHash a (solHash c n) :=
  scoped_ge h (mem_nestedFootprint_nested hc ha hn)

/-- A first-level slot of a small mapping slot is no second-level slot, for keys in `K`. -/
theorem nfp_ln {K ms ns : List Nat} (h : ScopedSep (nestedFootprint K ms ns)) (m n : Nat)
    (hm : m ∈ ms ++ ns) (hn : n ∈ ns) (hmw : m < 2 ^ 128) (a b c : Nat) (ha : a ∈ K) (hb : b ∈ K)
    (hc : c ∈ K) : a < 2 ^ 256 → b < 2 ^ 256 → solHash a m = solHash b (solHash c n) → False := by
  intro haw hbw he
  obtain ⟨-, e⟩ := scoped_inj h haw hbw (by omega) (solHash_lt _ _) (mem_nestedFootprint_flat ha hm)
    (mem_nestedFootprint_nested hc hb hn) he
  have := nfp_ge h n (List.mem_append_right ms hn) c hc
  omega

/-- Two second-level slots of keys in `K` are equal only for the same keys and mapping slot. -/
theorem nfp_nn {K ms ns : List Nat} (h : ScopedSep (nestedFootprint K ms ns)) (n n' : Nat)
    (hn : n ∈ ns) (hn' : n' ∈ ns) (hnw : n < 2 ^ 256) (hnw' : n' < 2 ^ 256) (a b c d : Nat)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    a < 2 ^ 256 → b < 2 ^ 256 → c < 2 ^ 256 → d < 2 ^ 256 →
      solHash a (solHash c n) = solHash b (solHash d n') → a = b ∧ c = d ∧ n = n' := by
  intro haw hbw hcw hdw he
  obtain ⟨e1, e2⟩ := scoped_inj h haw hbw (solHash_lt _ _) (solHash_lt _ _)
    (mem_nestedFootprint_nested hc ha hn) (mem_nestedFootprint_nested hd hb hn') he
  obtain ⟨e3, e4⟩ := nfp_inj h n n' (List.mem_append_right ms hn) (List.mem_append_right ms hn')
    hnw hnw' c d hc hd hcw hdw e2
  exact ⟨e1, e3, e4⟩

/-! ## Satisfiable, and not trivial -/

set_option maxRecDepth 100000 in
/-- **The premise holds of a concrete call at the real keccak256**: `approve(1, 5)` from `0x2000`
with the allowance mapping of mappings at slot 0, two keys, so two first-level and four
second-level preimages, by one kernel evaluation of the check. -/
theorem nestedFootprintSep_witness : NestedFootprintSep 0x2000 [0] [] [0] [1, 5] :=
  scopedSep_of_check (by decide +kernel)

/-- A hash that reads only the key word's last byte: it separates no two preimages of one key. -/
def keyByteHash (x : List Nat) : Nat := 2 ^ 128 + x.getD 31 0

/-- **Control: two key pairs that reach one nested slot refute the premise.** Under `keyByteHash`,
`n[1][2]` and `n[2][2]` (inner keys 1 and 2, outer key 2) have one image. -/
theorem not_nestedFootprintSepBy_pair :
    ¬ SeparatedBy keyByteHash (nestedFootprintBy keyByteHash [1, 2] [] [0]) := by
  rw [separatedBy_iff_check]; decide +kernel

/-- **Control: a nested slot that aliases a first-level slot refutes the premise.** Under
`keyByteHash`, `n[1][1]` and `n[1]` have one image. -/
theorem not_nestedFootprintSepBy_flat :
    ¬ SeparatedBy keyByteHash (nestedFootprintBy keyByteHash [1] [] [0]) := by
  rw [separatedBy_iff_check]; decide +kernel

/-- Every footprint has a model: the position hash separates it (`separatedBy_idxOf`), so the premise
asks nothing contradictory of the shape of the list. -/
theorem nestedFootprint_model (K ms ns : List Nat) :
    ∃ h : List Nat → Nat, SeparatedBy h (nestedFootprint K ms ns) :=
  ⟨_, separatedBy_idxOf _⟩

/-! ## The tactic -/

open Lean Meta Elab Tactic in
/-- `hash_eqs_footprint H hinj hge hgn hln hnn`: `hash_eqs` (TreeMapNested.lean) for the footprint
lemmas `nfp_*`, whose keys must be in the call's key list: shown by `simp` (the list is explicit
after the decoding), the mapping slots by `decide` and the word bounds by `omega`. For every
hypothesis equating a slot term with another, the consequence the footprint gives; for every slot
term of such an equation, its lower bound. An instance whose side conditions do not hold is left out. -/
elab "hash_eqs_footprint " H:ident hinj:ident hge:ident hgn:ident hln:ident hnn:ident : tactic => do
  let eqs ← withMainContext do
    let He ← getFVarFromUserName H.getId
    let mut acc := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if let some (_, l, r) := ty.eq? then
        if (isSlotOf He l || isSlotOf He r) && !ty.hasLooseBVars then acc := acc.push (d.fvarId, l, r)
    pure (acc, He)
  let (eqs, He) := eqs
  let isH := isSlotOf He
  let isN (t : Expr) : Bool := isH t && isH t.appArg!
  for (h, l, r) in eqs do
    withMainContext do
      let hs ← Term.exprToSyntax (mkFVar h)
      let k (t : Expr) := Term.exprToSyntax t.appFn!.appArg!
      let m (t : Expr) := Term.exprToSyntax t.appArg!
      let c (t : Expr) := Term.exprToSyntax t.appArg!.appFn!.appArg!
      let n (t : Expr) := Term.exprToSyntax t.appArg!.appArg!
      if isH l && isH r then
        if !isN l && !isN r then
          let (x, y, x2, y2) := (← k l, ← m l, ← k r, ← m r)
          evalTactic (← `(tactic| try (have e := $hinj $y $y2 (by decide) (by decide) (by decide) (by decide) $x $x2 (by simp) (by simp) (by omega) (by omega) $hs; have := e.1; have := e.2; clear e)))
        else if !isN l && isN r then
          let (x, y, x2, c2, n2) := (← k l, ← m l, ← k r, ← c r, ← n r)
          evalTactic (← `(tactic| try have := $hln $y $n2 (by decide) (by decide) (by decide) $x $x2 $c2 (by simp) (by simp) (by simp) (by omega) (by omega) $hs))
        else if isN l && !isN r then
          let (x, c1, n1, x2, y2) := (← k l, ← c l, ← n l, ← k r, ← m r)
          evalTactic (← `(tactic| try have := $hln $y2 $n1 (by decide) (by decide) (by decide) $x2 $x $c1 (by simp) (by simp) (by simp) (by omega) (by omega) ($hs).symm))
        else
          let (x, c1, n1, x2, c2, n2) := (← k l, ← c l, ← n l, ← k r, ← c r, ← n r)
          evalTactic (← `(tactic| try (have e := $hnn $n1 $n2 (by decide) (by decide) (by decide) (by decide) $x $x2 $c1 $c2 (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega) $hs; have := e.1; have := e.2.1; have := e.2.2; clear e)))
      for t in [l, r] do
        if isN t then
          let (x, c1, n1) := (← k t, ← c t, ← n t)
          evalTactic (← `(tactic| try have := $hgn $n1 (by decide) $x $c1 (by simp) (by simp)))
        else if isH t then
          let (x, y) := (← k t, ← m t)
          evalTactic (← `(tactic| try have := $hge $y (by decide) $x (by simp)))

/-- `tree_meets_footprint2 [defs]` proves `TreeMeetsFixedOn (fun ρ => NestedFootprintSep a idx ms ns
ρ.args) b fs ctx n T` for a function of at most eight parameters that reads and writes mappings at
the slots `ms` and mappings of mappings at `ns`, keyed by the caller `a` and the address arguments
at `idx`: `tree_meets_map2` with the call's footprint premise in place of the refuted global one.
It decodes the argument words, reads the call's keys from the premise, takes the footprint lemmas
`nfp_*` and clears the premise, generalizes `solHash` to a variable `H` (no step evaluates
keccak256), and closes each case with `hash_eqs_footprint`'s instances. Nothing after the lemmas
reads the premise, and a case whose keys are literals (`subst_vars` after an equation such as
`to = msg.sender`) would make it a closed proposition, which `contradiction` decides by evaluating
keccak256 in the elaborator, thousands of recursion levels deep. Every step may make no progress (a
spec with no invariants). A case it cannot close stays an error: it never leaves a `sorry`. -/
macro "tree_meets_footprint2" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  seqTactics (#[← `(tactic| intro args s iargs pre hl hargs hs hdec hst ht hreq hinv hP),
    ← `(tactic| simp only [Nat.reducePow] at hs),
    ← chainTactics ((← decodeArgs ds) ++ #[
      ← `(tactic| simp only [NestedFootprintSep, callKeys, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ, Nat.reducePow] at hP),
      ← `(tactic| (try simp (disch := omega) only [Nat.mod_eq_of_lt] at hP)),
      ← `(tactic| have hinj := nfp_inj hP), ← `(tactic| have hge := nfp_ge hP),
      ← `(tactic| have hgn := nfp_gn hP), ← `(tactic| have hln := nfp_ln hP),
      ← `(tactic| have hnn := nfp_nn hP), ← `(tactic| clear hP), ← `(tactic| have hlt := solHash_lt'),
      ← `(tactic| have hkec := keccak_solHash),
      ← `(tactic| generalize solHash = H at hinj hge hgn hln hnn hlt hkec ⊢),
      ← `(tactic| refine ⟨fun hsucc => ?_, fun hne => ?_⟩)])] ++
    (← meetsSteps ds true false (← nestedInv)) ++ #[
    ← splitGoals true,
    ← allGoals true (← `(tactic| (try simp only [toNat_natCast_emod_ofNat] at hinv ⊢))),
    ← allGoals true (← `(tactic| (try simp (disch := first | exact hlt _ _ | exact hs _ | omega) only [Nat.mod_eq_of_lt,
      toNat_natCast_emod_word, toNat_natCast_emod, Int.toNat_natCast, Nat.cast_inj, Nat.cast_le, Nat.cast_lt] at hinv ⊢))),
    ← allGoals true (← `(tactic| inst_foralls)),
    ← allGoals true (← `(tactic| (try simp (disch := omega) only [toNat_natCast_emod_word, Int.toNat_natCast, Nat.cast_inj] at *))),
    ← allGoals true (← `(tactic| hash_bounds H s hlt hs)),
    ← `(tactic| all_goals ((try split_ifs) <;> (try simp only [Nat.cast_inj] at *) <;> (hash_eqs_footprint H hinj hge hgn hln hnn; (try subst_vars); first | contradiction | omega)))])

/-! ## Putting the parts together, and the contract -/

/-- `treeMeetsFixed_of_succeeds` under a premise: the spec without its succeeds-if conditions on the
evaluations meeting `P`, and the conditions apart, give the spec on them. -/
theorem treeMeetsFixedOn_of_succeeds {P : Val → Prop} {b : Bundle} {fs : FnSpec} {ctx : Ctx}
    {n : Nat} {T : Tree} (h : TreeMeetsFixedOn P b fs.noSucc ctx n T) (hs : TreeSucceeds b fs ctx n T) :
    TreeMeetsFixedOn P b fs ctx n T := by
  intro args s iargs pre hl ha hs' hd hst ht hr hi hP
  exact ⟨(h args s iargs pre hl ha hs' hd hst ht hr hi hP).1,
    fun _ hsat => hs args s iargs pre hl ha hs' hd hst ht hr hi hsat⟩

/-- info: 'SolidCore.Spec.nfp_nn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nfp_nn

/-- info: 'SolidCore.Spec.nestedFootprintSep_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nestedFootprintSep_witness

end SolidCore.Spec
