import Lean.Elab.Tactic
import Certify.SpecConnect.Under

/-!
# A call's footprint premise, one keccak256 evaluation per kernel check

`callFootprintSep_of_check (by decide +kernel)` proves `CallFootprintSep a tbl call` of a concrete
call by one kernel evaluation of the whole check: every image of the footprint, a nested key's
inner image again inside its outer preimage, all in one declaration, whose kernel caches keep every
sponge's intermediate states until it ends. On a mapping of mappings that alone needs more memory
than the imports of the module that states it.

`footprint_sep` proves the same premise in pieces, each a kernel check of its own:

* `keccakMemo tab`: keccak256 with a table `tab` of (preimage, image) pairs, the image the table
  lists for a listed preimage and keccak256's own otherwise; `MemoOk tab` says each listed image is
  keccak256's, so `keccakMemo tab = keccakWord` (`keccakMemo_eq`).
* `callFootprintBy h`: the footprint `callFootprint` with its nested keys computed by `h`, which is
  `callFootprint` at `keccakWord` (`callFootprintBy_keccak`).
* `callFootprintSep_of_memo`: from `MemoOk tab` and the check at `keccakMemo tab` on
  `callFootprintBy (keccakMemo tab)`, the premise at keccak256. The check reads images from the
  table, so its kernel evaluation computes no sponge; `MemoOk tab` is one conjunct per entry, each
  a `decide +kernel` lemma of its own, one sponge each.

The tactic computes the table outside the kernel (the footprint and its images, evaluated by the
compiled definitions); nothing it computes is trusted, since every entry and the check are kernel
checks. The statement, `CallFootprintSep a tbl call`, is the one `callFootprintSep_of_check` proves.
-/

namespace SolidCore.Spec

open SolidCore.Refinement

/-- `callFootprint` with the inner key of a mapping of mappings computed by `h`. -/
def callFootprintBy (h : List Nat → Nat) (a : Nat) (tbl : List FootprintRow) (call : SolarTV.Call) :
    List (List Nat) :=
  match tbl.find? (·.1 == selectorOf call) with
  | some (_, idx, ms, ns) => nestedFootprintBy h (callKeys a idx (callArgs call)) ms ns
  | none => []

/-- At keccak256 it is `callFootprint`. -/
theorem callFootprintBy_keccak (a : Nat) (tbl : List FootprintRow) (call : SolarTV.Call) :
    callFootprintBy keccakWord a tbl call = callFootprint a tbl call := by
  unfold callFootprintBy callFootprint
  split <;> rename_i h <;> simp only [h]

/-- keccak256 with a table of images: the first image `tab` lists for `x`, else keccak256's. -/
def keccakMemo (tab : List (List Nat × Nat)) (x : List Nat) : Nat :=
  match tab.lookup x with
  | some v => v
  | none => keccakWord x

/-- Every image the table lists is keccak256's: one conjunct per entry. -/
def MemoOk : List (List Nat × Nat) → Prop
  | [] => True
  | p :: ps => keccakWord p.1 = p.2 ∧ MemoOk ps

/-- **A correct table is keccak256.** -/
theorem keccakMemo_eq {tab : List (List Nat × Nat)} (h : MemoOk tab) : keccakMemo tab = keccakWord := by
  funext x
  induction tab with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := h
    obtain ⟨y, v⟩ := p
    unfold keccakMemo at ih ⊢
    simp only [List.lookup]
    by_cases e : x = y
    · subst e; simpa using hp.symm
    · have : (x == y) = false := by simpa using e
      simp only [this]
      exact ih hps

/-- **The premise from a table**: each listed image keccak256's, and the check at the table on the
footprint the table computes. -/
theorem callFootprintSep_of_memo {a : Nat} {tbl : List FootprintRow} {call : SolarTV.Call}
    {tab : List (List Nat × Nat)} (ht : MemoOk tab)
    (h : sepCheckBy (keccakMemo tab) (callFootprintBy (keccakMemo tab) a tbl call) = true) :
    CallFootprintSep a tbl call := by
  rw [keccakMemo_eq ht, callFootprintBy_keccak] at h
  exact callFootprintSep_of_check h

#print axioms callFootprintSep_of_memo

/-! ## The tactic -/

open Lean Meta Elab Tactic

/-- The value of a closed `List (List Nat)` term, by the compiled definitions. -/
unsafe def evalPreimagesUnsafe (e : Expr) : MetaM (List (List Nat)) :=
  evalExpr (List (List Nat)) (mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))) e

@[implemented_by evalPreimagesUnsafe]
opaque evalPreimages (e : Expr) : MetaM (List (List Nat))

/-- A proof of the decidable proposition `p` by one kernel evaluation in a lemma of its own, as
`decide +kernel` makes it. -/
def kernelLemma (p : Expr) : MetaM Expr := do
  let pf ← mkDecideProof p
  let n ← withOptions (Elab.async.set · false) <| mkAuxLemma [] p pf
  return mkConst n

/-- The table of a footprint: each distinct preimage with its keccak256 image. -/
def memoTable (L : List (List Nat)) : List (List Nat × Nat) :=
  (L.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []).map fun x => (x, keccakWord x)

/-- `MemoOk tab`, one `decide +kernel` lemma per entry. -/
def memoOkProof : List (List Nat × Nat) → MetaM Expr
  | [] => return mkConst ``True.intro
  | (x, v) :: ps => do
    let eq ← mkEq (mkApp (mkConst ``keccakWord) (toExpr x)) (toExpr v)
    let hx ← kernelLemma eq
    let rest ← memoOkProof ps
    let restTy := mkApp (mkConst ``MemoOk) (toExpr ps)
    return mkApp4 (mkConst ``And.intro) eq restTy hx rest

/-- `footprint_sep` proves `CallFootprintSep a tbl call` of a closed call: the footprint's images
in a table, each image a kernel evaluation of its own, and the check at the table
(`callFootprintSep_of_memo`). -/
elab "footprint_sep" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).consumeMData.headBeta
    let ty ← if ty.isAppOfArity ``CallFootprintSep 3 then pure ty else whnfR ty
    unless ty.isAppOfArity ``CallFootprintSep 3 do
      throwError "footprint_sep: the goal is not CallFootprintSep a tbl call: {ty}"
    if ty.hasFVar || ty.hasMVar then
      throwError "footprint_sep: the call is not closed: {ty}"
    let a := ty.getArg! 0
    let tbl := ty.getArg! 1
    let call := ty.getArg! 2
    -- The footprint's value, by the compiled definitions; a call they cannot evaluate gets the
    -- check in one kernel evaluation instead (`callFootprintSep_of_check`).
    let some L ← try some <$> evalPreimages (mkApp3 (mkConst ``callFootprint) a tbl call) catch _ => pure none
      | let chk ← mkEq (mkApp2 (mkConst ``sepCheckBy) (mkConst ``keccakWord)
            (mkApp3 (mkConst ``callFootprint) a tbl call)) (mkConst ``Bool.true)
        g.assign (mkApp4 (mkConst ``callFootprintSep_of_check) a tbl call (← kernelLemma chk))
        replaceMainGoal []
    let tab := memoTable L
    let tabE := toExpr tab
    let ok ← memoOkProof tab
    let memo := mkApp (mkConst ``keccakMemo) tabE
    let chk ← mkEq (mkApp2 (mkConst ``sepCheckBy) memo (mkApp4 (mkConst ``callFootprintBy) memo a tbl call))
      (mkConst ``Bool.true)
    let hc ← kernelLemma chk
    let pf := mkAppN (mkConst ``callFootprintSep_of_memo) #[a, tbl, call, tabE, ok, hc]
    unless ← isDefEq (← inferType pf) ty do
      throwError "footprint_sep: the proof's type is not the goal {ty}"
    g.assign pf
    replaceMainGoal []

end SolidCore.Spec
