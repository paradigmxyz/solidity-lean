import Certify.Translation.AnyProperty
import Certify.Translation.Conversion
import Certify.Translation.SpecProof
import SolidCore.Refinement.KernelTable

/-!
# End-to-end arbitrary-property certification tests on real Solar-compiled EVM bytecode

We certify the real Solidity contract `Counter` (`Certified/counter/counter.sol`):

```solidity
contract Counter {
    uint256 x;
    function inc(uint256 d) external { x += d; }
    function get() external view returns (uint256) { return x; }
}
```

compiled by Solar (`-Ogas --evm-version osaka`) to its exact 83-byte runtime bytecode.
`counterSubject_check` verifies `counterSubject.check = true` in the Lean kernel (with
the two selector Keccak-256 hashes verified by `decide +kernel`), yielding an unconditional
`Implements` guarantee at uniform gas bound `4641006`.

Using `Certify.Translation.AnyProperty`, we then certify **all three classes of arbitrary
Lean properties** directly against the exact emitted 83-byte EVM bytecode:

1. **Single-call arbitrary property (`CertifiedProperty`):** non-decreasing slot 0,
   strict storage frame on all non-zero slots, and empty logs across every valid call.
2. **Relational / hyperproperties (`CertifiedRelation` & `CertifiedHyperproperty`):**
   - Cross-call monotonicity of `inc(d)` (impossible to state in single-call NatSpec).
   - Caller non-interference: identical calls from distinct senders produce identical observables.
   - Multi-step commutativity of `inc(d₁); inc(d₂)` vs `inc(d₂); inc(d₁)` (4-call hyperproperty).
3. **Multi-call inductive state invariants (`CertifiedTraceInvariant` & `CertifiedTraceRelation`):**
   - Arbitrary floor invariant `M ≤ σ 0` preserved across ANY finite transaction trace
     `List (Nat × Call × Nat)` at ANY gas budgets (even below `4641006`).
   - Storage frame invariant `∀ k, k % 2^256 ≠ 0 → σ k = σ₀ k` across ANY trace at ANY gas.
   - Reflexive-transitive storage monotonicity `σ 0 ≤ σ' 0` across ANY trace at ANY gas.

Every theorem is audited with `#guard_msgs` + `#print axioms` to depend strictly on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Certify.Translation.AnyPropertyTests
open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal
open SolidCore.Refinement.Generic SolarTV

/-! ## Real compiled Solidity contract: `Counter` -/

private def counterDecl : ContractDecl :=
  { kind := ContractKind.contract
    name := "Counter"
    abstract := false
    bases := []
    items :=
      [ ContractItem.stateVar
          { name := "x", ty := Ty.uint 256, visibility := some Visibility.internal_,
            mutability := VarMutability.mutable, override? := none, init := none },
        ContractItem.function
          { kind := FunctionKind.function, name := some "inc",
            visibility := some Visibility.external_, mutability := StateMutability.nonpayable,
            params := [{ name := some "d", ty := Ty.uint 256, location := none }],
            returns := [], virtual := false, override? := none, modifiers := [],
            body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "x") AssignOp.addAssign (Expr.ident "d"))]) },
        ContractItem.function
          { kind := FunctionKind.function, name := some "get",
            visibility := some Visibility.external_, mutability := StateMutability.view,
            params := [], returns := [{ name := none, ty := Ty.uint 256, location := none }],
            virtual := false, override? := none, modifiers := [],
            body := some (Stmt.block [Stmt.returnValues (some (Expr.ident "x"))]) } ] }

def counterUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.28", SourceItem.contract counterDecl] }

/-- Lowered MIR emitted by `solar -Ogas --evm-version osaka` (`Stage0`). -/
private def counterStage0 : MIR.Lowered.Module :=
  { entry := 2,
    functions := [
      { params := [],
        blocks := [
          ⟨[], [.effect (some 13) .calldatasize [], .pure 15 .lt [.value 13, .const 36]],
            .branch (.value 15) 3 4⟩,
          ⟨[], [.effect none .mstore [.const 32, .const 17],
                .effect none .mstore [.const 0, .const 0x4e487b71]],
            .revert (.const 28) (.const 36)⟩,
          ⟨[], [.effect none .sstore [.const 0, .value 4]], .stop⟩,
          ⟨[], [], .revert (.const 0) (.const 0)⟩,
          ⟨[], [.effect (some 17) .calldataload [.const 4],
                .effect (some 2) .sload [.const 0],
                .pure 4 .add [.value 2, .value 17],
                .pure 5 .lt [.value 4, .value 2]],
            .branch (.value 5) 1 2⟩ ] },
      { params := [],
        blocks := [
          ⟨[], [.effect (some 2) .sload [.const 0], .effect none .mstore [.const 0, .value 2]],
            .ret (.const 0) (.const 32)⟩ ] },
      { params := [],
        blocks := [
          ⟨[], [.effect (some 0) .callvalue [], .ne 2 (.value 0) (.const 0)],
            .branch (.value 2) 4 1⟩,
          ⟨[], [.effect (some 4) .calldataload [.const 0], .pure 6 .shr [.const 224, .value 4]],
            .switch (.value 6) 4 [(.const 0x6d4ce63c, 2), (.const 0x812600df, 3)]⟩,
          ⟨[], [], .tailCall 1 []⟩,
          ⟨[], [], .tailCall 0 []⟩,
          ⟨[], [], .revert (.const 0) (.const 0)⟩ ] } ] }

/-- Final scheduled EVM IR emitted by `solar -Ogas --evm-version osaka` (`Evm5`). -/
private def counterEvm5 : EVM.Program.Program :=
  { blocks := [
      [.effect .callvalue 0, .jumpi 1, .op (.stack (.push 0)), .effect .calldataload 1,
       .op (.stack (.push 224)), .op (.stack .shr), .op (.stack (.dup 0)),
       .op (.stack (.push 0x6d4ce63c)), .op (.stack .eq), .jumpi 2, .op (.stack (.dup 0)),
       .op (.stack (.push 0x812600df)), .op (.stack .sub), .jumpi 1, .op (.stack (.push 36)),
       .op (.stack .calldatasize), .op (.stack .lt), .jumpi 1, .op (.stack (.push 0)),
       .effect .sload 1, .op (.stack (.push 4)), .effect .calldataload 1, .op (.stack (.dup 1)),
       .op (.stack .add), .op (.stack (.swap 0)), .op (.stack (.dup 1)), .op (.stack .lt),
       .jumpi 3, .op (.stack (.push 0)), .effect .sstore 2, .stop],
      [.op (.stack (.push 0)), .op (.stack (.push 0)), .revert],
      [.op (.stack (.push 0)), .effect .sload 1, .op (.stack (.push 0)), .op .store,
       .op (.stack (.push 32)), .op (.stack (.push 0)), .ret],
      [.op (.stack (.push 17)), .op (.stack (.push 32)), .op .store,
       .op (.stack (.push 0x4e487b71)), .op (.stack (.push 0)), .op .store,
       .op (.stack (.push 36)), .op (.stack (.push 28)), .revert] ] }

/-- Exact 83-byte runtime bytecode emitted by `solar -Ogas --evm-version osaka`. -/
def counterBytes : ByteArray :=
  ⟨([0x34, 0x60, 0x34, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x6d, 0x4c, 0xe6, 0x3c, 0x14,
     0x60, 0x38, 0x57, 0x80, 0x63, 0x81, 0x26, 0x00, 0xdf, 0x03, 0x60, 0x34, 0x57, 0x60, 0x24, 0x36,
     0x10, 0x60, 0x34, 0x57, 0x5f, 0x54, 0x60, 0x04, 0x35, 0x81, 0x01, 0x90, 0x81, 0x10, 0x60, 0x41,
     0x57, 0x5f, 0x55, 0x00, 0x5b, 0x5f, 0x5f, 0xfd, 0x5b, 0x5f, 0x54, 0x5f, 0x52, 0x60, 0x20, 0x5f,
     0xf3, 0x5b, 0x60, 0x11, 0x60, 0x20, 0x52, 0x63, 0x4e, 0x48, 0x7b, 0x71, 0x5f, 0x52, 0x60, 0x24,
     0x60, 0x1c, 0xfd].map UInt8.ofNat).toArray⟩

private def counterAsm : Assembly :=
  { cert :=
      { offsets := [0, 52, 56, 65]
        needs := [0, 0, 1, 2]
        top := 64
        costs := [35, 3, 7, 9]
        types := [[], [], [some false], [some false, some false]] }
    maxs := [0, 1, 1, 2]
    known := none }

private def counterCert : Certificate :=
  { fuel := 64
    blocks := 6
    activation := none
    path := { first := counterStage0, middle := [], last := counterEvm5 }
    assembly := counterAsm }

def counterBound : Nat := 4641006

def counterSubject : Subject :=
  { unit := counterUnit
    contract := "Counter"
    abi := [(0x812600df, 1), (0x6d4ce63c, 0)]
    w := counterCert
    bytes := counterBytes
    bound := some counterBound }

/-! ## Kernel-checked translation certificate for `Counter` -/

private theorem sel_inc :
    SolidCore.Solidity.Source.ABI.selectorFromSignature "inc(uint256)" = 0x812600df := by
  decide +kernel

private theorem sel_get :
    SolidCore.Solidity.Source.ABI.selectorFromSignature "get()" = 0x6d4ce63c := by
  decide +kernel

private def counterHashes : Conversion.Hashes :=
  { selector := SolidCore.Refinement.KernelTable.tableOr
      SolidCore.Solidity.Source.ABI.selectorFromSignature
      [("inc(uint256)", 0x812600df), ("get()", 0x6d4ce63c)]
    topic := SolidCore.Solidity.Source.Keccak.digestWord
    selectorEq := SolidCore.Refinement.KernelTable.eq_tableOr
      ⟨sel_inc, sel_get, trivial⟩
    topicEq := rfl }

set_option maxRecDepth 100000 in
theorem counterSubject_check : counterSubject.check = true :=
  (congrFun (Conversion.Shared.Certify.Translation.Subject.check.kclone.eq counterHashes)
    counterSubject).trans (by decide +kernel)

theorem counterSubject_bound : counterSubject.bound = some counterBound := rfl

/-! ## Source characterization on `Counter` via checked stage-0 symbolic trees -/

private def incSel : Nat := 0x812600df
private def getSel : Nat := 0x6d4ce63c

private def qInc0 : Query := ⟨incSel, 1, false, .allSym, 6⟩
private def qIncP : Query := ⟨incSel, 1, true, .allSym, 6⟩
private def qGet0 : Query := ⟨getSel, 0, false, .allSym, 6⟩
private def qGetP : Query := ⟨getSel, 0, true, .allSym, 6⟩

private def panic11Bytes : List OByte :=
  (List.range 4).map (fun i => .byteOf (.lit 0x4e487b71) (28 + i)) ++
  (List.range 32).map (fun i => .byteOf (.lit 17) i)

private def tInc0 : Tree :=
  .ite (.bin .lt (.bin .add (.init 0) (.arg 0)) (.init 0))
    (.halt false panic11Bytes [] [])
    (.halt true [] [(.lit 0, .bin .add (.init 0) (.arg 0))] [])

private def tIncP : Tree := .halt false [] [] []

private def tGet0 : Tree :=
  .halt true ((List.range 32).map (fun i => .byteOf (.init 0) i)) [] []

private def tGetP : Tree := .halt false [] [] []

private theorem hTreeInc0 : Row.tree qInc0 (.mir counterStage0) = some tInc0 := by rfl
private theorem hTreeIncP : Row.tree qIncP (.mir counterStage0) = some tIncP := by rfl
private theorem hTreeGet0 : Row.tree qGet0 (.mir counterStage0) = some tGet0 := by rfl
private theorem hTreeGetP : Row.tree qGetP (.mir counterStage0) = some tGetP := by rfl

/-- Extract `Counter`'s checked contract and selectors from `counterSubject_check`. -/
private theorem counter_expected : counterSubject.Expected :=
  Subject.of_check counterSubject counterSubject_check

/-- Exact characterization of `Counter`'s source observable for every valid call:
either a zero-value `inc(d)`, a zero-value `get()`, or a paid reverting call. -/
private theorem counter_source_cases {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract counterUnit "Counter" = .ok c)
    {a : Nat} (ha : a < 2 ^ 160) (hne : a ≠ selfAddress)
    {call : Call} (hv : Certificate.valid c call)
    {out : Observable} (hsrc : SourceResult c a call out) :
    (∃ σ d, d < 2 ^ 256 ∧ call = ⟨Abi.calldata incSel [d], 0, σ⟩ ∧
      out = (tInc0.eval ⟨[d], slotValue σ, solHash, a⟩).obs) ∨
    (∃ σ, call = ⟨Abi.calldata getSel [], 0, σ⟩ ∧
      out = (tGet0.eval ⟨[], slotValue σ, solHash, a⟩).obs) ∨
    (∃ σ v, v ≠ 0 ∧ v < 2 ^ 256 ∧
      ((∃ d, d < 2 ^ 256 ∧ call = ⟨Abi.calldata incSel [d], v, σ⟩ ∧
        out = (tIncP.eval ⟨[d], slotValue σ, solHash, a⟩).obs) ∨
       (call = ⟨Abi.calldata getSel [], v, σ⟩ ∧
        out = (tGetP.eval ⟨[], slotValue σ, solHash, a⟩).obs))) := by
  obtain ⟨c', hc', hiface, _, hpres, _⟩ := counter_expected
  cases hc'.symm.trans decl
  obtain ⟨obs, hsrc', _, hrows, _⟩ := hpres a ha hne call hv
  have hout : out = obs := hsrc.unique ⟨counterCert.fuel, hsrc'⟩
  subst hout
  have hrow0 : Row.run (oracleFrom a) call (.mir counterStage0) = some out :=
    hrows (.mir counterStage0) List.mem_cons_self
  obtain ⟨σ, v, _, hvlt, fn, hfn, xs, hlen, hxs, rfl⟩ := hv
  have hmem : (fn.sel, fn.params.length) ∈ counterSubject.abi := by
    unfold matchesInterface at hiface
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hiface
    exact hiface.2 _ (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  simp only [counterSubject, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨hsel, harity⟩ | ⟨hsel, harity⟩
  · -- inc(d)
    rw [hsel] at hrow0 ⊢
    rw [harity] at hlen
    rcases xs with _ | ⟨d, _ | _⟩ <;> simp at hlen
    have hd : d < 2 ^ 256 := hxs d List.mem_cons_self
    have he := (fromOk ha).envAsk ha [d] (slotValue σ)
    by_cases hv0 : v = 0
    · subst hv0
      have hrun := Row.sound (q := qInc0)
        (callFactsFrom incSel (by decide) [d] hxs σ a) he hTreeInc0
      exact Or.inl ⟨σ, d, hd, rfl, Option.some.inj (hrow0.symm.trans hrun)⟩
    · have hrun := Row.sound (q := qIncP)
        (callFactsFromValue incSel (by decide) [d] hxs σ a hv0 hvlt) he hTreeIncP
      exact Or.inr (Or.inr ⟨σ, v, hv0, hvlt, Or.inl ⟨d, hd, rfl, Option.some.inj (hrow0.symm.trans hrun)⟩⟩)
  · -- get()
    rw [hsel] at hrow0 ⊢
    rw [harity] at hlen
    rcases xs with _ | ⟨_, _⟩ <;> simp at hlen
    have he := (fromOk ha).envAsk ha [] (slotValue σ)
    by_cases hv0 : v = 0
    · subst hv0
      have hrun := Row.sound (q := qGet0)
        (callFactsFrom getSel (by decide) [] hxs σ a) he hTreeGet0
      exact Or.inr (Or.inl ⟨σ, rfl, Option.some.inj (hrow0.symm.trans hrun)⟩)
    · have hrun := Row.sound (q := qGetP)
        (callFactsFromValue getSel (by decide) [] hxs σ a hv0 hvlt) he hTreeGetP
      exact Or.inr (Or.inr ⟨σ, v, hv0, hvlt, Or.inr ⟨rfl, Option.some.inj (hrow0.symm.trans hrun)⟩⟩)

/-- Direct evaluation facts for `Counter`'s four symbolic trees. -/
private theorem eval_tInc0 (d : Nat) (hd : d < 2 ^ 256) (σ : List (Nat × Nat)) (a : Nat) :
    let obs := (tInc0.eval ⟨[d], slotValue σ, solHash, a⟩).obs
    (slotValue σ 0 + d < 2 ^ 256 →
      obs.success = true ∧ obs.logs = [] ∧ obs.output = [] ∧
      (∀ k, k % 2 ^ 256 = 0 → obs.storage k = slotValue σ 0 + d) ∧
      ∀ k, k % 2 ^ 256 ≠ 0 → obs.storage k = slotValue σ k) ∧
    (¬ slotValue σ 0 + d < 2 ^ 256 →
      obs.success = false ∧ obs.logs = [] ∧ obs.storage = slotValue σ) := by
  have hx : slotValue σ 0 < 2 ^ 256 := SolidCore.Refinement.Evm.Wide.slotValue_lt σ 0
  have hdm : d % 2 ^ 256 = d := Nat.mod_eq_of_lt hd
  have hxm : slotValue σ 0 % 2 ^ 256 = slotValue σ 0 := Nat.mod_eq_of_lt hx
  have h0m : (0 : Nat) % 2 ^ 256 = 0 := by decide
  dsimp only
  simp only [tInc0, Tree.eval, WExpr.eval, BinOp.eval, Generic.wordSize, Res.obs,
    Writes.store, List.getD_cons_zero, hdm, hxm, h0m, Nat.mod_mod]
  constructor
  · intro hlt
    have hsum : (slotValue σ 0 + d) % 2 ^ 256 = slotValue σ 0 + d := Nat.mod_eq_of_lt hlt
    have hnot : ¬ slotValue σ 0 + d < slotValue σ 0 := by omega
    simp only [hsum, hnot, ↓reduceIte, h0m]
    refine ⟨trivial, rfl, rfl, fun k hk => ?_, fun k hk => ?_⟩
    · simp only [hk, ↓reduceIte]
    · have hne : ¬ (0 = k % 2 ^ 256) := fun h => hk h.symm
      simp only [hne, ↓reduceIte]
  · intro hge
    have hwrap : (slotValue σ 0 + d) % 2 ^ 256 = slotValue σ 0 + d - 2 ^ 256 := by omega
    have hlt' : (slotValue σ 0 + d) % 2 ^ 256 < slotValue σ 0 := by omega
    have h1m : (1 : Nat) % 2 ^ 256 = 1 := by decide
    simp only [hlt', ↓reduceIte, h1m, Nat.one_ne_zero]
    exact ⟨trivial, rfl, rfl⟩

private theorem eval_tGet0 (σ : List (Nat × Nat)) (a : Nat) :
    let obs := (tGet0.eval ⟨[], slotValue σ, solHash, a⟩).obs
    obs.success = true ∧ obs.logs = [] ∧ obs.storage = slotValue σ := by
  simp [tGet0, Tree.eval, Res.obs, Writes.store]

private theorem eval_tIncP (d : Nat) (σ : List (Nat × Nat)) (a : Nat) :
    let obs := (tIncP.eval ⟨[d], slotValue σ, solHash, a⟩).obs
    obs.success = false ∧ obs.logs = [] ∧ obs.storage = slotValue σ ∧ obs.output = [] := by
  simp [tIncP, Tree.eval, Res.obs]

private theorem eval_tGetP (σ : List (Nat × Nat)) (a : Nat) :
    let obs := (tGetP.eval ⟨[], slotValue σ, solHash, a⟩).obs
    obs.success = false ∧ obs.logs = [] ∧ obs.storage = slotValue σ ∧ obs.output = [] := by
  simp [tGetP, Tree.eval, Res.obs]

private theorem inc_calldata_inj {d₁ d₂ : Nat} (hd₁ : d₁ < 2 ^ 256) (hd₂ : d₂ < 2 ^ 256)
    (h : Abi.calldata incSel [d₁] = Abi.calldata incSel [d₂]) : d₁ = d₂ := by
  have f₁ := (callFactsFrom incSel (by decide) [d₁] (by simpa [Generic.wordSize] using hd₁) [] 0).args
    0 (by simp) (by decide)
  have f₂ := (callFactsFrom incSel (by decide) [d₂] (by simpa [Generic.wordSize] using hd₂) [] 0).args
    0 (by simp) (by decide)
  simp only [WExpr.eval, List.getD_cons_zero, Generic.wordSize,
    Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂] at f₁ f₂
  rw [← f₁, ← f₂, h]

private theorem inc_ne_get_calldata {d : Nat} (hd : d < 2 ^ 256) :
    Abi.calldata incSel [d] ≠ Abi.calldata getSel [] := by
  intro h
  have s₁ := (callFactsFrom incSel (by decide) [d] (by simpa [Generic.wordSize] using hd) [] 0).size
  have s₂ := (callFactsFrom getSel (by decide) [] (by simp) [] 0).size
  simp only [List.length_cons, List.length_nil] at s₁ s₂
  rw [h] at s₁
  omega

/-! ## Test 1: Single-call arbitrary property (`CertifiedProperty`) -/

/-- Arbitrary single-call property: slot 0 never decreases, no other slot is ever modified,
and no logs are ever emitted. -/
def CounterStepProp (_a : Nat) (call : Call) (out : Observable) : Prop :=
  slotValue call.storage 0 ≤ out.storage 0 ∧
  (∀ k, k % 2 ^ 256 ≠ 0 → out.storage k = slotValue call.storage k) ∧
  out.logs = []

theorem counter_certified_property {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract counterUnit "Counter" = .ok c) :
    CertifiedProperty c counterBytes counterBound CounterStepProp := by
  refine counterSubject.certifyProperty counterSubject_check counterSubject_bound decl CounterStepProp ?_
  intro a ha hne call hv out hsrc
  rcases counter_source_cases decl ha hne hv hsrc with
    ⟨σ, d, hd, rfl, rfl⟩ | ⟨σ, rfl, rfl⟩ | ⟨σ, v, _, _, ⟨d, _, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have ⟨hgood, hbad⟩ := eval_tInc0 d hd σ a
    by_cases hlt : slotValue σ 0 + d < 2 ^ 256
    · obtain ⟨_, hlogs, _, hs0, hframe⟩ := hgood hlt
      have hs0' := hs0 0 (by decide)
      exact ⟨by dsimp only; omega, hframe, hlogs⟩
    · obtain ⟨_, hlogs, hst⟩ := hbad hlt
      exact ⟨by simp [hst], fun k _ => by simp [hst], hlogs⟩
  · obtain ⟨_, hlogs, hst⟩ := eval_tGet0 σ a
    exact ⟨by simp [hst], fun k _ => by simp [hst], hlogs⟩
  · obtain ⟨_, hlogs, hst, _⟩ := eval_tIncP d σ a
    exact ⟨by simp [hst], fun k _ => by simp [hst], hlogs⟩
  · obtain ⟨_, hlogs, hst, _⟩ := eval_tGetP σ a
    exact ⟨by simp [hst], fun k _ => by simp [hst], hlogs⟩

/-! ## Test 2: Relational & hyperproperties (`CertifiedRelation` & `CertifiedHyperproperty`) -/

/-- Predicate identifying a zero-value `inc(d)` call. -/
def isIncZeroCall (call : Call) (d : Nat) : Prop :=
  d < 2 ^ 256 ∧ call.callvalue = 0 ∧ call.calldata = Abi.calldata incSel [d]

/-- Cross-call monotonicity (unexpressible in single-call NatSpec): for ANY two succeeding
`inc` calls with `σ₁ 0 ≤ σ₂ 0` and `d₁ ≤ d₂`, the resulting counter value satisfies
`out₁.storage 0 ≤ out₂.storage 0`. -/
def CounterMonotonic (_a₁ : Nat) (call₁ : Call) (out₁ : Observable)
    (_a₂ : Nat) (call₂ : Call) (out₂ : Observable) : Prop :=
  ∀ d₁ d₂, isIncZeroCall call₁ d₁ → isIncZeroCall call₂ d₂ →
    out₁.success = true → out₂.success = true →
    slotValue call₁.storage 0 ≤ slotValue call₂.storage 0 →
    d₁ ≤ d₂ →
    out₁.storage 0 ≤ out₂.storage 0

private theorem inc_zero_slot0 {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract counterUnit "Counter" = .ok c)
    {a : Nat} (ha : a < 2 ^ 160) (hne : a ≠ selfAddress)
    {call : Call} (hv : Certificate.valid c call)
    {out : Observable} (hsrc : SourceResult c a call out)
    {d : Nat} (hinc : isIncZeroCall call d) (hok : out.success = true) :
    (∀ k, k % 2 ^ 256 = 0 → out.storage k = slotValue call.storage 0 + d) ∧
    (∀ k, k % 2 ^ 256 ≠ 0 → out.storage k = slotValue call.storage k) := by
  obtain ⟨hd, hv0, hcd⟩ := hinc
  rcases counter_source_cases decl ha hne hv hsrc with
    ⟨σ, d', hd', hEq, rfl⟩ | ⟨σ, hEq, _⟩ | ⟨σ, v, hvne, _, ⟨_, _, hEq, _⟩ | ⟨hEq, _⟩⟩
  · have hdd : d' = d := inc_calldata_inj hd' hd (by rw [← hcd, hEq])
    subst hdd
    have ⟨hgood, hbad⟩ := eval_tInc0 d' hd' σ a
    by_cases hlt : slotValue σ 0 + d' < 2 ^ 256
    · obtain ⟨_, _, _, hs0, hframe⟩ := hgood hlt
      simpa [hEq] using And.intro hs0 hframe
    · obtain ⟨hfalse, _, _⟩ := hbad hlt
      exact absurd (hfalse.symm.trans hok) Bool.false_ne_true
  · exact absurd (by rw [← hcd, hEq]) (inc_ne_get_calldata hd)
  · exact absurd (by simpa [hEq] using hv0) hvne
  · exact absurd (by simpa [hEq] using hv0) hvne

theorem counter_certified_monotonicity {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract counterUnit "Counter" = .ok c) :
    CertifiedRelation c counterBytes counterBound CounterMonotonic := by
  refine counterSubject.certifyRelation counterSubject_check counterSubject_bound decl
    CounterMonotonic ?_
  intro a₁ ha₁ hne₁ a₂ ha₂ hne₂ call₁ hc₁ call₂ hc₂ out₁ out₂ hs₁ hs₂ d₁ d₂ hinc₁ hinc₂ hok₁ hok₂ hle_s hle_d
  have h1 := (inc_zero_slot0 decl ha₁ hne₁ hc₁ hs₁ hinc₁ hok₁).1 0 (by decide)
  have h2 := (inc_zero_slot0 decl ha₂ hne₂ hc₂ hs₂ hinc₂ hok₂).1 0 (by decide)
  omega

/-- Caller non-interference (2-run hyperproperty): `Counter` never depends on `msg.sender`;
identical valid calls from ANY two callers `a₁, a₂` yield identical observables `out₁ = out₂`. -/
def CallerNonInterference (_a₁ : Nat) (call₁ : Call) (out₁ : Observable)
    (_a₂ : Nat) (call₂ : Call) (out₂ : Observable) : Prop :=
  call₁ = call₂ → out₁ = out₂

theorem counter_certified_caller_noninterference {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract counterUnit "Counter" = .ok c) :
    CertifiedRelation c counterBytes counterBound CallerNonInterference := by
  refine counterSubject.certifyRelation counterSubject_check counterSubject_bound decl
    CallerNonInterference ?_
  intro a₁ ha₁ hne₁ a₂ ha₂ hne₂ call₁ hc₁ call₂ hc₂ out₁ out₂ hs₁ hs₂ hcall
  subst hcall
  rcases counter_source_cases decl ha₁ hne₁ hc₁ hs₁ with
    ⟨σ₁, d₁, hd₁, hEq₁, rfl⟩ | ⟨σ₁, hEq₁, rfl⟩ | ⟨σ₁, v₁, hv₁, _, ⟨d₁, hd₁, hEq₁, rfl⟩ | ⟨hEq₁, rfl⟩⟩
  · rcases counter_source_cases decl ha₂ hne₂ hc₁ hs₂ with
      ⟨σ₂, d₂, hd₂, hEq₂, rfl⟩ | ⟨σ₂, hEq₂, _⟩ | ⟨_, v₂, hv₂, _, ⟨_, _, hEq₂, _⟩ | ⟨hEq₂, _⟩⟩
    · have hpair := hEq₁.symm.trans hEq₂
      have hσ : σ₁ = σ₂ := congrArg Call.storage hpair
      have hd : d₁ = d₂ := inc_calldata_inj hd₁ hd₂ (congrArg Call.calldata hpair)
      subst hσ; subst hd
      rfl
    · exact absurd (congrArg Call.calldata (hEq₁.symm.trans hEq₂)) (inc_ne_get_calldata hd₁)
    · exact absurd (congrArg Call.callvalue (hEq₁.symm.trans hEq₂)).symm hv₂
    · exact absurd (congrArg Call.callvalue (hEq₁.symm.trans hEq₂)).symm hv₂
  · rcases counter_source_cases decl ha₂ hne₂ hc₁ hs₂ with
      ⟨_, d₂, hd₂, hEq₂, _⟩ | ⟨σ₂, hEq₂, rfl⟩ | ⟨_, v₂, hv₂, _, ⟨_, _, hEq₂, _⟩ | ⟨hEq₂, _⟩⟩
    · exact absurd (congrArg Call.calldata (hEq₂.symm.trans hEq₁)) (inc_ne_get_calldata hd₂)
    · have hσ : σ₁ = σ₂ := congrArg Call.storage (hEq₁.symm.trans hEq₂)
      subst hσ
      rfl
    · exact absurd (congrArg Call.callvalue (hEq₁.symm.trans hEq₂)).symm hv₂
    · exact absurd (congrArg Call.callvalue (hEq₁.symm.trans hEq₂)).symm hv₂
  · rcases counter_source_cases decl ha₂ hne₂ hc₁ hs₂ with
      ⟨_, _, _, hEq₂, _⟩ | ⟨_, hEq₂, _⟩ | ⟨σ₂, _, _, _, ⟨_, _, hEq₂, rfl⟩ | ⟨hEq₂, rfl⟩⟩
    · exact absurd (congrArg Call.callvalue (hEq₁.symm.trans hEq₂)) hv₁
    · exact absurd (congrArg Call.callvalue (hEq₁.symm.trans hEq₂)) hv₁
    · have hσ : σ₁ = σ₂ := congrArg Call.storage (hEq₁.symm.trans hEq₂)
      subst hσ
      rfl
    · have hσ : σ₁ = σ₂ := congrArg Call.storage (hEq₁.symm.trans hEq₂)
      subst hσ
      rfl
  · rcases counter_source_cases decl ha₂ hne₂ hc₁ hs₂ with
      ⟨_, _, _, hEq₂, _⟩ | ⟨_, hEq₂, _⟩ | ⟨σ₂, _, _, _, ⟨_, _, hEq₂, rfl⟩ | ⟨hEq₂, rfl⟩⟩
    · exact absurd (congrArg Call.callvalue (hEq₁.symm.trans hEq₂)) hv₁
    · exact absurd (congrArg Call.callvalue (hEq₁.symm.trans hEq₂)) hv₁
    · have hσ : σ₁ = σ₂ := congrArg Call.storage (hEq₁.symm.trans hEq₂)
      subst hσ
      rfl
    · have hσ : σ₁ = σ₂ := congrArg Call.storage (hEq₁.symm.trans hEq₂)
      subst hσ
      rfl

/-- 4-call commutativity hyperproperty: from any common pre-storage, running `inc(d₁)` then
`inc(d₂)` (calls 0 and 1) leaves the exact same storage at every slot as running `inc(d₂)`
then `inc(d₁)` (calls 2 and 3). -/
def CounterCommutative (_a : Fin 4 → Nat) (call : Fin 4 → Call) (out : Fin 4 → Observable) : Prop :=
  ∀ d₁ d₂,
    isIncZeroCall (call 0) d₁ → isIncZeroCall (call 1) d₂ →
    isIncZeroCall (call 2) d₂ → isIncZeroCall (call 3) d₁ →
    slotValue (call 0).storage = slotValue (call 2).storage →
    slotValue (call 1).storage = (out 0).storage →
    slotValue (call 3).storage = (out 2).storage →
    (out 0).success = true → (out 1).success = true →
    (out 2).success = true → (out 3).success = true →
    (out 1).storage = (out 3).storage

theorem counter_certified_commutativity {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract counterUnit "Counter" = .ok c) :
    CertifiedHyperproperty c counterBytes counterBound CounterCommutative := by
  refine counterSubject.certifyHyperproperty counterSubject_check counterSubject_bound decl
    CounterCommutative ?_
  intro a call out hvalid hsrc d₁ d₂ hi0 hi1 hi2 hi3 hstart hlink01 hlink23 ho0 ho1 ho2 ho3
  have ⟨s0, f0⟩ := inc_zero_slot0 decl (hvalid 0).1 (hvalid 0).2.1 (hvalid 0).2.2 (hsrc 0) hi0 ho0
  have ⟨s1, f1⟩ := inc_zero_slot0 decl (hvalid 1).1 (hvalid 1).2.1 (hvalid 1).2.2 (hsrc 1) hi1 ho1
  have ⟨s2, f2⟩ := inc_zero_slot0 decl (hvalid 2).1 (hvalid 2).2.1 (hvalid 2).2.2 (hsrc 2) hi2 ho2
  have ⟨s3, f3⟩ := inc_zero_slot0 decl (hvalid 3).1 (hvalid 3).2.1 (hvalid 3).2.2 (hsrc 3) hi3 ho3
  funext k
  by_cases hk : k % 2 ^ 256 = 0
  · have hslot_eq : slotValue (call 0).storage 0 = slotValue (call 2).storage 0 := by rw [hstart]
    rw [s1 k hk, s3 k hk, hlink01, hlink23, s0 0 (by decide), s2 0 (by decide), hslot_eq]
    omega
  · rw [f1 k hk, hlink01, f0 k hk, f3 k hk, hlink23, f2 k hk, hstart]

/-! ## Test 3: Multi-call inductive state invariants (`CertifiedTraceInvariant` & `CertifiedTraceRelation`) -/

/-- Any lower bound `M ≤ σ 0` is preserved inductively across ANY finite sequence of calls
`List (Nat × Call × Nat)` at ANY gas budgets (even below `4641006`) against the exact 83-byte
EVM bytecode. -/
theorem counter_certified_trace_floor {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract counterUnit "Counter" = .ok c) (M : Nat) :
    CertifiedTraceInvariant c counterBytes counterBound (fun σ => M ≤ σ 0) := by
  refine counterSubject.certifyTraceInvariant counterSubject_check counterSubject_bound decl
    (fun σ => M ≤ σ 0) ?_
  intro a ha hne call hv hinv out hsrc
  obtain ⟨obs, hsrc', hprop, _⟩ := (counter_certified_property decl).terminates a ha hne call hv
  rw [hsrc.unique hsrc']
  exact Nat.le_trans hinv hprop.1

/-- Every non-zero storage slot remains permanently equal to its initial value `σ₀ k` across
ANY finite sequence of calls at ANY gas budgets. -/
theorem counter_certified_trace_frame {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract counterUnit "Counter" = .ok c) (σ₀ : Nat → Nat) :
    CertifiedTraceInvariant c counterBytes counterBound
      (fun σ => ∀ k, k % 2 ^ 256 ≠ 0 → σ k = σ₀ k) := by
  refine counterSubject.certifyTraceInvariant_of_success counterSubject_check counterSubject_bound decl
    (fun σ => ∀ k, k % 2 ^ 256 ≠ 0 → σ k = σ₀ k) ?_
  intro a ha hne call hv hinv out hsrc _
  obtain ⟨obs, hsrc', hprop, _⟩ := (counter_certified_property decl).terminates a ha hne call hv
  rw [hsrc.unique hsrc']
  intro k hk
  exact (hprop.2.1 k hk).trans (hinv k hk)

/-- Across ANY finite sequence of calls at ANY gas budgets, slot 0 is monotonically non-decreasing. -/
theorem counter_certified_trace_monotonic {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract counterUnit "Counter" = .ok c) :
    CertifiedTraceRelation c counterBytes counterBound (fun σ σ' => σ 0 ≤ σ' 0) := by
  refine counterSubject.certifyTraceRelation counterSubject_check counterSubject_bound decl
    (fun σ σ' => σ 0 ≤ σ' 0) (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_trans) ?_
  intro a ha hne call hv out hsrc
  obtain ⟨obs, hsrc', hprop, _⟩ := (counter_certified_property decl).terminates a ha hne call hv
  rw [hsrc.unique hsrc']
  exact hprop.1

/-! ## Strict axiom audit on all end-to-end bytecode certificates -/

/-- info: 'Certify.Translation.AnyPropertyTests.counterSubject_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counterSubject_check

/-- info: 'Certify.Translation.AnyPropertyTests.counter_certified_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counter_certified_property

/-- info: 'Certify.Translation.AnyPropertyTests.counter_certified_monotonicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counter_certified_monotonicity

/-- info: 'Certify.Translation.AnyPropertyTests.counter_certified_caller_noninterference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counter_certified_caller_noninterference

/-- info: 'Certify.Translation.AnyPropertyTests.counter_certified_commutativity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counter_certified_commutativity

/-- info: 'Certify.Translation.AnyPropertyTests.counter_certified_trace_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counter_certified_trace_floor

/-- info: 'Certify.Translation.AnyPropertyTests.counter_certified_trace_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counter_certified_trace_frame

/-- info: 'Certify.Translation.AnyPropertyTests.counter_certified_trace_monotonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counter_certified_trace_monotonic

/-! ## Test 4: `SpecConnect.Tactic` & `SpecProof` discharge improvements -/

section SpecDischargeTests
open SolidCore.Spec Certify.SpecConnect

private def divRoundFn : FnSpec :=
  { name := "Math.divUp", selector := 1, params := [.uint 256, .uint 256], rets := [.uint 256],
    payable := false,
    requires := [.bin .gt (.arg 1) (.lit 0)],
    ensures := [.bin .le (.ret 0) (.arg 0)],
    succeedsIf := [] }

private def divRoundBundle : Bundle :=
  ⟨{ name := "Math", fns := [], ghosts := [], invariants := [], specs := [divRoundFn] }, 0⟩

private def retWord (e : WExpr) : List OByte :=
  [.byteOf e 0, .byteOf e 1, .byteOf e 2, .byteOf e 3, .byteOf e 4, .byteOf e 5, .byteOf e 6, .byteOf e 7,
   .byteOf e 8, .byteOf e 9, .byteOf e 10, .byteOf e 11, .byteOf e 12, .byteOf e 13, .byteOf e 14, .byteOf e 15,
   .byteOf e 16, .byteOf e 17, .byteOf e 18, .byteOf e 19, .byteOf e 20, .byteOf e 21, .byteOf e 22, .byteOf e 23,
   .byteOf e 24, .byteOf e 25, .byteOf e 26, .byteOf e 27, .byteOf e 28, .byteOf e 29, .byteOf e 30, .byteOf e 31]

private def divRoundTree : Tree :=
  .halt true (retWord (.bin .div (.arg 0) (.arg 1))) [] []

/-- Variable divisor `a / b ≤ a` closed automatically by `closeDivBounds` via `certify_meets`. -/
theorem test_variable_divisor_meets :
    TreeMeetsFrom divRoundBundle divRoundFn 2 divRoundTree := by
  certify_meets [divRoundTree, retWord, divRoundFn, divRoundBundle, ctxAt]

private def impliesFn : FnSpec :=
  { name := "Guard.check", selector := 2, params := [.uint 8], rets := [.uint 8],
    payable := false,
    requires := [.bin .implies (.bin .gt (.arg 0) (.lit 10)) (.bin .lt (.arg 0) (.lit 100))],
    ensures := [.bin .implies (.bin .gt (.arg 0) (.lit 10)) (.bin .lt (.ret 0) (.lit 100))],
    succeedsIf := [] }

private def impliesBundle : Bundle :=
  ⟨{ name := "Guard", fns := [], ghosts := [], invariants := [], specs := [impliesFn] }, 0⟩

private def impliesTree : Tree :=
  .halt true (retWord (.bin .and (.arg 0) (.lit 255))) [] []

/-- Narrow-width `uint8` mask (`arg 0 &&& 255`) + `==>` implication in both `requires` and
`ensures` closed automatically by `certify_meets`. -/
theorem test_implies_narrow_meets :
    TreeMeetsFrom impliesBundle impliesFn 1 impliesTree := by
  certify_meets [impliesTree, retWord, impliesFn, impliesBundle, ctxAt]

private def impliesWitness : Certify.Translation.Policy.Witness :=
  ⟨[20], [], [150], []⟩

/-- `certify_policy_witness` checks witnesses for specs containing `==>` and narrow-width types. -/
theorem test_implies_policy_witness :
    Certify.Translation.Policy.Witness.check impliesWitness impliesBundle impliesFn = true := by
  certify_policy_witness impliesWitness impliesFn impliesBundle

/-- info: 'Certify.Translation.AnyPropertyTests.test_variable_divisor_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms test_variable_divisor_meets

/-- info: 'Certify.Translation.AnyPropertyTests.test_implies_narrow_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms test_implies_narrow_meets

/-- info: 'Certify.Translation.AnyPropertyTests.test_implies_policy_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms test_implies_policy_witness

end SpecDischargeTests

end Certify.Translation.AnyPropertyTests
