import SolidCore.Refinement.Universal.Check

/-!
# Immutable reads in the independent Solidity semantics

Recognize getter bodies by their typed operations, not by ABI or names.
A recognized return reads from the very immutable map installed by the
constructor. Unrelated entry points may use the full ordinary erasure.
-/

namespace Certify.Translation.Link
open SolidCore.Solidity.Source SolidCore.Refinement
open SolidCore.Refinement.Generic SolidCore.Refinement.Generic.Loop

/-- The kernel cannot compute `String.hash`. Instead, check the constructor's
actual immutable map against a list of writes (newest first), and use the
hash map API to prove the corresponding lookup equation for *every* key.
The list is a witness, not an extra premise on the deployment. -/
abbrev Writes := List (String × Nat)

abbrev Lookup := String → Option Value

def written : Writes → ImmutableMap
  | [] => {}
  | (key, n) :: rest => ImmutableMap.insertLoop (written rest) key (.word n)

def lookup : Writes → Lookup
  | [], _ => none
  | (key, n) :: rest, q => if key == q then some (.word n) else lookup rest q

theorem lookup_eq (rows : Writes) : lookup rows = ImmutableMap.lookup? (written rows) := by
  funext q
  induction rows with
  | nil => simp [lookup, written, ImmutableMap.lookup?]
  | cons head rows ih =>
    obtain ⟨k, n⟩ := head
    simp only [lookup, written, ih, ImmutableMap.lookup?, ImmutableMap.insertLoop,
      Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]

/-- A known initialized word with exactly the coercion performed by
`loadImmutableField`. Neither a missing field nor a default value suffices. -/
def initialized (fields : List ImmutableField) (read : Lookup) (name : String) : Option Nat := do
  let field ← fields.find? (·.name == name)
  let x ← read name
  let some (.word n) := field.ty.coerceValue? x | none
  if n < 2 ^ 256 then some n else none

variable {fields : List ImmutableField} {d : State} {ctx : Context}
  {rt : Runtime} {n : Nat} {key : String}

theorem loaded (hf : ctx.immutableFields = fields) (hm : rt.state.immutables = d.immutables)
    (ok : initialized fields d.immutable? key = some n) :
    n < 2 ^ 256 ∧ rt.loadImmutableField ctx key = .ok (.word n) := by
  unfold initialized at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨f, hit, x, hx, ok⟩ := ok
  split at ok <;> try contradiction
  rename_i v hv
  split at ok <;> try contradiction
  cases ok
  have read : rt.state.immutable? key = some x := by
    unfold State.immutable? at hx ⊢
    rw [hm, hx]
  refine ⟨by assumption, ?_⟩
  simp only [Runtime.loadImmutableField, Context.immutableField?, hf, hit, read, hv]

def readExpr (fields : List ImmutableField) (read : Lookup) : Expr → Option Nat
  | .immutable key | .castOp .uintCleanup 256 (.immutable key) => initialized fields read key
  | _ => none

theorem expr_sound (hf : ctx.immutableFields = fields) (hm : rt.state.immutables = d.immutables)
    (hc : ctx.checked = true) {e : Expr} (ok : readExpr fields d.immutable? e = some n) :
    n < 2 ^ 256 ∧ Expr.evalReturnValue ctx rt e = .done (.ok (.word n, rt)) := by
  unfold readExpr at ok
  split at ok <;> try contradiction
  all_goals
    obtain ⟨small, load⟩ := loaded hf hm ok
    refine ⟨small, ?_⟩
    simp only [Expr.evalReturnValue, Expr.eval, Expr.orderFuel, Expr.evalFuel, load, hc]
    first
      | rfl
      | simp only [bind, EvmCompiler.Simulation.Interaction.bind, liftM, monadLift,
          MonadLift.monadLift, SolI.ofExcept, pure, EvmCompiler.Simulation.Interaction.pure,
          uintCleanup_256 _ small]

/-- Skip empty statements only. A returned value bypasses the suffix. -/
private def firstStmt : List Stmt → Option Stmt
  | [] => none
  | .skip :: xs => firstStmt xs
  | x :: _ => some x

def getter (fields : List ImmutableField) (read : Lookup) : Nat → Stmt → Option Nat
  | _ + 1, .returnValues [e] => readExpr fields read e
  | k + 1, .block xs => (firstStmt xs).bind (getter fields read k)
  | _, _ => none

private theorem skip_prefix {ss : List Stmt} {s : Stmt} {k : Nat} {tbl : FunctionTable}
    (first : firstStmt ss = some s)
    (run : Stmt.eval (k + 1) tbl ctx rt s = .done (.ok (.returned rt [.word n]))) :
    Stmt.evalList (k + 1) tbl ctx rt ss = .done (.ok (.returned rt [.word n])) := by
  induction ss with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : x = .skip
    · subst x
      rw [evalList_cons_normal (s := .skip) (rt' := rt) (by rw [Stmt.eval]; rfl)]
      exact ih first
    · have eq : firstStmt (x :: xs) = some x := by cases x <;> first | contradiction | rfl
      rw [eq] at first
      cases first
      exact evalList_cons_stop run (fun _ h => by cases h)

theorem getter_sound (hf : ctx.immutableFields = fields) (hm : rt.state.immutables = d.immutables)
    (hc : ctx.checked = true) {s : Stmt} {k : Nat} (hit : getter fields d.immutable? k s = some n)
    (tbl : FunctionTable) :
    n < 2 ^ 256 ∧ Stmt.eval k tbl ctx rt s = .done (.ok (.returned rt [.word n])) := by
  induction k generalizing rt s with
  | zero => contradiction
  | succ k ih =>
    unfold getter at hit
    split at hit <;> try contradiction
    · obtain ⟨small, read⟩ := expr_sound hf hm hc hit
      refine ⟨small, ?_⟩
      rw [Stmt.eval]
      simp only [Expr.evalReturnList, Expr.listEvalFuel, Expr.evalReturnListFuel, read]
      rfl
    · rename_i hlen
      cases Nat.succ.inj hlen
      obtain ⟨s', hfirst, get⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨small, run⟩ := ih (rt := rt.pushScope) hm get
      cases k with
      | zero => contradiction
      | succ k =>
        refine ⟨small, ?_⟩
        simp only [Stmt.eval, skip_prefix hfirst run]
        rfl

open EthLib.Base SolarTV SolidCore.Solidity SolidCore.Refinement.Abi
open SolidCore.Refinement.Universal

def literalReturn (fn : FunctionDef) (n : Nat) : Br :=
  .leaf (.returned (initFrom fn) [.lit n] [])

/-- In addition to the ordinary, state-independent erasure, try a direct
immutable return with the same ABI guards and return encoder. -/
def readEntry (core : Source.Contract) (read : Lookup) (fuel : Nat) (fn : FunctionDef) :
    Option Tree := do
  let ws ← widthsOfT fn.params fn.paramAbiCleanups
  guard (fn.returns.all retBinding && tagsOk fn)
  let n ← getter core.immutableFields read fuel fn.body
  let out ← brTreeR fn (callerFact :: argFacts ws 0) (literalReturn fn n)
  return paramGuards ws 0 out

variable {fuel a sel blocks : Nat} {s : Source.State} {fn : FunctionDef} {t : Tree}
  {c : TypeCheck.CheckedContract} {σ : List (Nat × Nat)}

theorem dispatch_read (hlt : a < 2 ^ 160) (hs : Initial s σ) (hi : s.immutables = d.immutables)
    (hsel : sel < 2 ^ 32) (hf : c.core.findFunctionBySelector? sel = some fn)
    (he : readEntry c.core d.immutable? fuel fn = some t)
    (args : List Nat) (hlen : args.length = fn.params.length) (ha : ∀ b ∈ args, b < 2 ^ 256) :
    dispatch a fuel c s { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
      some (t.eval ⟨args, slotValue σ, solHash, a⟩).obs := by
  simp only [readEntry, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    pure, guard, Bool.and_eq_true] at he
  obtain ⟨ws, hw, _, g, n, read, out, ht, rfl⟩ := he
  split at g <;> try contradiction
  rename_i valid
  rw [paramGuards_eval ⟨args, slotValue σ, solHash, a⟩ out ha ws 0, List.drop_zero]
  have hdec := decode_argsT hw args hlen ha
  unfold dispatch
  simp only [Dirty.bytes_calldata]
  by_cases clean : argsClean ws args = true
  · rw [ite_eq_left clean]
    rw [ite_eq_left clean] at hdec
    have facts := (argFacts_hold ⟨args, slotValue σ, solHash, a⟩ ha ws 0 (by simpa using clean)).cons
      (callerFact_eval ⟨args, slotValue σ, solHash, a⟩ hlt)
    refine (abi_cleanR_exit_immutables hsel hf hw valid.1 fuel _ rfl a hs.store hs.events .caller
      hlen ha facts args facts rfl valid.2 hdec ht ?_ _ rfl).2
    intro rt installed rel
    let base := { c.core.context with sender := callerAddress, self := selfAddress, value := 0 }
    let cx := ABI.Contract.callContextAtWithBase c.core base selfAddress a 0
      ((natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args)
    obtain ⟨small, ran⟩ := getter_sound (ctx := cx) rfl (installed.trans hi) rfl read c.core.table
    refine ⟨.returned rt [.word n], ran, rel, ?_⟩
    simp only [retVals_nil, List.map_cons, List.map_nil, WExpr.eval, Nat.mod_eq_of_lt small]
  · rw [ite_eq_right clean]
    rw [ite_eq_right clean] at hdec
    simp only [ABI.Contract.callCalldataAtFromWithContext?, Dirty.readSelector_calldata _ hsel, hf]
    rw [show ((natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args).drop ABI.selectorBytes =
      Dirty.argBytes args by simp [ABI.selectorBytes, natToBytes_length], hdec]
    simp only [ABI.Contract.revertedCall?, ABI.Contract.encodeRevertData?, bind, Option.bind,
      Option.map_some, Source.observe]
    simp
    rfl

/-- The storage, event log, sender and value belong to this call. Only the
immutable map is shared with the constructor. -/
def state (d : Source.State) (storage : List (Nat × Nat)) : Source.State :=
  { Source.State.empty with
    immutables := d.immutables
    storage := storage.foldl (fun acc kv => StorageMap.insertLoop acc kv.1 kv.2)
      Source.State.empty.storage }

def runFrom (d : Source.State) (a fuel : Nat) (c : TypeCheck.CheckedContract)
    (call : Call) : Option Observable :=
  dispatch a fuel c (state d call.storage) call

def entry (core : Source.Contract) (read : Lookup) (fuel : Nat) (fn : FunctionDef) :
    Option Tree :=
  eraseEntry (envOf core) fuel fn <|> readEntry core read fuel fn

theorem entry_spec (he : entry c.core d.immutable? fuel fn = some t) :
    (∃ ws, widthsOfT fn.params fn.paramAbiCleanups = some ws) ∧
    (Erased fuel c fn t ∨ readEntry c.core d.immutable? fuel fn = some t) := by
  unfold entry at he
  cases old : eraseEntry (envOf c.core) fuel fn with
  | none =>
    rw [old] at he
    change readEntry c.core d.immutable? fuel fn = some t at he
    refine ⟨?_, .inr he⟩
    simp only [readEntry, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨ws, hw, _⟩ := he
    exact ⟨ws, hw⟩
  | some e =>
    rw [old] at he
    change some e = some t at he
    cases he
    have sound := erased_of old
    refine ⟨?_, .inl sound⟩
    obtain ⟨ws, b, out, hw, _⟩ := sound
    exact ⟨ws, hw⟩

open SolarTV.MIR.Lowered

def lower (fuel blocks : Nat) (core : Source.Contract) (read : Lookup)
    (m : Module) (f : Fn) : Bool :=
  decide (f.sel < 2 ^ 32) &&
    match core.findFunctionBySelector? f.sel with
    | none => false
    | some fn =>
      decide (fn.params.length = f.params.length) &&
        match entry core read fuel fn, symTree m f.sel f.params.length blocks .allSym with
        | some src, some mir => compareCalls src mir
        | _, _ => false

variable {m : Module} {f : Fn}

theorem lower_spec (hl : lower fuel blocks c.core d.immutable? m f = true) :
    f.sel < 2 ^ 32 ∧ ∃ fn t1 t2, c.core.findFunctionBySelector? f.sel = some fn ∧
      fn.params.length = f.params.length ∧ entry c.core d.immutable? fuel fn = some t1 ∧
      symTree m f.sel f.params.length blocks .allSym = some t2 ∧ compareCalls t1 t2 = true := by
  unfold lower at hl
  cases hf : c.core.findFunctionBySelector? f.sel with
  | none => simp [hf] at hl
  | some fn =>
    cases hs : entry c.core d.immutable? fuel fn with
    | none => simp [hf, hs] at hl
    | some src =>
      cases hm : symTree m f.sel f.params.length blocks .allSym with
      | none => simp [hf, hs, hm] at hl
      | some mir =>
        simp only [hf, hs, hm, Bool.and_eq_true, decide_eq_true_eq] at hl
        exact ⟨hl.1, fn, src, mir, rfl, hl.2.1, hs, rfl, hl.2.2⟩

theorem agreeAt (hlt : a < 2 ^ 160)
    (hl : (selectors c).all (lower fuel blocks c.core d.immutable? m) = true)
    (hv : checkValue blocks c.core m (selectors c) .allSym = true)
    {call : Call} (hc : Certificate.valid c call) :
    ∀ st : Source.State, Initial st call.storage → st.immutables = d.immutables →
    ∃ obs, dispatch a fuel c st call = some obs ∧ (moduleSem (oracleFrom a)).run m call = some obs := by
  obtain ⟨store, value, _, hvlt, f, hf, args, len, ha, rfl⟩ := hc
  intro st hs hi
  obtain ⟨hsel, fn, src, mir, found, n, he, hm, same⟩ :=
    lower_spec (List.all_eq_true.mp hl f hf)
  obtain ⟨⟨ws, hw⟩, body⟩ := entry_spec he
  have ask := (fromOk hlt).envAsk hlt args (slotValue store)
  have hn := len.trans n.symm
  by_cases hv0 : value = 0
  · subst value
    refine ⟨(src.eval ⟨args, slotValue store, solHash, a⟩).obs, ?_, ?_⟩
    · rcases body with regular | reader
      · exact dispatch_zero hlt hs hsel found regular args hn ha
      · exact dispatch_read hlt hs hi hsel found reader args hn ha
    · rw [← len] at hm
      rw [symTree_sound (callFactsFrom f.sel hsel args ha store a) _ m ask hm,
        ← compareCalls_sound (ρ := ⟨args, slotValue store, solHash, a⟩) (slotValue_store store) hlt same]
  · obtain ⟨hp, tree, ht, hr⟩ := checkValue_mem hv hf found
    refine ⟨_, dispatch_paid_of_widths (a := a) (σ := store) (s := st)
      hsel found hw hp args hn ha hv0 hvlt, ?_⟩
    rw [← len] at ht
    rw [symTreeValue_sound (callFactsFromValue f.sel hsel args ha store a hv0 hvlt)
      _ m ask ht, Tree.eval_revertsEmpty _ _ hr]
    rfl

end Certify.Translation.Link
