import SolidCore.Refinement.Generic.CallMirRun
import SolidCore.Refinement.Generic.TraceTree
import SolidCore.Refinement.Generic.TraceErase
import SolidCore.Refinement.Generic.TraceEraseRun

/-!
# Solar's first lowered MIR with zero-value calls, run symbolically (slice 1) — plan

This file holds the MIR side of the trace stage: the symbolic run of the first lowered MIR to a
trace tree (`TTree`, Generic/TraceTree.lean) and, next, its soundness under a MIR oracle. The run's
definitions follow the plan; the soundness proofs are not written yet.

One more difference from the one-call run: `CallMir` uses one number `n` both as the argument count
(calldata reads, `symEffect`) and as the position of the answer's words (return-data reads, the
bubble check, the output memory). With several calls they differ, so the effects here take both:
`np`, the argument count, and `nr`, the current call's kept-argument count, where its answer's size
word is `arg nr`.

## What carries over from the one-call route (Generic/CallMir.lean, CallMirRun.lean)

`symTreeC` runs the module symbolically before a call (`symRunPre`, the pre-phase, which is
`symTree`'s run plus the `gas` effect), records the call's request and the writes so far
(`.callAt r ... oo os`), and runs the post-phase twice (`symRunAfter` with the flag 1 and 0, the
latter required to bubble). `symTreeC_sound` relates it to `(moduleSem o).run` under an oracle
that answers the call as the callee does (`OAns`). Reused as they are: the values and environments
(`CV`, `CEnv`), the effects before a call (`symEffectPre`), the memory a call writes
(`memShort`/`memLong`, the decoder's branch `shortCond`), phis, switches, frames, and the
relations of CallMirRun (`StRel`, `CEnvRel`, `PreRel`) with their lemmas.

## What is new

1. **`CALL` with the literal value 0** in place of `STATICCALL`: `isExtCall` already reports the
   call's operands; the request records `static := false` and value `lit 0`, and the run refuses a
   value operand that is not the literal 0, any other call kind, and `CALLCODE`/`DELEGATECALL`.
2. **The storage after a call is the oracle's** (`o.storageAfter world`), not the storage before:
   after the call the symbolic state starts afresh, with no writes, over the resumed valuation
   (`Val.resumed m a`, whose storage is the answer's); `OAnsT` (the oracle relation) adds that the
   oracle's storage after the call is the callee's `TAns.store` (the MIR counterpart of
   `CallsAgree.calls`'s storage clause).
3. **Up to two calls on a path**: the post-phase may itself reach a call, which is recorded as a
   nested `TTree.call`; the run is one recursive function over a call budget (2) instead of a
   pre/post split.
4. **Values that survive a call**: like the source erasure's `callSafe`, a value the continuation
   reads from before the call must read no storage and only kept arguments (`storageFree`,
   `argBound ≤ m`). The MIR run's environment (`CEnv`) and memory (`SState.mem`) are functions over
   every position, so this cannot be checked value by value at the call. Instead:
   * **environment, lazily**: at the call every value that fails the check becomes `CV.gas`, the
     fragment's poison (only a call's gas operand may read it, and any other use makes the run
     `none`); so a stale value the continuation reads refuses the function, and one it never reads
     changes nothing (`CEnvRel` relates `.gas` to every concrete value);
   * **memory, by a flag**: memory changes only by `mstore` (`symEffect`) and by a call's output
     (`memShort`/`memLong`, the answer's bytes over the bytes before). The run carries `memClean`,
     cleared when an `mstore` writes a word that fails the check against the arguments kept so far
     (`np` before the first call, `m + 2` after a call keeping `m`, never more than the next call
     keeps); a call requires `memClean`. Its invariant: every byte of a clean memory reads no
     storage and only kept arguments.
   * **gas reads after a call**: the second call's gas operand reads `gas` after the first call,
     which `symEffectPost` refuses; the trace run's own effect function allows it (the gas word
     is only ever a call's gas operand, as before the first call).

## The kept arguments, shared with the source

`TTree.agreeP` compares a call node's kept-argument count `n` on both sides, so both erasures must
pick it the same way. Both will keep `m = np + 2·k` words at the `k`-th call on a path (from 0):
the `np` parameters, then each earlier answer's size word and first word (slice 1 returns one
word, and the decoder reads only those two). This needs one change on the source side
(Generic/TraceErase.lean): `eraseStmtT` threads the count of calls so far (with the freshness flag
through `eraseSeqT`/`frAfter`) and uses `m = np + 2·k`, refusing a call where a local reads an
argument at or past `m` (`argBound ≤ m`, already a checked condition). `TraceEraseRun`'s proofs use
`m` only through that bound, so they carry over.

## The theorem

`symTreeT_sound`: on a call that gives the run what `CallFacts` says, under every oracle that answers
the call nodes the path reaches as the callee `A` does, with the storage after each call the
callee's (`OAnsT o A ρ n T`), SolarTV's lowered MIR shows `(T.eval A [] ρ).obs` rolled back to the
call's storage on failure (as the source side's `fold_finish`). Composed with the source side
(`Trace.source_runS`) through `TTree.agreeP_sound`, it gives the source-to-MIR stage on every call
both erasures accept, for the callee the run's answers define.

## Order of work

1. The source change (kept arguments `np + 2·k`), rechecked against `TraceEraseRun`.
2. `symRunT` and `symTreeT` (definitions), compiled.
3. `OAnsT` and the soundness of one call node; then the recursion over the budget.
4. The composition with the source side.
-/

namespace SolidCore.Refinement.Generic
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered EvmRules

/-! ## Effects -/

/-- Whether an effect keeps memory clean, against the `na` arguments kept so far: an `mstore` of a
word that reads no storage and only those arguments; every other effect the fragment allows writes
no memory. -/
def memOk (na : Nat) : Effect → List CV → Bool
  | .mstore, [_, .v (.w e)] => e.storageFree && decide (e.argBound ≤ na)
  | .mstore, _ => false
  | _, _ => true

/-- An effect after a call, as `symEffectPost` with its two numbers apart: the return data's size
word is `arg nr` (the call's kept-argument count), and the call-free run's effects read the `np`
argument words. -/
def symEffectPostT (ev : EnvFlags) (cv : SV) (np nr : Nat) (eff : Effect) (args : List CV) (st : SState)
    (rdc : Option Nat) : Option (Option CV × SState × Option Nat) :=
  match eff, args with
  | .returndatasize, [] => some (some (.v (.w (.arg nr))), st, rdc)
  | .returndatasize, _ => none
  | .returndatacopy, [.v (.w (.lit d)), .v (.w (.lit 0)), .v (.w (.arg i))] =>
    if i = nr ∧ rdc = none then some (none, st, some (d % wordSize)) else none
  | .returndatacopy, _ => none
  | .gas, _ => none
  | .call _, _ => none
  | eff, args =>
    match rdc with
    | some _ => none
    | none =>
      match cvSVs args with
      | some sargs =>
        match symEffect ev cv np eff sargs st with
        | some (r, st') => some (r.map CV.v, st', none)
        | none => none
      | none => none

/-- An effect of the trace run: before the first call `symEffectPre` (with the gas read); after a
call a gas read (only a call's gas operand may read it) or `symEffectPostT`. -/
def symEffectT (ev : EnvFlags) (cv : SV) (np nr : Nat) (eff : Effect) (args : List CV) (st : SState) :
    Phase → Option (Option CV × SState × Phase)
  | .pre =>
    match symEffectPre ev cv np eff args st with
    | some (r, st') => some (r, st', .pre)
    | none => none
  | .post rdc =>
    match eff, args with
    | .gas, [] => some (some .gas, st, .post rdc)
    | eff, args =>
      match symEffectPostT ev cv np nr eff args st rdc with
      | some (r, st', rdc') => some (r, st', .post rdc')
      | none => none

/-! ## Instructions -/

/-- The instructions of a block up to its first internal call, as `symInstsC`, with the trace run's
effects and the memory flag. -/
def symInstsT (ev : EnvFlags) (cv : SV) (sel np nr na : Nat) (K : Facts) :
    List Inst → CEnv → SState → Phase → Bool → Option (CEnv × SState × Phase × Bool)
  | [], env, st, ph, cl => some (env, st, ph, cl)
  | .pure dst op args :: rest, env, st, ph, cl =>
    match cvSVs (args.map (CV.ofOperand env)) with
    | some sargs =>
      match symPure sel op sargs with
      | some v => symInstsT ev cv sel np nr na K rest (env.set dst (.v v)) st ph cl
      | none => none
    | none => none
  | .effect dst eff args :: rest, env, st, ph, cl =>
    match symEffectT ev cv np nr eff (args.map (CV.ofOperand env)) st ph with
    | some (res, st', ph') =>
      let cl' := cl && memOk na eff (args.map (CV.ofOperand env))
      let env := match dst, res with
        | some d, some v => env.set d v
        | _, _ => env
      symInstsT ev cv sel np nr na K rest env st' ph' cl'
    | none => none
  | .ne dst a b :: rest, env, st, ph, cl =>
    match CV.ofOperand env a, CV.ofOperand env b with
    | .v (.w x), .v (.w y) =>
      symInstsT ev cv sel np nr na K rest (env.set dst (.v (.w (mkUn .iszero (mkBin .eq x y))))) st ph cl
    | .v .paid, .v (.w (.lit z)) =>
      if z % wordSize = 0 then symInstsT ev cv sel np nr na K rest (env.set dst (.v (.w (.lit 1)))) st ph cl
      else none
    | .v (.w (.lit z)), .v .paid =>
      if z % wordSize = 0 then symInstsT ev cv sel np nr na K rest (env.set dst (.v (.w (.lit 1)))) st ph cl
      else none
    | _, _ => none
  | .assume negated op args :: rest, env, st, ph, cl =>
    match cvSVs (args.map (CV.ofOperand env)) with
    | some sargs =>
      match symPure sel op sargs with
      | some (.w e) =>
        match (e.simp K).decided K with
        | some v =>
          if v % wordSize = 0 then (if negated then symInstsT ev cv sel np nr na K rest env st ph cl else none)
          else (if negated then none else symInstsT ev cv sel np nr na K rest env st ph cl)
        | none => none
      | _ => none
    | none => none
  | .word dst a :: rest, env, st, ph, cl =>
    match CV.ofOperand env a with
    | .v (.w e) => symInstsT ev cv sel np nr na K rest (env.set dst (.v (.w e))) st ph cl
    | _ => none
  | .heapFloor dst floor :: rest, env, st, ph, cl =>
    symInstsT ev cv sel np nr na K rest (env.set dst (.v (.w (.lit floor.toNat)))) st ph cl
  | _ :: _, _, _, _, _ => none

/-! ## Segments and steps -/

/-- A `CALL` instruction: its destination and operands. -/
def isExtCallT : Inst → Option (Option Nat × List Operand)
  | .effect dst (.call .call) args => some (dst, args)
  | _ => none

/-- The instructions before the first `CALL` of a block's instructions, its destination and
operands, and the instructions after it; none when an internal call or no `CALL` comes first. -/
def splitExtT : List Inst → Option (List Inst × Option Nat × List Operand × List Inst)
  | [] => none
  | inst :: rest =>
    match isExtCallT inst with
    | some (dst, args) => some ([], dst, args, rest)
    | none =>
      if instIsCall inst then none
      else
        match splitExtT rest with
        | some (pre, dst, args, post) => some (inst :: pre, dst, args, post)
        | none => none

/-- The rest of a block with no `CALL`, as `symSegmentPlain`, with the trace run's instructions. -/
def symSegmentPlainT (ev : EnvFlags) (cv : SV) (m : Module) (sel np nr na : Nat) (K : Facts)
    (stack : List CReturn) (fn b : Nat) (insts : List Inst) (term : Terminator) (env : CEnv)
    (st : SState) (ph : Phase) (cl : Bool) : Option (CNext × Bool) :=
  match splitCall insts with
  | (before, some (dst, callee, args, [], none, rest)) =>
    match symInstsT ev cv sel np nr na K before env st ph cl with
    | none => none
    | some (env, st, ph, cl) =>
      match symCallee m callee with
      | none => none
      | some g =>
        match symBindParamsC g.params (args.map (CV.ofOperand env)) (fun _ => .v (.w (.lit 0))) with
        | none => none
        | some inner =>
          if readOk ph then
            some (.go (⟨fn, b, dst, rest, term, env⟩ :: stack) (.enter callee 0 0) inner (symStart g st) ph, cl)
          else none
  | (_, some _) => none
  | (before, none) =>
    match symInstsT ev cv sel np nr na K before env st ph cl with
    | none => none
    | some (env, st, ph, cl) => (symTermC m nr K stack fn b env st ph term).map (·, cl)

/-- The rest of a block: the `CALL` when the instructions reach one (with the literal value 0 and
constant ranges), else the plain segment. -/
def symSegmentT (ev : EnvFlags) (cv : SV) (m : Module) (sel np nr na : Nat) (K : Facts)
    (stack : List CReturn) (fn b : Nat) (insts : List Inst) (term : Terminator) (env : CEnv)
    (st : SState) (ph : Phase) (cl : Bool) : Option (CNext × Bool) :=
  match splitExtT insts with
  | some (pre, dst, args, post) =>
    match symInstsT ev cv sel np nr na K pre env st ph cl with
    | some (env', st', ph', cl') =>
      if readOk ph' then
        match args.map (CV.ofOperand env') with
        | [_, .v (.w e), .v (.w (.lit 0)), .v (.w (.lit io)), .v (.w (.lit is)), .v (.w (.lit oo)),
            .v (.w (.lit os))] =>
          some (.callAt ⟨false, e, .lit 0, outBytes st'.mem (io % wordSize) (is % wordSize)⟩ stack dst
            (.resume fn b post term) env' st' (oo % wordSize) (os % wordSize), cl')
        | _ => none
      else none
    | none => none
  | none => symSegmentPlainT ev cv m sel np nr na K stack fn b insts term env st ph cl

/-- One step of the module, as `symStepC`. -/
def symStepT (ev : EnvFlags) (cv : SV) (m : Module) (sel np nr na : Nat) (K : Facts) :
    List CReturn → Pos → CEnv → SState → Phase → Bool → Option (CNext × Bool)
  | stack, .enter fn pred b, env, st, ph, cl =>
    match m.functions[fn]? with
    | none => none
    | some f =>
      match f.blocks[b]? with
      | none => none
      | some blk =>
        match symPhisC env pred blk.phis env with
        | none => none
        | some env => symSegmentT ev cv m sel np nr na K stack fn b blk.insts blk.term env st ph cl
  | stack, .resume fn b insts term, env, st, ph, cl =>
    symSegmentT ev cv m sel np nr na K stack fn b insts term env st ph cl

/-! ## The run -/

/-- The environment after a call keeping `m` arguments: a word that reads storage or an argument at
or past `m` becomes the poison `gas`, which only a call's gas operand may read. -/
def CEnv.clean (m : Nat) (env : CEnv) : CEnv := fun j =>
  match env j with
  | .v (.w e) => if e.storageFree ∧ e.argBound ≤ m then .v (.w e) else .gas
  | x => x

/-- A pending return after a call keeping `m` arguments: its environment cleaned. -/
def CReturn.clean (m : Nat) (r : CReturn) : CReturn := { r with env := CEnv.clean m r.env }

/-- The facts after a call keeping `m` arguments: those that read no storage and only those
arguments, which hold over the resumed valuation too. -/
def Facts.clean (m : Nat) (K : Facts) : Facts :=
  K.filter fun p => p.1.storageFree && decide (p.1.argBound ≤ m)

/-- How a run ends on every path: a trace tree, or a bubbled failure. -/
inductive TOutM where
  | tree (T : TTree)
  | bubble
  deriving DecidableEq, Repr

/-- **The trace run**, one step per unit of fuel, with at most `budget` more calls: `nr` is the
current call's kept-argument count (the answer's size word `arg nr`), `na` the arguments kept so
far, `cl` the memory flag. At a `CALL` (memory clean, no logs yet, output at most one word) the run
keeps `m = na` words, goes on with the flag 1 and 0 from a fresh state (no writes) over the cleaned
environment, pending returns and facts and the call's output in memory, as `symRunAfter` does: the success side must give a
trace tree, the failure side must bubble. -/
def symRunT (ev : EnvFlags) (cv : SV) (m : Module) (sel np : Nat) :
    Nat → Nat → Nat → Nat → List CReturn → Pos → CEnv → SState → Phase → Facts → Bool → Option TOutM
  | 0, _, _, _, _, _, _, _, _, _, _ => none
  | fuel + 1, budget, nr, na, stack, pos, env, st, ph, K, cl =>
    match symStepT ev cv m sel np nr na K stack pos env st ph cl with
    | some (.done T, _) => some (.tree (.tree T))
    | some (.bubble, _) => some .bubble
    | some (.go stack pos env st ph, cl) => symRunT ev cv m sel np fuel budget nr na stack pos env st ph K cl
    | some (.fork e stack fn b yes no env st ph, cl) =>
      match symRunT ev cv m sel np fuel budget nr na stack (.enter fn b yes) env st ph (K.add e true) cl,
        symRunT ev cv m sel np fuel budget nr na stack (.enter fn b no) env st ph (K.add e false) cl with
      | some (.tree t), some (.tree f) => some (.tree (.ite e t f))
      | some .bubble, some .bubble => some .bubble
      | _, _ => none
    | some (.callAt r stack dst pos env st oo os, cl) =>
      if 0 < budget ∧ cl = true ∧ st.logs = [] ∧ os ≤ 32 then
        let mk := na
        let env := CEnv.clean mk env
        let stack := stack.map (CReturn.clean mk)
        let K := Facts.clean mk K
        let st0 : SState := { st with writes := [] }
        let after (flag : Nat) : Option TOutM :=
          let env := setDst env dst flag
          if os = 0 then
            symRunT ev cv m sel np fuel (budget - 1) mk (mk + 2) stack pos env st0 (.post none) K cl
          else
            match symRunT ev cv m sel np fuel (budget - 1) mk (mk + 2) stack pos env
                { st0 with mem := memShort st0.mem mk oo os } (.post none) (K.add (shortCond mk os) true) cl,
              symRunT ev cv m sel np fuel (budget - 1) mk (mk + 2) stack pos env
                { st0 with mem := memLong st0.mem mk oo os } (.post none) (K.add (shortCond mk os) false) cl with
            | some (.tree t), some (.tree f) => some (.tree (.ite (shortCond mk os) t f))
            | some .bubble, some .bubble => some .bubble
            | _, _ => none
        match after 1, after 0 with
        | some (.tree t), some .bubble => some (.tree (.call r st.writes mk t))
        | _, _ => none
      else none
    | _ => none

/-- The trace tree of a call of selector `sel` on `np` argument words, from the module's entry, with
at most two calls on a path. -/
def symTreeT (m : Module) (sel np fuel : Nat) (env : EnvFlags := .off) : Option TTree :=
  match symRunT env (.w (.lit 0)) m sel np fuel 2 np np [] (.enter m.entry 0 0) (fun _ => .v (.w (.lit 0)))
      (symEntryStart m SState.initial) .pre [] true with
  | some (.tree T) => some T
  | _ => none

/-! ## Soundness, step 3a: clean memory -/

def OByte.storageFree : OByte → Bool
  | .lit _ => true
  | .byteOf e _ => e.storageFree

def OByte.argBound : OByte → Nat
  | .lit _ => 0
  | .byteOf e _ => e.argBound

/-- **Clean memory**: every byte reads no storage and only arguments below `na`. -/
def MemClean (na : Nat) (mem : Nat → OByte) : Prop :=
  ∀ i, (mem i).storageFree = true ∧ (mem i).argBound ≤ na

theorem MemClean.mono {na na' : Nat} {mem : Nat → OByte} (h : MemClean na mem) (hle : na ≤ na') :
    MemClean na' mem := fun i => ⟨(h i).1, Nat.le_trans (h i).2 hle⟩

theorem memClean_initial (na : Nat) : MemClean na SState.initial.mem := fun _ => ⟨rfl, Nat.zero_le _⟩

theorem memClean_storeBytes {na : Nat} {mem : Nat → OByte} (h : MemClean na mem) (off : Nat) {e : WExpr}
    (he : e.storageFree = true) (hb : e.argBound ≤ na) : MemClean na (storeBytes mem off e) := by
  intro i
  unfold storeBytes
  split
  · exact ⟨he, hb⟩
  · exact h i

theorem memClean_symStart {na : Nat} (g : Function) {st : SState} (h : MemClean na st.mem) :
    MemClean na (symStart g st).mem := by
  unfold symStart
  split
  · exact h
  · exact memClean_storeBytes h 64 rfl (Nat.zero_le _)

theorem memClean_symEntryStart {na : Nat} (m : Module) {st : SState} (h : MemClean na st.mem) :
    MemClean na (symEntryStart m st).mem := by
  unfold symEntryStart
  split
  · exact memClean_symStart _ h
  · exact h

/-- **Only `mstore` changes memory** in the call-free run's effects. -/
theorem symEffect_mem {ev : EnvFlags} {cv : SV} {n : Nat} {eff : Effect} {args : List SV} {st st' : SState}
    {r : Option SV} (h : symEffect ev cv n eff args st = some (r, st')) :
    st'.mem = st.mem ∨ ∃ off e, eff = .mstore ∧ args = [.w (.lit off), .w e] ∧
      st'.mem = storeBytes st.mem (off % wordSize) e := by
  unfold symEffect at h
  split at h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact Or.inl rfl)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
       exact Or.inr ⟨_, _, rfl, rfl, rfl⟩)
    | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, -, -, rfl⟩ := h; exact Or.inl rfl)
    | (split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
       obtain ⟨-, rfl⟩ := h; exact Or.inl rfl)
    | (split at h
       · split at h
         · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact Or.inl rfl
         · simp at h
       · simp at h)
    | (split at h
       · split at h
         · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
         · simp at h
       · simp at h)
    | simp at h

/-- **A memory-clean effect keeps memory clean.** -/
theorem memClean_symEffect {ev : EnvFlags} {cv : SV} {n na : Nat} {eff : Effect} {args : List SV}
    {st st' : SState} {r : Option SV} (h : symEffect ev cv n eff args st = some (r, st'))
    (hok : memOk na eff (args.map CV.v) = true) (hc : MemClean na st.mem) : MemClean na st'.mem := by
  rcases symEffect_mem h with he | ⟨off, e, rfl, rfl, he⟩
  · rw [he]; exact hc
  · rw [he]
    simp only [memOk, List.map_cons, List.map_nil, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact memClean_storeBytes hc _ hok.1 hok.2

/-- **The call's output keeps memory clean** when it is at most one word: its bytes read the
answer's size word `arg n` and first word `arg (n + 1)`, both kept by the next call. -/
theorem memClean_memLong {na na' n off size : Nat} {mem : Nat → OByte} (hc : MemClean na mem)
    (hle : na ≤ na') (hn : n + 2 ≤ na') (hs : size ≤ 32) : MemClean na' (memLong mem n off size) := by
  intro i
  unfold memLong
  split
  · rename_i hi
    have : (i - off) / 32 = 0 := Nat.div_eq_of_lt (by omega)
    simp only [OByte.storageFree, OByte.argBound, WExpr.storageFree, WExpr.argBound, this]
    first | exact ⟨trivial, by omega⟩ | exact ⟨rfl, by omega⟩ | omega
  · exact (hc.mono hle) i

theorem OByte.word_clean {b : OByte} {na : Nat} (h : b.storageFree = true ∧ b.argBound ≤ na) :
    b.word.storageFree = true ∧ b.word.argBound ≤ na := by
  cases b with
  | lit _ => simp [OByte.word, WExpr.storageFree, WExpr.argBound]
  | byteOf e i =>
    simp only [OByte.storageFree, OByte.argBound] at h
    simp only [OByte.word]
    split <;> simp [WExpr.storageFree, WExpr.argBound, h.1, h.2]

theorem memClean_memShort {na na' n off size : Nat} {mem : Nat → OByte} (hc : MemClean na mem)
    (hle : na ≤ na') (hn : n + 2 ≤ na') (hs : size ≤ 32) : MemClean na' (memShort mem n off size) := by
  intro i
  unfold memShort
  split
  · rename_i hi
    have : (i - off) / 32 = 0 := Nat.div_eq_of_lt (by omega)
    have hw := OByte.word_clean ((hc.mono hle) i)
    simp only [OByte.storageFree, OByte.argBound, WExpr.storageFree, WExpr.argBound, retByte, this,
      Bool.and_eq_true, hw.1, true_and, Nat.add_zero]
    have hw2 := hw.2
    simp only [Nat.max_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
  · exact (hc.mono hle) i

/-! ## Soundness, step 3b: what survives a call -/

/-- **The cleaned environment holds over the resumed valuation**: a kept word has the same value
after the call (`WExpr.eval_resumed`), the poison `gas` relates to every value, and the calldata
and value tags do not read the valuation. -/
theorem CEnvRel.clean {ρ : Val} {call : Call} {env : Env} {cenv : CEnv} (h : CEnvRel ρ call env cenv)
    (m : Nat) (a : TAns) : CEnvRel (ρ.resumed m a) call env (CEnv.clean m cenv) := by
  intro j
  have hj := h j
  unfold CEnv.clean
  cases hc : cenv j with
  | gas => trivial
  | v x =>
    rw [hc] at hj
    cases x with
    | w e =>
      simp only
      split
      · rename_i hcond
        simp only [CV.Rel, SV.Rel] at hj ⊢
        rw [WExpr.eval_resumed ρ m a e hcond.1 hcond.2]
        exact hj
      · trivial
    | cd0 => exact hj
    | paid => exact hj

/-- A byte that reads no storage and only kept arguments has the same value after the call. -/
theorem OByte.eval_resumed (ρ : Val) (m : Nat) (a : TAns) {b : OByte}
    (h : b.storageFree = true ∧ b.argBound ≤ m) : b.eval (ρ.resumed m a) = b.eval ρ := by
  cases b with
  | lit _ => rfl
  | byteOf e i =>
    simp only [OByte.storageFree, OByte.argBound] at h
    simp only [OByte.eval, WExpr.eval_resumed ρ m a e h.1 h.2]

/-- **Clean memory reads the same after the call.** -/
theorem mem_resumed {ρ : Val} {m : Nat} (a : TAns) {mem : Nat → OByte} (hc : MemClean m mem)
    {x : Nat → Nat} (h : ∀ i, x i = (mem i).eval ρ) : ∀ i, x i = (mem i).eval (ρ.resumed m a) := by
  intro i
  rw [OByte.eval_resumed ρ m a (hc i)]
  exact h i

/-- info: 'SolidCore.Refinement.Generic.CEnvRel.clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CEnvRel.clean

/-! ## Soundness, step 3d'': no creation in the world

A run's table answers the `k`-th message it sends, a call or a creation, while the trace run's answers
are indexed by calls alone (`machineCalls`). The two agree on worlds with no creation, and the trace
run's worlds have none: it accepts no `CREATE` or `CREATE2` effect. -/

/-- A creation event. -/
def evCreates : Event → Bool
  | .create .. => true
  | _ => false

/-- A world with no creation event. -/
def NoCreate (w : List Event) : Prop := ∀ e ∈ w, evCreates e = false

theorem noCreate_nil : NoCreate [] := fun _ h => absurd h List.not_mem_nil

theorem NoCreate.append {a b : List Event} (ha : NoCreate a) (hb : NoCreate b) : NoCreate (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

theorem NoCreate.snoc {a : List Event} (ha : NoCreate a) {e : Event} (he : evCreates e = false) :
    NoCreate (a ++ [e]) :=
  ha.append fun e' h => by
    simp only [List.mem_singleton] at h
    subst h
    exact he

/-- An effect that creates a contract. -/
def effCreates : Effect → Bool
  | .create | .create2 => true
  | _ => false

/-- An instruction that creates a contract. -/
def instCreates : Inst → Bool
  | .effect _ eff _ => effCreates eff
  | _ => false

theorem called_world (o : Oracle) (kind : CallKind) (s : State) (mem : Mem) (oo os : Word) (w : List Event) :
    (called o kind s mem oo os w).world = w := by
  unfold called; split <;> rfl

/-- **An effect that creates nothing adds no creation to the world.** -/
theorem apply_noCreate {o : Oracle} {call : Call} {eff : Effect} (hcr : effCreates eff = false)
    {args : List Word} {s s' : State} {r : Option Word} (h : eff.apply o call args s = some (r, s'))
    (hw : NoCreate s.world) : NoCreate s'.world := by
  unfold Effect.apply at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp [effCreates] at hcr; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨-, rfl⟩ := h
       first
         | exact hw
         | exact hw.snoc rfl
         | (rw [called_world]; exact hw.snoc rfl))

/-- **Instructions that create nothing add no creation to the world.** -/
theorem execInsts_noCreate {o : Oracle} {call : Call} :
    ∀ (insts : List Inst) (env env' : Env) (s s' : State), insts.all (fun i => !instCreates i) = true →
      execInsts o call insts env s = some (env', s') → NoCreate s.world → NoCreate s'.world
  | [], _, _, _, _, _, h, hw => by
    simp only [execInsts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hw
  | i :: rest, env, env', s, s', hall, h, hw => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
    obtain ⟨hi, hrest⟩ := hall
    cases i
    case effect dst eff args =>
      simp only [execInsts] at h
      split at h
      · rename_i res s1 hap
        exact execInsts_noCreate rest _ env' s1 s' hrest h (apply_noCreate (by simpa [instCreates] using hi) hap hw)
      · simp at h
    case alloc dst pl =>
      cases pl <;> simp only [execInsts] at h <;> exact execInsts_noCreate rest _ env' _ s' hrest h hw
    case call => simp [execInsts] at h
    all_goals
      simp only [execInsts] at h
      repeat' split at h
    all_goals first
      | (simp at h; done)
      | exact execInsts_noCreate rest _ env' _ s' hrest h hw

theorem symEffect_creates {ev : EnvFlags} {cv : SV} {n : Nat} {eff : Effect} {sargs : List SV} {st : SState}
    {x : Option SV × SState} (h : symEffect ev cv n eff sargs st = some x) : effCreates eff = false := by
  cases eff <;> (try rfl) <;> (unfold symEffect at h; repeat' split at h) <;> simp_all

theorem symEffectPre_creates {ev : EnvFlags} {cv : SV} {n : Nat} {eff : Effect} {args : List CV} {st : SState}
    {x : Option CV × SState} (h : symEffectPre ev cv n eff args st = some x) : effCreates eff = false := by
  unfold symEffectPre at h
  repeat' split at h
  all_goals first
    | rfl
    | (simp at h; done)
    | exact symEffect_creates ‹symEffect _ _ _ _ _ _ = some _›

theorem symEffectPostT_creates {ev : EnvFlags} {cv : SV} {np nr : Nat} {eff : Effect} {args : List CV}
    {st : SState} {rdc : Option Nat} {x : Option CV × SState × Option Nat}
    (h : symEffectPostT ev cv np nr eff args st rdc = some x) : effCreates eff = false := by
  unfold symEffectPostT at h
  repeat' split at h
  all_goals first
    | rfl
    | (simp at h; done)
    | exact symEffect_creates ‹symEffect _ _ _ _ _ _ = some _›

/-- An effect the trace run accepts creates nothing. -/
theorem symEffectT_creates {ev : EnvFlags} {cv : SV} {np nr : Nat} {eff : Effect} {cargs : List CV}
    {st st' : SState} {ph ph' : Phase} {res : Option CV}
    (h : symEffectT ev cv np nr eff cargs st ph = some (res, st', ph')) : effCreates eff = false := by
  cases ph with
  | pre =>
    simp only [symEffectT] at h
    split at h
    · exact symEffectPre_creates ‹symEffectPre _ _ _ _ _ _ = some _›
    · simp at h
  | post rdc =>
    simp only [symEffectT] at h
    split at h
    · rfl
    · split at h
      · exact symEffectPostT_creates ‹symEffectPostT _ _ _ _ _ _ _ _ = some _›
      · simp at h

/-- **The instructions the trace run accepts create nothing.** -/
theorem symInstsT_creates {ev : EnvFlags} {cv : SV} {sel np nr na : Nat} {K : Facts} :
    ∀ (insts : List Inst) (env env' : CEnv) (st st' : SState) (ph ph' : Phase) (cl cl' : Bool),
      symInstsT ev cv sel np nr na K insts env st ph cl = some (env', st', ph', cl') →
      insts.all (fun i => !instCreates i) = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | .effect dst eff args :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    split at h
    · rename_i res st1 ph1 he
      simp only [List.all_cons, instCreates, symEffectT_creates he, Bool.not_false, Bool.true_and]
      exact symInstsT_creates rest _ env' st1 st' ph1 ph' _ cl' h
    · simp at h
  | .pure dst op args :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    repeat' split at h
    all_goals first
      | exact symInstsT_creates rest _ env' st st' ph ph' cl cl' h
      | simp at h
  | .ne dst a b :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    repeat' split at h
    all_goals first
      | exact symInstsT_creates rest _ env' st st' ph ph' cl cl' h
      | simp at h
  | .assume negated op args :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    repeat' split at h
    all_goals first
      | exact symInstsT_creates rest _ env' st st' ph ph' cl cl' h
      | simp at h
  | .word dst a :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    repeat' split at h
    all_goals first
      | exact symInstsT_creates rest _ env' st st' ph ph' cl cl' h
      | simp at h
  | .heapFloor dst floor :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    exact symInstsT_creates rest _ env' st st' ph ph' cl cl' h
  | .call .. :: _, _, _, _, _, _, _, _, _, h => by simp [symInstsT] at h

/-! ## Soundness, step 3c: the oracle and the state after a `CALL` -/

/-- The resumed valuation already holds the answer's words after the kept arguments. -/
theorem resumed_withAns (ρ : Val) (m : Nat) (a : TAns) : (ρ.resumed m a).withAns m a.c = ρ.resumed m a := by
  have h : (List.range m).map (fun i => ((List.range m).map (fun i => ρ.args.getD i 0) ++ ansWords a.c).getD i 0) =
      (List.range m).map (fun i => ρ.args.getD i 0) :=
    List.map_congr_left (fun i hi => getD_append_range ρ m _ i (List.mem_range.mp hi))
  simp only [Val.withAns, Val.resumed, h]

/-- **The oracle answers the calls a path reaches as the callee `A` does**: at the `k`-th call of the
path (after the history `th`), in every world that ends with that call (a `CALL` of its target with no
value, its input bytes and the caller's storage after the writes before it) after exactly `k` calls,
the oracle's answer is `A`'s (`AnsAt` over the resumed valuation, which is lawful: `Ok`) and the
storage after the call is `A`'s; and so on along the continuation, over the resumed valuation. -/
def OAnsT (o : Oracle) (A : TCallee) : List (CReqV × TAns) → Val → TTree → Prop
  | _, _, .tree _ => True
  | th, ρ, .ite c a b => if c.eval ρ = 0 then OAnsT o A th ρ b else OAnsT o A th ρ a
  | th, ρ, .call r ws m k =>
    (ρ.resumed m (A th (r.eval ρ) (Writes.store ρ ws))).Ok ∧
    (∀ (pre : List Event) (seen : List Word) (input : List Memory.Byte) (sto tr : Word → Word),
      (machineCalls pre).length = th.length → NoCreate pre → (seen.getD 1 0).toNat = r.target.eval ρ →
      (seen.getD 2 0).toNat = 0 → input.map BitVec.toNat = r.input.map (OByte.eval ρ) →
      (∀ k : Word, (sto k).toNat = Writes.store ρ ws k.toNat) →
      AnsAt o m (ρ.resumed m (A th (r.eval ρ) (Writes.store ρ ws)))
          (pre ++ [.call .call seen input sto tr]) (A th (r.eval ρ) (Writes.store ρ ws)).c ∧
        ((A th (r.eval ρ) (Writes.store ρ ws)).ok = true → ∀ k : Word, (o.storageAfter (pre ++ [.call .call seen input sto tr]) k).toNat =
          (A th (r.eval ρ) (Writes.store ρ ws)).store k.toNat)) ∧
    OAnsT o A (th ++ [(r.eval ρ, A th (r.eval ρ) (Writes.store ρ ws))])
      (ρ.resumed m (A th (r.eval ρ) (Writes.store ρ ws))) k

theorem called_bytes_call (o : Oracle) (s : State) (mem : Mem) (ooW osW : Word) (w : List Event) (i : Nat) :
    (called o .call s mem ooW osW w).memory.bytes i =
      if ooW.toNat ≤ i ∧ i < ooW.toNat + min osW.toNat (returndataSize o w).toNat then
        returndataByte o w (i - ooW.toNat)
      else mem.bytes i := by
  simp only [called, bytes_write']

/-- **The state after a `CALL` holds the fresh symbolic state over the resumed valuation**: its storage
is the oracle's after the call, which is the valuation's; no logs (there were none before the call);
and its memory the symbolic `mem'`, when its bytes are. -/
theorem stRel_calledT {ρ' : Val} {o : Oracle} {s : State} {st : SState} (hlogs : logs s = [])
    (mem : Mem) (ooW osW : Word) (seen : List Word) (input : List Memory.Byte) (tr : Word → Word)
    (hstore : ∀ k : Word, (o.storageAfter (s.world ++ [.call .call seen input s.storage tr]) k).toNat =
      ρ'.store k.toNat)
    (mem' : Nat → OByte)
    (hm : ∀ i, ((called o .call s mem ooW osW (s.world ++ [.call .call seen input s.storage tr])).memory.bytes i).toNat =
      (mem' i).eval ρ') :
    StRel ρ' (called o .call s mem ooW osW (s.world ++ [.call .call seen input s.storage tr]))
      { st with writes := [], logs := [], mem := mem' } where
  mem := hm
  store := fun k => hstore k
  world := by
    simp only [called, logs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil,
      List.map_nil]
    exact hlogs

/-- info: 'SolidCore.Refinement.Generic.stRel_calledT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms stRel_calledT

/-! ## Soundness, step 3d: the memory after a `CALL` -/

/-- The bytes a `CALL` writes when the return data is shorter than the output range, over the
resumed valuation `ρ'` (as `CallMirRun.memShort_eval`), the bytes before it given over `ρ'`. -/
theorem memShortT_eval {ρ' : Val} {o : Oracle} {n : Nat} {s : State} {st : SState}
    (hsm : ∀ i, (s.memory.bytes i).toNat = (st.mem i).eval ρ')
    {mem : Mem} (hmem : mem.bytes = s.memory.bytes) {ooW osW : Word} {w : List Event} {a : CAns}
    (hA : AnsAt o n ρ' w a) (hshort : a.data.length < osW.toNat) (i : Nat) :
    ((called o .call s mem ooW osW w).memory.bytes i).toNat =
      (memShort st.mem n ooW.toNat osW.toNat i).eval ρ' := by
  have hsize : (returndataSize o w).toNat = a.data.length := by
    have := hA.size [] rfl; simpa using this
  rw [called_bytes_call, hsize, Nat.min_eq_right (Nat.le_of_lt hshort), hmem]
  unfold memShort
  have hosl := osW.isLt
  by_cases hr : ooW.toNat ≤ i ∧ i < ooW.toNat + osW.toNat
  · rw [if_pos hr, byteOf31_eval, sel_eval, lt_eval, hA.arg_size]
    have hj1 : (WExpr.lit (i - ooW.toNat + 1)).eval ρ' = i - ooW.toNat + 1 := by
      show (i - ooW.toNat + 1) % wordSize = _
      exact Nat.mod_eq_of_lt (show _ < 2 ^ 256 by omega)
    rw [hj1]
    by_cases hj : i - ooW.toNat < a.data.length
    · have hi : ooW.toNat ≤ i ∧ i < ooW.toNat + a.data.length := by omega
      have hn : ¬ a.data.length < i - ooW.toNat + 1 := by omega
      rw [if_pos hi, if_neg hn, Nat.zero_mod, if_pos rfl, hA.retByte_eval hj,
        Nat.mod_eq_of_lt (hA.data_lt hj)]
      have := hA.byte [] rfl (i - ooW.toNat) hj
      simpa using this
    · have hi : ¬ (ooW.toNat ≤ i ∧ i < ooW.toNat + a.data.length) := by omega
      have hn : a.data.length < i - ooW.toNat + 1 := by omega
      rw [if_neg hi, if_pos hn, Nat.one_mod_eq_one.mpr (by decide), if_neg (by decide), OByte.word_eval,
        ← hsm i]
      exact (Nat.mod_eq_of_lt (s.memory.bytes i).isLt).symm
  · have hi : ¬ (ooW.toNat ≤ i ∧ i < ooW.toNat + a.data.length) := by omega
    rw [if_neg hi, if_neg hr]
    exact hsm i

/-- The bytes a `CALL` writes when the return data fills the output range (as
`CallMirRun.memLong_eval`). -/
theorem memLongT_eval {ρ' : Val} {o : Oracle} {n : Nat} {s : State} {st : SState}
    (hsm : ∀ i, (s.memory.bytes i).toNat = (st.mem i).eval ρ')
    {mem : Mem} (hmem : mem.bytes = s.memory.bytes) {ooW osW : Word} {w : List Event} {a : CAns}
    (hA : AnsAt o n ρ' w a) (hlong : osW.toNat ≤ a.data.length) (i : Nat) :
    ((called o .call s mem ooW osW w).memory.bytes i).toNat =
      (memLong st.mem n ooW.toNat osW.toNat i).eval ρ' := by
  have hsize : (returndataSize o w).toNat = a.data.length := by
    have := hA.size [] rfl; simpa using this
  rw [called_bytes_call, hsize, Nat.min_eq_left hlong, hmem]
  unfold memLong
  by_cases hr : ooW.toNat ≤ i ∧ i < ooW.toNat + osW.toNat
  · rw [if_pos hr, if_pos hr]
    have hj : i - ooW.toNat < a.data.length := by omega
    show _ = (WExpr.arg (n + 1 + (i - ooW.toNat) / 32)).eval ρ' / 256 ^ (31 - (i - ooW.toNat) % 32) % 256
    rw [hA.argWord hj, hA.word hj]
    have := hA.byte [] rfl (i - ooW.toNat) hj
    simpa using this
  · rw [if_neg hr, if_neg hr]
    exact hsm i

/-! ## Soundness, step 3e: the call's facts without its storage -/

/-- **What the call gives the run, whatever the storage**: `CallFactsAt` without `store`, which the
resumed valuation does not keep (a failed run's storage is the call's, by rollback). The effects use
only these. -/
structure TFacts (cv : SV) (sel n : Nat) (ρ : Val) (call : Call) : Prop where
  value : SV.Rel ρ call (BitVec.ofNat 256 call.callvalue) cv
  size : call.calldata.size = 4 + 32 * n
  args : ∀ i, i < n → 4 + 32 * i < wordSize →
    (calldataWord call (BitVec.ofNat 256 (4 + 32 * i))).toNat = (WExpr.arg i).eval ρ
  selector : Evm.shr 224 (calldataWord call 0) = BitVec.ofNat 256 sel
  ok : ρ.Ok

theorem TFacts.of {cv : SV} {sel n : Nat} {ρ : Val} {call : Call} (hc : CallFactsAt cv sel n ρ call) :
    TFacts cv sel n ρ call := ⟨hc.value, hc.size, hc.args, hc.selector, hc.ok⟩

/-- **The call's facts hold after a call** that keeps at least the parameters, when the call's value
does not read the valuation's storage or a dropped argument, and the resumed storage reads words. -/
theorem TFacts.resumed {cv : SV} {sel n : Nat} {ρ : Val} {call : Call} (hc : TFacts cv sel n ρ call)
    {m : Nat} (hm : n ≤ m) (a : TAns) (hok : (ρ.resumed m a).Ok)
    (hcv : SV.Rel (ρ.resumed m a) call (BitVec.ofNat 256 call.callvalue) cv) :
    TFacts cv sel n (ρ.resumed m a) call where
  value := hcv
  size := hc.size
  args := fun i hi hw => by
    rw [hc.args i hi hw]
    simp only [WExpr.eval, resumed_arg ρ m a (show i < m by omega)]
  selector := hc.selector
  ok := hok

theorem calldataArg_soundT {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : TFacts cv sel n ρ call)
    {ow : Word} {off : Nat} (how : ow.toNat = off % wordSize) {v : SV}
    (h : calldataArg n (off % wordSize) = some v) : SV.Rel ρ call (calldataWord call ow) v := by
  unfold calldataArg at h
  split at h
  · rename_i h0
    simp only [Option.some.injEq] at h
    subst h
    have : ow = 0 := BitVec.eq_of_toNat_eq (by rw [how, h0]; rfl)
    subst this
    rfl
  · split at h
    · rename_i h0 hi
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨h4, hm, hlt⟩ := hi
      have hoff : off % wordSize = 4 + 32 * ((off % wordSize - 4) / 32) := by omega
      have : ow = BitVec.ofNat 256 (4 + 32 * ((off % wordSize - 4) / 32)) := by
        apply BitVec.eq_of_toNat_eq
        rw [how, BitVec.toNat_ofNat, ← hoff, Nat.mod_mod]
      rw [this]
      exact hc.args _ hlt (by rw [← hoff]; exact Nat.mod_lt _ (by decide))
    · simp at h



theorem symEffect_soundT {ev : EnvFlags} {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : TFacts cv sel n ρ call) {o : Oracle} (henv : EnvAsk ev o ρ)
    {eff : Effect} {args : List Word} {sargs : List SV} {s : State} {st st' : SState}
    {res : Option SV} (h : symEffect ev cv n eff sargs st = some (res, st'))
    (hr : ArgsRel ρ call args sargs) (hs : StRel ρ s st) :
    ∃ res' s', eff.apply o call args s = some (res', s') ∧ OptRel ρ call res' res ∧ StRel ρ s' st' := by
  unfold symEffect at h
  split at h
  · -- calldatasize
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    match args, hr with
    | [], _ =>
      refine ⟨_, _, rfl, ?_, hs⟩
      simp [OptRel, SV.Rel, WExpr.eval, hc.size]
  · -- callvalue
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    match args, hr with
    | [], _ =>
      refine ⟨_, _, rfl, ?_, hs⟩
      exact hc.value
  · -- calldataload
    rename_i off
    obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    match args, hr with
    | [ow], ⟨how, _⟩ =>
      exact ⟨_, _, rfl, calldataArg_soundT hc (toNat_of_rel how) hv, hs⟩
  · -- sload
    rename_i k
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    match args, hr with
    | [kw], ⟨hk, _⟩ =>
      refine ⟨_, _, rfl, ?_, hs⟩
      simp only [OptRel, SV.Rel] at hk ⊢
      rw [hs.store kw, hk, Writes.eval_read hc.ok]
  · -- sstore
    rename_i k e
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    match args, hr with
    | [kw, vw], ⟨hk, hv, _⟩ =>
      refine ⟨_, _, rfl, trivial, ?_⟩
      simp only [SV.Rel] at hk hv
      exact { mem := hs.mem, world := hs.world
              store := fun q => by
                simp only [update, Writes.store_set, Nat.mod_eq_of_lt q.isLt, ← hk]
                by_cases hq : q = kw
                · subst hq; simp [hv]
                · have : ¬ kw.toNat = q.toNat := fun h' => hq (BitVec.eq_of_toNat_eq h'.symm)
                  simp only [hq, this, ite_false]; exact hs.store q }
  · -- mstore
    rename_i off e
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    match args, hr with
    | [ow, vw], ⟨ho, hv, _⟩ =>
      refine ⟨_, _, rfl, trivial, ?_⟩
      have hon := toNat_of_rel ho
      exact { store := hs.store, world := hs.world
              mem := fun i => by
                simp only [Mem.store, bytes_expand, storeBytes, hon]
                by_cases hi : off % wordSize ≤ i ∧ i < off % wordSize + 32
                · simp only [hi, and_self, ite_true, OByte.eval, byte_toNat]
                  simp only [SV.Rel] at hv
                  rw [hv]
                · simp only [hi, ite_false]
                  exact hs.mem i }
  · -- mload
    rename_i off
    split at h
    · rename_i e he
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      match args, hr with
      | [ow], ⟨ho, _⟩ =>
        refine ⟨_, _, rfl, ?_, hs.expand _ _⟩
        have hon := toNat_of_rel ho
        have hl : s.memory.load ow.toNat = BitVec.ofNat 256 (e.eval ρ) := by
          rw [hon]
          exact load_of_bytes s.memory _ _ fun i hi => by
            rw [memWord_bytes hs.mem he i hi, ofNat_byte _ _ (e.eval_lt ρ)]
        simp only [OptRel, SV.Rel, hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (e.eval_lt ρ)]
    · simp at h
  · -- caller
    split at h
    · rename_i hev
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      match args, hr with
      | [], _ =>
        refine ⟨_, _, rfl, ?_, hs⟩
        simp only [OptRel, SV.Rel]
        exact henv.caller hev
    · simp at h
  · -- keccak256
    rename_i off size
    split at h
    · rename_i hcond
      obtain ⟨hev, h64⟩ := hcond
      split at h
      · rename_i a b ha hb
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        match args, hr with
        | [ow, sw], ⟨ho, hsz, _⟩ =>
          refine ⟨_, _, rfl, ?_, hs.expand _ _⟩
          have hread : (s.memory.expand ow.toNat sw.toNat).read ow.toNat sw.toNat =
              wordBytes (a.eval ρ) ++ wordBytes (b.eval ρ) := by
            unfold Mem.read
            rw [bytes_expand, toNat_of_rel hsz, h64, toNat_of_rel ho]
            exact read_two_words (memWord_bytes hs.mem ha) (memWord_bytes hs.mem hb)
          simp only [OptRel, SV.Rel, WExpr.eval]
          rw [hread, henv.hash hev _ _ (a.eval_lt ρ) (b.eval_lt ρ)]
      · simp at h
    · simp at h
  · -- log
    rename_i k off size topics
    split at h
    · rename_i hlen
      split at h
      · rename_i ts hts
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        match args, hr with
        | ow :: sw :: mts, ⟨ho, hsz, hts'⟩ =>
          obtain ⟨hl, hmap⟩ := svWords_sound hts hts'
          have happ : Effect.apply o call (.log k) (ow :: sw :: mts) s =
              some (none, ⟨s.memory.expand ow.toNat sw.toNat, s.storage, s.transient,
                s.world ++ [.log mts ((s.memory.expand ow.toNat sw.toNat).read ow.toNat sw.toNat)]⟩) := by
            simp only [Effect.apply, hl, hlen, ite_true]
          refine ⟨_, _, happ, trivial, ?_⟩
          exact { mem := fun i => by simp only [bytes_expand]; exact hs.mem i
                  store := hs.store
                  world := by
                    rw [logs_append_log, hs.world, List.map_append, List.map_cons, List.map_nil,
                      read_eq hs _ (bytes_expand _ _ _), toNat_of_rel ho, toNat_of_rel hsz, hmap]
                    rfl }
      · simp at h
    · simp at h
  · simp at h



/-! ## Blocks -/


/-- info: 'SolidCore.Refinement.Generic.symEffect_soundT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symEffect_soundT

/-! ## Soundness, step 3e: the trace run's effects -/

theorem symEffectPre_soundT {ev : EnvFlags} {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : TFacts cv sel n ρ call) {o : Oracle} (henv : EnvAsk ev o ρ)
    {eff : Effect} {args : List Word} {cargs : List CV} {s : State} {st st' : SState}
    {res : Option CV} (h : symEffectPre ev cv n eff cargs st = some (res, st'))
    (hr : CArgsRel ρ call args cargs) (hs : PreRel ρ s st) :
    ∃ res' s', eff.apply o call args s = some (res', s') ∧ COptRel ρ call res' res ∧ PreRel ρ s' st' := by
  unfold symEffectPre at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    match args, hr with
    | [], _ =>
      refine ⟨_, _, rfl, trivial, ?_⟩
      refine ⟨⟨hs.st.mem, hs.st.store, ?_⟩, ?_, hs.transient⟩
      · simp only [logs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil]
        exact hs.st.world
      · simp only [machineCalls_append, hs.calls]
        rfl
  all_goals try simp at h
  split at h
  · rename_i sargs hsargs
    split at h
    · rename_i r0 st0 hsym
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨res', s', h1, h2, h3⟩ := symEffect_soundT hc henv hsym (cvSVs_sound hsargs hr) hs.st
      obtain ⟨⟨evs, hw, hcalls⟩, htr⟩ := plain_apply (symEffect_plain hsym) h1
      refine ⟨res', s', h1, copt_of_opt h2, h3, ?_, by rw [htr, hs.transient]⟩
      rw [hw, machineCalls_append, hs.calls, hcalls]
      rfl
    · simp at h
  · simp at h

theorem symEffectPost_soundT {ev : EnvFlags} {cv : SV} {sel np n : Nat} {ρ : Val} {call : Call}
    (hc : TFacts cv sel np ρ call) {o : Oracle} (henv : EnvAsk ev o ρ) {w0 : List Event} {a : CAns}
    {eff : Effect} {args : List Word} {cargs : List CV} {s : State} {st st' : SState}
    {rdc rdc' : Option Nat} {res : Option CV} (h : symEffectPostT ev cv np n eff cargs st rdc = some (res, st', rdc'))
    (hr : CArgsRel ρ call args cargs) (hs : PostRel ρ o n w0 a s st rdc) :
    ∃ res' s', eff.apply o call args s = some (res', s') ∧ COptRel ρ call res' res ∧
      PostRel ρ o n w0 a s' st' rdc' := by
  have hA := hs.ans
  unfold symEffectPostT at h
  split at h
  · -- returndatasize
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    match args, hr with
    | [], _ =>
      refine ⟨_, _, rfl, ?_, hs⟩
      obtain ⟨rest, hw, hcalls⟩ := hs.world
      simp only [COptRel, CV.Rel, SV.Rel, hA.arg_size]
      rw [hw]
      exact hA.size rest hcalls
  · simp at h
  · -- returndatacopy
    rename_i d i
    split at h
    · rename_i hi
      obtain ⟨rfl, rfl⟩ := hi
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      match args, hr with
      | [dw, ow, sw], ⟨hd, ho, hsz, _⟩ =>
        simp only [CV.Rel, SV.Rel] at hd ho hsz
        rw [hA.arg_size] at hsz
        simp only [WExpr.eval, Nat.zero_mod] at hd ho
        obtain ⟨rest, hw, hcalls⟩ := hs.world
        have hsize : (returndataSize o s.world).toNat = a.data.length := by rw [hw]; exact hA.size rest hcalls
        refine ⟨none, { s with memory := s.memory.write dw.toNat sw.toNat (fun j => returndataByte o s.world (ow.toNat + j)) },
          ?_, trivial, hA, ⟨rest, hw, hcalls⟩, ?_⟩
        · simp only [Effect.apply, hsize, ho, hsz, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
        · intro j hj
          simp only [bytes_write', hd, ho, hsz, Nat.zero_add]
          have hd' : d % wordSize ≤ d % wordSize + j ∧ d % wordSize + j < d % wordSize + a.data.length := by omega
          simp only [hd', and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [hw]
          exact hA.byte rest hcalls j hj
    · simp at h
  · simp at h
  · simp at h
  · simp at h
  · -- the call-free run's effects
    split at h
    · simp at h
    · split at h
      · rename_i sargs hsargs
        split at h
        · rename_i r0 st0 hsym
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨-, hst, rest, hw, hcalls⟩ := hs
          obtain ⟨res', s', h1, h2, h3⟩ := symEffect_soundT hc henv hsym (cvSVs_sound hsargs hr) hst
          obtain ⟨⟨evs, hw', hcalls'⟩, -⟩ := plain_apply (symEffect_plain hsym) h1
          refine ⟨res', s', h1, copt_of_opt h2, hA, h3, rest ++ evs, ?_, ?_⟩
          · rw [hw', hw, List.append_assoc]
          · rw [machineCalls_append, hcalls, hcalls']; rfl
        · simp at h
      · simp at h


/-- A gas read after a call keeps the phase relation: the world gains a read, no call. -/
theorem gasPost_sound {ρ : Val} {call : Call} {o : Oracle} {n : Nat} {w0 : List Event} {a : CAns}
    {s : State} {st : SState} {rdc : Option Nat} (hs : PostRel ρ o n w0 a s st rdc) :
    ∃ res' s', Effect.gas.apply o call [] s = some (res', s') ∧ COptRel ρ call res' (some .gas) ∧
      PostRel ρ o n w0 a s' st rdc := by
  refine ⟨_, _, rfl, trivial, ?_⟩
  cases rdc with
  | none =>
    obtain ⟨hA, hst, rest, hw, hcalls⟩ := hs
    refine ⟨hA, ⟨hst.mem, hst.store, ?_⟩, rest ++ [.read "gas"], ?_, ?_⟩
    · simp only [logs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil]
      exact hst.world
    · simp only [hw, List.append_assoc]
    · simp only [machineCalls_append, hcalls]; rfl
  | some d =>
    obtain ⟨hA, ⟨rest, hw, hcalls⟩, hb⟩ := hs
    refine ⟨hA, ⟨rest ++ [.read "gas"], ?_, ?_⟩, hb⟩
    · simp only [hw, List.append_assoc]
    · simp only [machineCalls_append, hcalls]; rfl

/-- **The trace run's effects are sound** in the phase relation, with `nr` the current call's
kept-argument count and the call-free effects reading `np` argument words. -/
theorem symEffectT_sound {ev : EnvFlags} {cv : SV} {sel np nr : Nat} {ρ : Val} {call : Call}
    (hc : TFacts cv sel np ρ call) {o : Oracle} (henv : EnvAsk ev o ρ) {w0 : List Event} {a : CAns}
    {eff : Effect} {args : List Word} {cargs : List CV} {s : State} {st st' : SState}
    {ph ph' : Phase} {res : Option CV} (h : symEffectT ev cv np nr eff cargs st ph = some (res, st', ph'))
    (hr : CArgsRel ρ call args cargs) (hs : PhRel ρ o nr w0 a s st ph) :
    ∃ res' s', eff.apply o call args s = some (res', s') ∧ COptRel ρ call res' res ∧
      PhRel ρ o nr w0 a s' st' ph' := by
  cases ph with
  | pre =>
    simp only [symEffectT] at h
    split at h
    · rename_i r0 st0 h0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact symEffectPre_soundT hc henv h0 hr hs
    · simp at h
  | post rdc =>
    simp only [symEffectT] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      match args, hr with
      | [], _ => exact gasPost_sound hs
    · split at h
      · rename_i r0 st0 rdc0 h0
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact symEffectPost_soundT hc henv h0 hr hs
      · simp at h

/-- info: 'SolidCore.Refinement.Generic.symEffectT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symEffectT_sound

/-! ## Soundness, step 3e: the memory flag through instructions -/

theorem cvSVs_map : ∀ {cargs : List CV} {sargs : List SV}, cvSVs cargs = some sargs → cargs = sargs.map CV.v
  | [], sargs, h => by simp only [cvSVs, Option.some.injEq] at h; subst h; rfl
  | x :: xs, sargs, h => by
    simp only [cvSVs] at h
    split at h
    · rename_i a r ha hr
      simp only [Option.some.injEq] at h
      subst h
      cases x with
      | v y => simp only [CV.sv, Option.some.injEq] at ha; subst ha; rw [cvSVs_map hr]; rfl
      | gas => simp [CV.sv] at ha
    · simp at h

/-- A call-free effect through `cvSVs` keeps memory clean when it is memory-clean. -/
theorem memClean_cv {ev : EnvFlags} {cv : SV} {n na : Nat} {eff : Effect} {cargs : List CV} {sargs : List SV}
    {st st' : SState} {r : Option SV} (hs : cvSVs cargs = some sargs)
    (h : symEffect ev cv n eff sargs st = some (r, st')) (hok : memOk na eff cargs = true)
    (hc : MemClean na st.mem) : MemClean na st'.mem := by
  rw [cvSVs_map hs] at hok
  exact memClean_symEffect h hok hc

/-- **The trace run's effects keep memory clean** when they are memory-clean (`memOk`): only the
call-free run's effects change the symbolic memory. -/
theorem symEffectT_clean {ev : EnvFlags} {cv : SV} {np nr na : Nat} {eff : Effect} {cargs : List CV}
    {st st' : SState} {ph ph' : Phase} {res : Option CV}
    (h : symEffectT ev cv np nr eff cargs st ph = some (res, st', ph')) (hok : memOk na eff cargs = true)
    (hc : MemClean na st.mem) : MemClean na st'.mem := by
  cases ph with
  | pre =>
    simp only [symEffectT] at h
    split at h
    · rename_i r0 st0 h0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      unfold symEffectPre at h0
      split at h0
      · simp only [Option.some.injEq, Prod.mk.injEq] at h0; obtain ⟨-, rfl⟩ := h0; exact hc
      all_goals try simp at h0
      split at h0
      · rename_i sargs hsargs
        split at h0
        · rename_i r1 st1 hsym
          simp only [Option.some.injEq, Prod.mk.injEq] at h0
          obtain ⟨-, rfl⟩ := h0
          exact memClean_cv hsargs hsym hok hc
        · simp at h0
      · simp at h0
    · simp at h
  | post rdc =>
    simp only [symEffectT] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact hc
    · split at h
      · rename_i r0 st0 rdc0 h0
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        unfold symEffectPostT at h0
        split at h0
        · simp only [Option.some.injEq, Prod.mk.injEq] at h0; obtain ⟨-, rfl, -⟩ := h0; exact hc
        · simp at h0
        · split at h0
          · simp only [Option.some.injEq, Prod.mk.injEq] at h0; obtain ⟨-, rfl, -⟩ := h0; exact hc
          · simp at h0
        · simp at h0
        · simp at h0
        · simp at h0
        · split at h0
          · simp at h0
          · split at h0
            · rename_i sargs hsargs
              split at h0
              · rename_i r1 st1 hsym
                simp only [Option.some.injEq, Prod.mk.injEq] at h0
                obtain ⟨-, rfl, -⟩ := h0
                exact memClean_cv hsargs hsym hok hc
              · simp at h0
            · simp at h0
      · simp at h

/-- **The memory flag through instructions**: if memory was clean when the flag was set, it is clean
when the flag still is. -/
theorem symInstsT_clean {ev : EnvFlags} {cv : SV} {sel np nr na : Nat} {K : Facts} :
    ∀ (insts : List Inst) (env env' : CEnv) (st st' : SState) (ph ph' : Phase) (cl cl' : Bool),
      symInstsT ev cv sel np nr na K insts env st ph cl = some (env', st', ph', cl') →
      (cl = true → MemClean na st.mem) → cl' = true → MemClean na st'.mem
  | [], env, env', st, st', ph, ph', cl, cl', h, hc, hcl => by
    simp only [symInstsT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -, rfl⟩ := h
    exact hc hcl
  | .effect dst eff args :: rest, env, env', st, st', ph, ph', cl, cl', h, hc, hcl => by
    simp only [symInstsT] at h
    split at h
    · rename_i res st1 ph1 he
      refine symInstsT_clean rest _ env' st1 st' ph1 ph' _ cl' h ?_ hcl
      intro h1
      simp only [Bool.and_eq_true] at h1
      exact symEffectT_clean he h1.2 (hc h1.1)
    · simp at h
  | .pure dst op args :: rest, env, env', st, st', ph, ph', cl, cl', h, hc, hcl => by
    simp only [symInstsT] at h
    split at h
    · split at h
      · exact symInstsT_clean rest _ env' st st' ph ph' cl cl' h hc hcl
      · simp at h
    · simp at h
  | .ne dst a b :: rest, env, env', st, st', ph, ph', cl, cl', h, hc, hcl => by
    simp only [symInstsT] at h
    split at h
    · exact symInstsT_clean rest _ env' st st' ph ph' cl cl' h hc hcl
    · split at h
      · exact symInstsT_clean rest _ env' st st' ph ph' cl cl' h hc hcl
      · simp at h
    · split at h
      · exact symInstsT_clean rest _ env' st st' ph ph' cl cl' h hc hcl
      · simp at h
    · simp at h
  | .assume negated op args :: rest, env, env', st, st', ph, ph', cl, cl', h, hc, hcl => by
    simp only [symInstsT] at h
    repeat' split at h
    all_goals first
      | exact symInstsT_clean rest _ env' st st' ph ph' cl cl' h hc hcl
      | simp at h
  | .word dst a :: rest, env, env', st, st', ph, ph', cl, cl', h, hc, hcl => by
    simp only [symInstsT] at h
    split at h
    · exact symInstsT_clean rest _ env' st st' ph ph' cl cl' h hc hcl
    · simp at h
  | .heapFloor dst floor :: rest, env, env', st, st', ph, ph', cl, cl', h, hc, hcl => by
    simp only [symInstsT] at h
    exact symInstsT_clean rest _ env' st st' ph ph' cl cl' h hc hcl
  | .call .. :: _, _, _, _, _, _, _, _, _, h, _, _ => by simp [symInstsT] at h

/-! ## Soundness, step 3d': the phase through instructions -/

/-- Whether a phase is before the first call. -/
def Phase.isPre : Phase → Bool
  | .pre => true
  | .post _ => false

/-- An effect stays on its side of the first call. -/
theorem symEffectT_phase {ev : EnvFlags} {cv : SV} {np nr : Nat} {eff : Effect} {cargs : List CV}
    {st st' : SState} {ph ph' : Phase} {res : Option CV}
    (h : symEffectT ev cv np nr eff cargs st ph = some (res, st', ph')) : ph'.isPre = ph.isPre := by
  cases ph with
  | pre =>
    simp only [symEffectT] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      rfl
    · simp at h
  | post rdc =>
    simp only [symEffectT] at h
    repeat' split at h
    all_goals first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; rfl)
      | simp at h

/-- **Instructions stay on their side of the first call.** -/
theorem symInstsT_phase {ev : EnvFlags} {cv : SV} {sel np nr na : Nat} {K : Facts} :
    ∀ (insts : List Inst) (env env' : CEnv) (st st' : SState) (ph ph' : Phase) (cl cl' : Bool),
      symInstsT ev cv sel np nr na K insts env st ph cl = some (env', st', ph', cl') → ph'.isPre = ph.isPre
  | [], env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, -⟩ := h
    rfl
  | .effect dst eff args :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    split at h
    · rename_i res st1 ph1 he
      exact (symInstsT_phase rest _ env' st1 st' ph1 ph' _ cl' h).trans (symEffectT_phase he)
    · simp at h
  | .pure dst op args :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    repeat' split at h
    all_goals first
      | exact symInstsT_phase rest _ env' st st' ph ph' cl cl' h
      | simp at h
  | .ne dst a b :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    repeat' split at h
    all_goals first
      | exact symInstsT_phase rest _ env' st st' ph ph' cl cl' h
      | simp at h
  | .assume negated op args :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    repeat' split at h
    all_goals first
      | exact symInstsT_phase rest _ env' st st' ph ph' cl cl' h
      | simp at h
  | .word dst a :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    repeat' split at h
    all_goals first
      | exact symInstsT_phase rest _ env' st st' ph ph' cl cl' h
      | simp at h
  | .heapFloor dst floor :: rest, env, env', st, st', ph, ph', cl, cl', h => by
    simp only [symInstsT] at h
    exact symInstsT_phase rest _ env' st st' ph ph' cl cl' h
  | .call .. :: _, _, _, _, _, _, _, _, _, h => by simp [symInstsT] at h

/-! ## Soundness, step 3e: instructions -/

theorem symPure_soundT {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : TFacts cv sel n ρ call)
    {op : EVM.Op} {args : List Word} {sargs : List SV} {sv : SV}
    (h : symPure sel op sargs = some sv) (hr : ArgsRel ρ call args sargs) :
    ∃ v, evalPure op args = some v ∧ SV.Rel ρ call v sv := by
  unfold symPure at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    match args, hr with
    | [a, c], ⟨ha, hc0, _⟩ =>
      rw [eq_ofNat_of_rel ha]
      simp only [SV.Rel] at hc0
      subst hc0
      refine ⟨Evm.shr 224 (calldataWord call 0), rfl, ?_⟩
      simp only [SV.Rel, hc.selector, WExpr.eval, BitVec.toNat_ofNat]
  · simp only [Option.some.injEq] at h
    subst h
    match args, hr with
    | [x], ⟨hx, _⟩ =>
      obtain ⟨h1, h2⟩ := evalPure_iszero x
      refine ⟨_, h1, ?_⟩
      simp only [SV.Rel] at hx ⊢
      rw [eval_mkUn, h2]
      simp only [WExpr.eval, hx]
  · simp only [Option.some.injEq] at h
    subst h
    match args, hr with
    | [x], ⟨hx, _⟩ =>
      obtain ⟨h1, h2⟩ := evalPure_not x
      refine ⟨_, h1, ?_⟩
      simp only [SV.Rel] at hx ⊢
      rw [eval_mkUn, h2]
      simp only [WExpr.eval, hx]
  · -- signextend by a constant byte index below 31
    split at h
    · rename_i k x hk
      simp only [Option.some.injEq] at h
      subst h
      match args, hr with
      | [a, y], ⟨ha, hy, _⟩ =>
        refine ⟨Evm.signextend a y, rfl, ?_⟩
        rw [eq_ofNat_of_rel ha]
        simp only [SV.Rel] at hy ⊢
        rw [signextend_lit k hk, eval_sextW ρ (by omega) x, hy]
    · simp at h
  · -- exp of a constant power of two
    split at h
    · rename_i b k hb
      simp only [Option.some.injEq] at h
      subst h
      match args, hr with
      | [a, y], ⟨ha, hy, _⟩ =>
        refine ⟨SolarTV.Word.power a y.toNat, rfl, ?_⟩
        rw [eq_ofNat_of_rel ha]
        simp only [SV.Rel] at hy ⊢
        rw [power_toNat, eval_powTwoW ρ ⟨hb.1, hb.2.1⟩ k, ← hy, BitVec.toNat_ofNat,
          show (2 : Nat) ^ 256 = wordSize from rfl, hb.2.2]
    · simp at h
  · -- slt a 0
    split at h
    · rename_i a z hz
      simp only [Option.some.injEq] at h
      subst h
      match args, hr with
      | [x, y], ⟨hx, hy, _⟩ =>
        refine ⟨Evm.slt x y, rfl, ?_⟩
        have hy0 : y = 0 := by
          apply BitVec.eq_of_toNat_eq
          simp only [SV.Rel, WExpr.eval] at hy
          simpa [hz] using hy
        subst hy0
        simp only [SV.Rel] at hx ⊢
        rw [slt_zero_toNat, eval_sneg, hx]
    · -- slt of two constants
      unfold sltLit at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        match args, hr with
        | [x, y], ⟨hx, hy, _⟩ =>
          rw [eq_ofNat_of_rel hx, eq_ofNat_of_rel hy]
          refine ⟨_, rfl, ?_⟩
          simp only [SV.Rel, WExpr.eval]
          exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
      · simp at h
  · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    match args, hr with
    | [x, y], ⟨hx, hy, _⟩ =>
      obtain ⟨w, hw, hwv⟩ := evalPure_bin ho x y
      refine ⟨w, hw, ?_⟩
      simp only [SV.Rel] at hx hy ⊢
      rw [eval_mkBin, hwv]
      simp only [WExpr.eval, hx, hy]
  · -- iszero of a value other than 0
    simp only [Option.some.injEq] at h
    subst h
    match args, hr with
    | [x], ⟨hx, _⟩ =>
      obtain ⟨h1, h2⟩ := evalPure_iszero x
      refine ⟨_, h1, ?_⟩
      simp only [SV.Rel, WExpr.eval]
      rw [h2]
      simp [UnOp.eval, rel_paid hx]
  · -- eq of a value other than 0 and 0
    split at h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      match args, hr with
      | [x, y], ⟨hx, hy, _⟩ =>
        obtain ⟨w, hw, hwv⟩ := evalPure_bin (op := .eq) (o := .eq) rfl x y
        refine ⟨w, hw, ?_⟩
        simp only [SV.Rel, WExpr.eval, hz] at hy ⊢
        rw [hwv]
        simp [BinOp.eval, hy, rel_paid hx]
    · simp at h
  · -- eq of 0 and a value other than 0
    split at h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      match args, hr with
      | [x, y], ⟨hx, hy, _⟩ =>
        obtain ⟨w, hw, hwv⟩ := evalPure_bin (op := .eq) (o := .eq) rfl x y
        refine ⟨w, hw, ?_⟩
        simp only [SV.Rel, WExpr.eval, hz] at hx ⊢
        rw [hwv]
        simp [BinOp.eval, hx, Ne.symm (rel_paid hy)]
    · simp at h
  · -- or of a value other than 0 and a word
    simp only [Option.some.injEq] at h
    subst h
    match args, hr with
    | [x, y], ⟨hx, _, _⟩ =>
      obtain ⟨w, hw, hwv⟩ := evalPure_bin (op := .or) (o := .or) rfl x y
      exact ⟨w, hw, or_paid (rel_paid hx) hwv (x.isLt) (y.isLt)⟩
  · -- or of a word and a value other than 0
    simp only [Option.some.injEq] at h
    subst h
    match args, hr with
    | [x, y], ⟨_, hy, _⟩ =>
      obtain ⟨w, hw, hwv⟩ := evalPure_bin (op := .or) (o := .or) rfl x y
      refine ⟨w, hw, ?_⟩
      have hor : w.toNat = BinOp.eval .or y.toNat x.toNat % wordSize := by
        rw [hwv]; simp only [BinOp.eval, Nat.or_comm]
      exact or_paid (rel_paid hy) hor (y.isLt) (x.isLt)
  · simp at h



theorem symInstsT_sound {ev : EnvFlags} {cv : SV} {sel np nr na : Nat} {ρ : Val} {call : Call}
    (hc : TFacts cv sel np ρ call) {o : Oracle} (henv : EnvAsk ev o ρ) {K : Facts}
    (hK : K.Hold ρ) {w0 : List Event} {a : CAns} : ∀ (insts : List Inst) (cenv cenv' : CEnv)
      (st st' : SState) (ph ph' : Phase) (cl cl' : Bool),
      symInstsT ev cv sel np nr na K insts cenv st ph cl = some (cenv', st', ph', cl') → ∀ env s,
      CEnvRel ρ call env cenv → PhRel ρ o nr w0 a s st ph → ∃ env' s',
        execInsts o call insts env s = some (env', s') ∧ CEnvRel ρ call env' cenv' ∧
          PhRel ρ o nr w0 a s' st' ph'
  | [], cenv, cenv', st, st', ph, ph', cl, cl', h, env, s, he, hs => by
    simp only [symInstsT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    exact ⟨env, s, rfl, he, hs⟩
  | .pure dst op args :: rest, cenv, cenv', st, st', ph, ph', cl, cl', h, env, s, he, hs => by
    simp only [symInstsT] at h
    split at h
    · rename_i sargs hsargs
      split at h
      · rename_i v hv
        obtain ⟨w, hw, hwv⟩ := symPure_soundT hc hv (cvSVs_sound hsargs (crel_args he args))
        obtain ⟨env', s', h1, h2, h3⟩ := symInstsT_sound hc henv hK rest _ _ _ _ _ _ _ _ h _ s
          (he.set (s := .v v) hwv dst) hs
        exact ⟨env', s', by simp only [execInsts, hw]; exact h1, h2, h3⟩
      · simp at h
    · simp at h
  | .effect dst eff args :: rest, cenv, cenv', st, st', ph, ph', cl, cl', h, env, s, he, hs => by
    simp only [symInstsT] at h
    split at h
    · rename_i res st1 ph1 hv
      obtain ⟨res', s1, h1, hr1, hs1⟩ := symEffectT_sound hc henv hv (crel_args he args) hs
      have key : ∀ (env1 : Env) (cenv1 : CEnv) (cl1 : Bool), CEnvRel ρ call env1 cenv1 →
          symInstsT ev cv sel np nr na K rest cenv1 st1 ph1 cl1 = some (cenv', st', ph', cl') → ∃ env' s',
            execInsts o call rest env1 s1 = some (env', s') ∧ CEnvRel ρ call env' cenv' ∧
              PhRel ρ o nr w0 a s' st' ph' :=
        fun env1 cenv1 cl1 he1 h' => symInstsT_sound hc henv hK rest _ _ _ _ _ _ _ _ h' _ s1 he1 hs1
      simp only [execInsts, h1]
      cases dst <;> cases res' <;> cases res <;> simp only [COptRel] at hr1 <;> dsimp only at h ⊢
      all_goals first
        | exact key _ _ _ he h
        | exact key _ _ _ (he.set hr1 _) h
    · simp at h
  | .ne dst a' b :: rest, cenv, cenv', st, st', ph, ph', cl, cl', h, env, s, he, hs => by
    simp only [symInstsT] at h
    have ha := crel_operand he a'
    have hb := crel_operand he b
    obtain ⟨sv, hv, h⟩ : ∃ sv, CV.Rel ρ call (Evm.ne (a'.eval env) (b.eval env)) sv ∧
        symInstsT ev cv sel np nr na K rest (cenv.set dst sv) st ph cl = some (cenv', st', ph', cl') := by
      split at h
      · rename_i x y hx hy
        rw [hx] at ha
        rw [hy] at hb
        refine ⟨_, ?_, h⟩
        simp only [CV.Rel, SV.Rel] at ha hb ⊢
        rw [eval_mkUn, ne_toNat]
        simp only [WExpr.eval, eval_mkBin, ha, hb]
      · rename_i z hx hy
        split at h
        · rename_i hz
          rw [hx] at ha
          rw [hy] at hb
          refine ⟨_, ?_, h⟩
          simp only [CV.Rel] at ha hb ⊢
          simp only [SV.Rel, WExpr.eval, hz] at hb ⊢
          rw [ne_toNat, hb]
          simp [BinOp.eval, UnOp.eval, rel_paid ha]
        · simp at h
      · rename_i z hx hy
        split at h
        · rename_i hz
          rw [hx] at ha
          rw [hy] at hb
          refine ⟨_, ?_, h⟩
          simp only [CV.Rel] at ha hb ⊢
          simp only [SV.Rel, WExpr.eval, hz] at ha ⊢
          rw [ne_toNat, ha]
          simp [BinOp.eval, UnOp.eval, Ne.symm (rel_paid hb)]
        · simp at h
      · simp at h
    obtain ⟨env', s', h1, h2, h3⟩ :=
      symInstsT_sound hc henv hK rest _ _ _ _ _ _ _ _ h _ s (he.set hv dst) hs
    exact ⟨env', s', by simp only [execInsts]; exact h1, h2, h3⟩
  | .assume negated op args :: rest, cenv, cenv', st, st', ph, ph', cl, cl', h, env, s, he, hs => by
    simp only [symInstsT] at h
    split at h
    · rename_i sargs hsargs
      split at h
      · rename_i e hv
        split at h
        · rename_i v hl
          obtain ⟨w, hw, hwv⟩ := symPure_soundT hc hv (cvSVs_sound hsargs (crel_args he args))
          have hwn : w.toNat = v % wordSize := by
            have hse := WExpr.eval_simp hK e
            rw [WExpr.decided_sound hK hl] at hse
            simp only [SV.Rel] at hwv
            rw [hwv, ← hse]
          have hz : (w = 0) ↔ (v % wordSize = 0) := by
            constructor
            · intro h0; rw [← hwn, h0]; rfl
            · intro h0; exact BitVec.eq_of_toNat_eq (by rw [hwn, h0]; rfl)
          simp only [execInsts, hw]
          by_cases h0 : v % wordSize = 0
          · have hw0 := hz.mpr h0
            simp only [h0, ite_true] at h
            simp only [hw0, ite_true]
            cases negated <;> simp only [Bool.false_eq_true, ite_false, ite_true, reduceCtorEq] at h ⊢
            exact symInstsT_sound hc henv hK rest _ _ _ _ _ _ _ _ h env s he hs
          · have hw0 : ¬ w = 0 := fun h' => h0 (hz.mp h')
            simp only [h0, ite_false] at h
            simp only [hw0, ite_false]
            cases negated <;> simp only [Bool.false_eq_true, ite_false, ite_true, reduceCtorEq] at h ⊢
            exact symInstsT_sound hc henv hK rest _ _ _ _ _ _ _ _ h env s he hs
        · simp at h
      · simp at h
    · simp at h
  | .word dst a' :: rest, cenv, cenv', st, st', ph, ph', cl, cl', h, env, s, he, hs => by
    simp only [symInstsT] at h
    split at h
    · rename_i e hx
      have ha := crel_operand he a'
      rw [hx] at ha
      obtain ⟨env', s', h1, h2, h3⟩ :=
        symInstsT_sound hc henv hK rest _ _ _ _ _ _ _ _ h _ s (he.set ha dst) hs
      exact ⟨env', s', by simp only [execInsts]; exact h1, h2, h3⟩
    · simp at h
  | .heapFloor dst floor :: rest, cenv, cenv', st, st', ph, ph', cl, cl', h, env, s, he, hs => by
    simp only [symInstsT] at h
    have hv : CV.Rel ρ call floor (.v (.w (.lit floor.toNat))) := by
      simp only [CV.Rel, SV.Rel, WExpr.eval, Nat.mod_eq_of_lt floor.isLt]
    obtain ⟨env', s', h1, h2, h3⟩ :=
      symInstsT_sound hc henv hK rest _ _ _ _ _ _ _ _ h _ s (he.set hv dst) hs
    exact ⟨env', s', by simp only [execInsts]; exact h1, h2, h3⟩
  | .low .. :: _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [symInstsT] at h
  | .select .. :: _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [symInstsT] at h
  | .call .. :: _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [symInstsT] at h
  | .alloc .. :: _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [symInstsT] at h

/-- info: 'SolidCore.Refinement.Generic.symInstsT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symInstsT_sound

/-! ## Soundness, step 3f: terminators -/

theorem storageOf_eqT {cv : SV} {sel n : Nat} {ρ : Val} {call : Call} (hc : TFacts cv sel n ρ call) {s : State}
    {st : SState} (hs : StRel ρ s st) : storageOf s = Writes.store ρ st.writes := by
  funext slot
  simp only [storageOf, hs.store, BitVec.toNat_ofNat]
  exact Writes.store_mod ρ hc.ok slot st.writes

/-- **What one step of the trace run promises**, as `CNextOk`, with the ends rolled back to the call's
storage (`ρ0`, the valuation's storage before any call) and the call a `CALL` from either phase. -/
def CNextOkT (ρ0 ρ : Val) (call : Call) (o : Oracle) (m : Module) (n : Nat) (w0 : List Event) (a : CAns)
    (pre : Bool) (x : Option ((Halt × State) ⊕ Frame)) : CNext → Prop
  | .done T => ∃ r, x = some (.inl r) ∧ observe call r.2 r.1 = (rollback ρ0 (T.eval ρ)).obs
  | .bubble => ∃ r, x = some (.inl r) ∧ observe call r.2 r.1 = (bubbleRes ρ0 a).obs
  | .go stack pos cenv st ph => ∃ ms env s, x = some (.inr (ms, pos, env, s)) ∧
      CStackRel ρ call ms stack ∧ CEnvRel ρ call env cenv ∧ PhRel ρ o n w0 a s st ph ∧ NoCreate s.world
  | .fork e stack fn b yes no cenv st ph => ∃ ms env s,
      x = some (.inr (ms, .enter fn b (if e.eval ρ = 0 then no else yes), env, s)) ∧
      CStackRel ρ call ms stack ∧ CEnvRel ρ call env cenv ∧ PhRel ρ o n w0 a s st ph ∧ NoCreate s.world
  | .callAt r stack dst pos cenv st oo os => ∃ (ms : List Return) (env : Env) (s : State) (seen : List Word)
      (input : List Memory.Byte) (mem : Mem) (ooW osW : Word) (ph : Phase),
      x = moduleBlock o call m (ms, pos,
        bindDst env dst (some (callFlag o (s.world ++ [.call .call seen input s.storage s.transient]))),
        called o .call s mem ooW osW (s.world ++ [.call .call seen input s.storage s.transient])) ∧
      CStackRel ρ call ms stack ∧ CEnvRel ρ call env cenv ∧ Generic.readOk ph = true ∧ ph.isPre = pre ∧
      PhRel ρ o n w0 a s st ph ∧
      mem.bytes = s.memory.bytes ∧ ooW.toNat = oo ∧ osW.toNat = os ∧
      (seen.getD 1 0).toNat = r.target.eval ρ ∧ (seen.getD 2 0).toNat = 0 ∧
      input.map BitVec.toNat = r.input.map (OByte.eval ρ) ∧ r.static = false ∧ r.value = .lit 0 ∧
      NoCreate s.world

theorem symTermT_sound {cv : SV} {sel np n : Nat} {ρ ρ0 : Val} {call : Call}
    (hc : TFacts cv sel np ρ call) (hρ0 : ρ0.store = slotValue call.storage) (o : Oracle) (m : Module) {K : Facts} (hK : K.Hold ρ)
    {w0 : List Event} {a : CAns} {stack : List CReturn}
    {fn b : Nat} {cenv : CEnv} {st : SState} {ph : Phase} {term : Terminator} {r : CNext}
    (h : symTermC m n K stack fn b cenv st ph term = some r) {ms : List Return} {env : Env} {s : State}
    (hst : CStackRel ρ call ms stack) (he : CEnvRel ρ call env cenv) (hs : PhRel ρ o n w0 a s st ph) (hnc : NoCreate s.world) :
    CNextOkT ρ0 ρ call o m n w0 a ph.isPre (segment o call m ms fn b [] term env s) r := by
  cases term with
  | jump t =>
    simp only [symTermC, Option.some.injEq] at h
    subst h
    exact ⟨ms, env, s, rfl, hst, he, hs, hnc⟩
  | branch c yes no =>
    simp only [symTermC] at h
    have hcr := crel_operand he c
    have hseg : segment o call m ms fn b [] (.branch c yes no) env s =
        some (.inr (ms, .enter fn b (if c.eval env = 0 then no else yes), env, s)) := rfl
    rw [hseg]
    split at h
    · rename_i e hsv
      rw [hsv] at hcr
      have hz := rel_zero_iff (show SV.Rel ρ call _ (.w e) from hcr)
      split at h
      · rename_i v hl
        simp only [Option.some.injEq] at h
        subst h
        have hev : e.eval ρ = v % wordSize := by rw [WExpr.eq_of_lit? hl]; rfl
        exact ⟨ms, env, s, by simp only [hz, hev], hst, he, hs, hnc⟩
      · split at h
        · rename_i sd hl
          simp only [Option.some.injEq] at h
          subst h
          have hf := Facts.lookup_sound hK hl
          refine ⟨ms, env, s, ?_, hst, he, hs, hnc⟩
          cases sd with
          | true =>
            have : ¬ e.eval ρ = 0 := fun h0 => by simpa using hf.mp h0
            simp only [hz, this, ↓reduceIte]
          | false =>
            have : e.eval ρ = 0 := hf.mpr rfl
            simp only [hz, this, ↓reduceIte, Bool.false_eq_true]
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨ms, env, s, by simp only [hz], hst, he, hs, hnc⟩
    · rename_i hsv
      simp only [Option.some.injEq] at h
      subst h
      rw [hsv] at hcr
      have hc0 : ¬ c.eval env = 0 := hcr
      exact ⟨ms, env, s, by simp only [hc0, ↓reduceIte], hst, he, hs, hnc⟩
    · simp at h
  | switch key d cs =>
    simp only [symTermC] at h
    split at h
    · rename_i kv hkv
      cases hs' : symSwitchC cenv kv d cs with
      | none => simp [hs'] at h
      | some t =>
        simp only [hs', Option.some.injEq] at h
        subst h
        have hk := crel_operand he key
        rw [hkv] at hk
        have htg := symSwitchC_sound he (show (key.eval env).toNat = kv % wordSize from hk) d cs t hs'
        exact ⟨ms, env, s, by simp [segment, splitCall, execInsts, htg], hst, he, hs, hnc⟩
    · simp at h
  | tailCall callee args =>
    simp only [symTermC] at h
    cases hg : symCallee m callee with
    | none => simp [hg] at h
    | some g =>
      simp only [hg] at h
      have hg' := symCallee_some hg
      cases hbp : symBindParamsC g.params (args.map (CV.ofOperand cenv)) (fun _ => .v (.w (.lit 0))) with
      | none => simp [hbp] at h
      | some cenv3 =>
        simp only [hbp] at h
        split at h
        · rename_i hro
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨env3, hbp', he3⟩ :=
            symBindParamsC_sound g.params _ _ _ _ _ hbp (crel_args he args) (CEnvRel.zero ρ call)
          refine ⟨ms, env3, g.start s, by simp only [segment, splitCall, execInsts, hg', hbp'], hst, he3, PhRel.start hro hs g,
            by rw [start_world]; exact hnc⟩
        · simp at h
  | leave values =>
    simp only [symTermC] at h
    cases stack with
    | nil => simp at h
    | cons q qs =>
      match ms, hst with
      | r :: rs, ⟨hfn, hb, hdst, hrest, hterm, hextras, hpublish, henvr, hst'⟩ =>
        simp only at h
        cases hbr : symBindResultC q.env q.dst (values.map (CV.ofOperand cenv)) with
        | none => simp [hbr] at h
        | some env' =>
          simp only [hbr, Option.some.injEq] at h
          subst h
          rw [← hdst] at hbr
          obtain ⟨env'', hbr', he''⟩ :=
            symBindResultC_sound henvr r.dst _ _ _ hbr (crel_args he values)
          have hbr2 : bindResults r.env r.dst r.extras (values.map (Operand.eval env)) = some env'' := by
            rw [hextras]; exact hbr'
          exact ⟨rs, env'', s, by
              simp [segment, splitCall, execInsts, hbr2, hfn, hb, hrest, hterm, hpublish,
                publishResults],
            hst', he'', hs, hnc⟩
  | ret off size =>
    simp only [symTermC] at h
    split at h
    · rename_i ov sv hov hsv
      split at h
      · rename_i hro
        simp only [Option.some.injEq] at h
        subst h
        have hs0 := hs.readOk hro
        have h1 := crel_operand he off
        have h2 := crel_operand he size
        rw [hov] at h1
        rw [hsv] at h2
        refine ⟨_, rfl, ?_⟩
        simp only [halt, observe, rollback, Tree.eval, Res.obs, Bool.false_eq_true, ↓reduceIte,
          toNat_of_rel (show SV.Rel ρ call _ _ from h1), toNat_of_rel (show SV.Rel ρ call _ _ from h2)]
        congr 1
        · exact read_eq hs0 _ (bytes_expand _ _ _) _ _
        · exact hs0.world
        · exact storageOf_eqT hc (s := s) hs0
      · simp at h
    · simp at h
  | revert off size =>
    simp only [symTermC] at h
    split at h
    · -- the bubble
      rename_i _ _ d o' i hov hsv
      split at h
      · rename_i hcond
        obtain ⟨hod, rfl⟩ := hcond
        simp only [Option.some.injEq] at h
        subst h
        have hs' : PostRel ρ o _ w0 a s st (some d) := hs
        have hA := hs'.ans
        have h1 := crel_operand he off
        have h2 := crel_operand he size
        rw [hov] at h1
        rw [hsv] at h2
        have h1' : (off.eval env).toNat = d := by
          have := toNat_of_rel (show SV.Rel ρ call _ _ from h1); rw [this, hod]
        have h2' : (size.eval env).toNat = a.data.length := by
          have : (size.eval env).toNat = (WExpr.arg _).eval ρ := h2
          rw [this, hA.arg_size]
        refine ⟨_, rfl, ?_⟩
        simp only [halt, observe, bubbleRes, Res.obs, ↓reduceIte, h1', h2', hρ0]
        congr 1
        simp only [Mem.read, List.map_map, bytes_expand]
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range, Function.comp]
          simp only [List.length_map, List.length_range] at hj1
          rw [hs'.2.2 j hj1]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
          rfl
      · simp at h
    · rename_i ov sv hov hsv
      split at h
      · rename_i hro
        simp only [Option.some.injEq] at h
        subst h
        have hs0 := hs.readOk hro
        have h1 := crel_operand he off
        have h2 := crel_operand he size
        rw [hov] at h1
        rw [hsv] at h2
        refine ⟨_, rfl, ?_⟩
        simp only [halt, observe, rollback, Tree.eval, Res.obs, ↓reduceIte,
          toNat_of_rel (show SV.Rel ρ call _ _ from h1), toNat_of_rel (show SV.Rel ρ call _ _ from h2),
          hρ0, Bool.false_eq_true]
        congr 1
        exact read_eq hs0 _ (bytes_expand _ _ _) _ _
      · simp at h
    · simp at h
  | stop =>
    simp only [symTermC] at h
    split at h
    · rename_i hro
      simp only [Option.some.injEq] at h
      subst h
      have hs0 := hs.readOk hro
      refine ⟨_, rfl, ?_⟩
      simp only [observe, rollback, Tree.eval, Res.obs, ite_true, hs0.world, storageOf_eqT hc hs0, List.map_nil]
    · simp at h
  | invalid =>
    simp only [symTermC, Option.some.injEq] at h
    subst h
    refine ⟨_, rfl, ?_⟩
    simp only [observe, rollback, Tree.eval, Res.obs, hρ0, Bool.false_eq_true, ite_false, List.map_nil]


/-- info: 'SolidCore.Refinement.Generic.symTermT_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symTermT_sound

/-! ## Soundness, step 3f: segments -/

theorem symSegmentPlainT_sound {ev : EnvFlags} {cv : SV} {sel np nr na : Nat} {ρ ρ0 : Val} {call : Call}
    (hc : TFacts cv sel np ρ call) (hρ0 : ρ0.store = slotValue call.storage) {o : Oracle} (henv : EnvAsk ev o ρ) (m : Module)
    {K : Facts} (hK : K.Hold ρ) {w0 : List Event} {a : CAns} {stack : List CReturn} {fn b : Nat}
    {insts : List Inst} {term : Terminator} {cenv : CEnv} {st : SState} {ph : Phase} {r : CNext}
    {cl cl' : Bool} (h : symSegmentPlainT ev cv m sel np nr na K stack fn b insts term cenv st ph cl = some (r, cl')) {ms : List Return}
    {env : Env} {s : State} (hst : CStackRel ρ call ms stack) (he : CEnvRel ρ call env cenv)
    (hs : PhRel ρ o nr w0 a s st ph) (hnc : NoCreate s.world) :
    CNextOkT ρ0 ρ call o m nr w0 a ph.isPre (segment o call m ms fn b insts term env s) r := by
  unfold symSegmentPlainT at h
  cases hsp : splitCall insts with
  | mk before next =>
  rw [hsp] at h
  cases next with
  | some c =>
    obtain ⟨dst, callee, args, extras, publish, rest⟩ := c
    cases extras with
    | cons _ _ => simp at h
    | nil =>
    cases publish with
    | some _ => simp at h
    | none =>
    simp only at h
    cases hi : symInstsT ev cv sel np nr na K before cenv st ph cl with
    | none => simp [hi] at h
    | some p =>
      obtain ⟨cenv2, st2, ph2, cl2⟩ := p
      simp only [hi] at h
      obtain ⟨env2, s2, hexec, he2, hs2⟩ := symInstsT_sound hc henv hK before _ _ _ _ _ _ _ _ hi env s he hs
      cases hg : symCallee m callee with
      | none => simp [hg] at h
      | some g =>
        simp only [hg] at h
        have hg' := symCallee_some hg
        cases hbp : symBindParamsC g.params (args.map (CV.ofOperand cenv2)) (fun _ => .v (.w (.lit 0))) with
        | none => simp [hbp] at h
        | some inner =>
          simp only [hbp] at h
          split at h
          · rename_i hro
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            obtain ⟨env3, hbp', he3⟩ :=
              symBindParamsC_sound g.params _ _ _ _ _ hbp (crel_args he2 args) (CEnvRel.zero ρ call)
            exact ⟨⟨fn, b, dst, rest, term, env2, [], none⟩ :: ms, env3, g.start s2,
              by simp only [segment, hsp, hexec, hg', hbp'],
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, he2, hst⟩, he3, PhRel.start hro hs2 g,
              by rw [start_world]; exact execInsts_noCreate _ _ _ _ _ (symInstsT_creates _ _ _ _ _ _ _ _ _ hi) hexec hnc⟩
          · simp at h
  | none =>
    simp only at h
    cases hi : symInstsT ev cv sel np nr na K before cenv st ph cl with
    | none => simp [hi] at h
    | some p =>
      obtain ⟨cenv2, st2, ph2, cl2⟩ := p
      simp only [hi] at h
      obtain ⟨env2, s2, hexec, he2, hs2⟩ := symInstsT_sound hc henv hK before _ _ _ _ _ _ _ _ hi env s he hs
      have hseg : segment o call m ms fn b insts term env s = segment o call m ms fn b [] term env2 s2 := by
        simp only [segment, hsp, hexec, splitCall, execInsts]
      rw [hseg]
      obtain ⟨r0, hr0, he0⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he0
      obtain ⟨rfl, -⟩ := he0
      rw [← symInstsT_phase _ _ _ _ _ _ _ _ _ hi]
      exact symTermT_sound hc hρ0 o m hK hr0 hst he2 hs2
        (execInsts_noCreate _ _ _ _ _ (symInstsT_creates _ _ _ _ _ _ _ _ _ hi) hexec hnc)

theorem isExtCallT_spec {i : Inst} {dst : Option Nat} {args : List Operand}
    (h : isExtCallT i = some (dst, args)) : i = .effect dst (.call .call) args := by
  unfold isExtCallT at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp at h

theorem splitExtT_spec : ∀ {insts pre : List Inst} {dst : Option Nat} {args : List Operand} {post : List Inst},
    splitExtT insts = some (pre, dst, args, post) →
      insts = pre ++ .effect dst (.call .call) args :: post ∧ ∀ i ∈ pre, instIsCall i = false
  | [], _, _, _, _, h => by simp [splitExtT] at h
  | i :: rest, pre, dst, args, post, h => by
    simp only [splitExtT] at h
    cases hx : isExtCallT i with
    | some p =>
      obtain ⟨d, as⟩ := p
      simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨by rw [isExtCallT_spec hx]; rfl, by simp⟩
    | none =>
      simp only [hx] at h
      split at h
      · simp at h
      · rename_i hic
        cases hr : splitExtT rest with
        | none => simp [hr] at h
        | some q =>
          obtain ⟨pre', d', as', post'⟩ := q
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨e, hp⟩ := splitExtT_spec hr
          refine ⟨by rw [e]; rfl, ?_⟩
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · simpa using hic
          · exact hp j hj

theorem segment_extT (o : Oracle) (call : Call) (m : Module) (ms : List Return) (fn b : Nat)
    {insts pre post : List Inst} {dst : Option Nat} {args : List Operand}
    (h : splitExtT insts = some (pre, dst, args, post)) (term : Terminator) {env env1 : Env} {s s1 s2 : State}
    {res : Option Word} (hpre : execInsts o call pre env s = some (env1, s1))
    (hcall : (Effect.call .call).apply o call (args.map (Operand.eval env1)) s1 = some (res, s2)) :
    segment o call m ms fn b insts term env s =
      segment o call m ms fn b post term (bindDst env1 dst res) s2 := by
  obtain ⟨rfl, hp⟩ := splitExtT_spec h
  have hp' : ∀ i ∈ pre ++ [Inst.effect dst (.call .call) args], instIsCall i = false := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hp i hi
    · simp only [List.mem_singleton] at hi; subst hi; rfl
  have hsplit := splitCall_append (pre ++ [Inst.effect dst (.call .call) args]) post hp'
  simp only [List.append_assoc, List.singleton_append] at hsplit
  have hex : ∀ l, execInsts o call (pre ++ Inst.effect dst (.call .call) args :: l) env s =
      execInsts o call l (bindDst env1 dst res) s2 := by
    intro l
    rw [execInsts_append, hpre]
    exact execInsts_effect o call dst _ args l env1 s1 s2 res hcall
  unfold segment
  rw [hsplit]
  cases hsc : splitCall post with
  | mk before next =>
    cases next with
    | some c =>
      obtain ⟨dst', callee, args', extras, publish, rest⟩ := c
      simp only [hex]
    | none =>
      simp only [hex]



/-- **A segment of the trace run is sound**: the `CALL` it reaches (from any phase that may read
memory), with the literal value 0, as the machine runs it; else the plain segment. -/
theorem symSegmentT_sound {ev : EnvFlags} {cv : SV} {sel np nr na : Nat} {ρ ρ0 : Val} {call : Call}
    (hc : TFacts cv sel np ρ call) (hρ0 : ρ0.store = slotValue call.storage) {o : Oracle}
    (henv : EnvAsk ev o ρ) (m : Module) {K : Facts} (hK : K.Hold ρ) {w0 : List Event} {a : CAns}
    {stack : List CReturn} {fn b : Nat} {insts : List Inst} {term : Terminator} {cenv : CEnv} {st : SState}
    {ph : Phase} {r : CNext} {cl cl' : Bool}
    (h : symSegmentT ev cv m sel np nr na K stack fn b insts term cenv st ph cl = some (r, cl'))
    {ms : List Return} {env : Env} {s : State} (hst : CStackRel ρ call ms stack) (he : CEnvRel ρ call env cenv)
    (hs : PhRel ρ o nr w0 a s st ph) (hnc : NoCreate s.world) :
    CNextOkT ρ0 ρ call o m nr w0 a ph.isPre (segment o call m ms fn b insts term env s) r := by
  unfold symSegmentT at h
  split at h
  · rename_i pre dst args post hext
    cases hi : symInstsT ev cv sel np nr na K pre cenv st ph cl with
    | none => simp [hi] at h
    | some q =>
      obtain ⟨cenv1, st1, ph1, cl1⟩ := q
      simp only [hi] at h
      obtain ⟨env1, s1, hexec, he1, hs1⟩ := symInstsT_sound hc henv hK pre _ _ _ _ _ _ _ _ hi env s he hs
      split at h
      · rename_i hro
        have hargs := crel_args he1 args
        split at h
        · rename_i g e io is oo os hpat
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          rw [hpat] at hargs
          match hm : args.map (Operand.eval env1), hargs with
          | [gw, aw, vw, iow, isw, oow, osw], ⟨_, ha, hv, hio, his, hoo, hos, _⟩ =>
            simp only [CV.Rel, SV.Rel, WExpr.eval] at ha hv hio his hoo hos
            have hcall : (Effect.call .call).apply o call (args.map (Operand.eval env1)) s1 =
                some (some (callFlag o (s1.world ++ [.call .call [gw, aw, vw]
                    (((s1.memory.expand iow.toNat isw.toNat).expand oow.toNat osw.toNat).read iow.toNat isw.toNat)
                    s1.storage s1.transient])),
                  called o .call s1 ((s1.memory.expand iow.toNat isw.toNat).expand oow.toNat osw.toNat) oow osw
                    (s1.world ++ [.call .call [gw, aw, vw]
                      (((s1.memory.expand iow.toNat isw.toNat).expand oow.toNat osw.toNat).read iow.toNat isw.toNat)
                      s1.storage s1.transient])) := by
              rw [hm]; rfl
            rw [segment_extT o call m ms fn b hext term hexec hcall]
            have hb : ((s1.memory.expand iow.toNat isw.toNat).expand oow.toNat osw.toNat).bytes =
                s1.memory.bytes := by
              rw [bytes_expand, bytes_expand]
            refine ⟨ms, env1, s1, [gw, aw, vw], _, _, oow, osw, ph1, rfl, hst, he1, hro,
              symInstsT_phase _ _ _ _ _ _ _ _ _ hi, hs1, hb, hoo, hos,
              ?_, ?_, ?_, rfl, rfl,
              execInsts_noCreate _ _ _ _ _ (symInstsT_creates _ _ _ _ _ _ _ _ _ hi) hexec hnc⟩
            · simp only [List.getD_cons_succ, List.getD_cons_zero]; exact ha
            · simp only [List.getD_cons_succ, List.getD_cons_zero]; simpa using hv
            · refine (read_eq (hs1.readOk hro) _ hb iow.toNat isw.toNat).trans ?_
              rw [hio, his]
        · simp at h
      · simp at h
  · exact symSegmentPlainT_sound hc hρ0 henv m hK h hst he hs hnc

/-- **A step of the trace run is sound**, as `CallMirRun.symStepC_sound`. -/
theorem symStepT_sound {ev : EnvFlags} {cv : SV} {sel np nr na : Nat} {ρ ρ0 : Val} {call : Call}
    (hc : TFacts cv sel np ρ call) (hρ0 : ρ0.store = slotValue call.storage) {o : Oracle}
    (henv : EnvAsk ev o ρ) (m : Module) {K : Facts} (hK : K.Hold ρ) {w0 : List Event} {a : CAns}
    {stack : List CReturn} {pos : Pos} {cenv : CEnv} {st : SState} {ph : Phase} {r : CNext} {cl cl' : Bool}
    (h : symStepT ev cv m sel np nr na K stack pos cenv st ph cl = some (r, cl')) {ms : List Return}
    {env : Env} {s : State} (hst : CStackRel ρ call ms stack) (he : CEnvRel ρ call env cenv)
    (hs : PhRel ρ o nr w0 a s st ph) (hnc : NoCreate s.world) :
    CNextOkT ρ0 ρ call o m nr w0 a ph.isPre (moduleBlock o call m (ms, pos, env, s)) r := by
  cases pos with
  | enter fn pred b =>
    simp only [symStepT] at h
    simp only [moduleBlock]
    cases hf : m.functions[fn]? with
    | none => simp [hf] at h
    | some f =>
      simp only [hf] at h ⊢
      cases hb : f.blocks[b]? with
      | none => simp [hb] at h
      | some blk =>
        simp only [hb] at h ⊢
        cases hp : symPhisC cenv pred blk.phis cenv with
        | none => simp [hp] at h
        | some cenv1 =>
          simp only [hp] at h
          obtain ⟨env1, hbind, he1⟩ := symPhisC_sound he pred blk.phis cenv cenv1 env hp he
          simp only [hbind]
          exact symSegmentT_sound hc hρ0 henv m hK h hst he1 hs hnc
  | resume fn b insts term => exact symSegmentT_sound hc hρ0 henv m hK h hst he hs hnc

/-- info: 'SolidCore.Refinement.Generic.symStepT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symStepT_sound

/-! ## Soundness, step 3f: the memory flag through segments and steps -/

/-- The symbolic state a step goes on from, if it goes on. -/
def CNext.st? : CNext → Option SState
  | .go _ _ _ st _ => some st
  | .fork _ _ _ _ _ _ _ st _ => some st
  | .callAt _ _ _ _ _ st _ _ => some st
  | _ => none

/-- A terminator keeps the symbolic memory, or stores a callee's entry heap (`symStart`). -/
theorem symTermC_clean {m : Module} {n : Nat} {K : Facts} {stack : List CReturn} {fn b : Nat} {env : CEnv}
    {st : SState} {ph : Phase} {term : Terminator} {r : CNext} {na : Nat}
    (h : symTermC m n K stack fn b env st ph term = some r) (hc : MemClean na st.mem) :
    ∀ st', r.st? = some st' → MemClean na st'.mem := by
  intro st' hst
  cases term <;> simp only [symTermC] at h
  all_goals
    repeat' split at h
  all_goals
    first
      | (simp only [Option.some.injEq] at h; subst h; simp only [CNext.st?, Option.some.injEq] at hst;
         subst hst; first | exact hc | exact memClean_symStart _ hc)
      | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h; simp [CNext.st?] at hst)
      | (simp at h; done)
      | (simp only [Option.some.injEq] at h; subst h; simp [CNext.st?] at hst)
      | (subst h; simp [CNext.st?] at hst)
      | (subst h; simp only [CNext.st?, Option.some.injEq] at hst; subst hst;
         first | exact hc | exact memClean_symStart _ hc)

/-- **The memory flag through a plain segment.** -/
theorem symSegmentPlainT_clean {ev : EnvFlags} {cv : SV} {m : Module} {sel np nr na : Nat} {K : Facts}
    {stack : List CReturn} {fn b : Nat} {insts : List Inst} {term : Terminator} {env : CEnv} {st : SState}
    {ph : Phase} {cl cl' : Bool} {r : CNext}
    (h : symSegmentPlainT ev cv m sel np nr na K stack fn b insts term env st ph cl = some (r, cl'))
    (hc : cl = true → MemClean na st.mem) : cl' = true → ∀ st', r.st? = some st' → MemClean na st'.mem := by
  intro hcl st' hst
  unfold symSegmentPlainT at h
  split at h
  · split at h
    · simp at h
    · rename_i env2 st2 ph2 cl2 hi
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [CNext.st?, Option.some.injEq] at hst
            subst hst
            exact memClean_symStart _ (symInstsT_clean _ _ _ _ _ _ _ _ _ hi hc hcl)
          · simp at h
  · simp at h
  · split at h
    · simp at h
    · rename_i env2 st2 ph2 cl2 hi
      obtain ⟨r0, hr0, he0⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he0
      obtain ⟨rfl, rfl⟩ := he0
      exact symTermC_clean hr0 (symInstsT_clean _ _ _ _ _ _ _ _ _ hi hc hcl) st' hst

/-- **The memory flag through a segment.** -/
theorem symSegmentT_clean {ev : EnvFlags} {cv : SV} {m : Module} {sel np nr na : Nat} {K : Facts}
    {stack : List CReturn} {fn b : Nat} {insts : List Inst} {term : Terminator} {env : CEnv} {st : SState}
    {ph : Phase} {cl cl' : Bool} {r : CNext}
    (h : symSegmentT ev cv m sel np nr na K stack fn b insts term env st ph cl = some (r, cl'))
    (hc : cl = true → MemClean na st.mem) : cl' = true → ∀ st', r.st? = some st' → MemClean na st'.mem := by
  intro hcl st' hst
  unfold symSegmentT at h
  split at h
  · split at h
    · rename_i env1 st1 ph1 cl1 hi
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [CNext.st?, Option.some.injEq] at hst
          subst hst
          exact symInstsT_clean _ _ _ _ _ _ _ _ _ hi hc hcl
        · simp at h
      · simp at h
    · simp at h
  · exact symSegmentPlainT_clean h hc hcl st' hst

/-- **The memory flag through a step.** -/
theorem symStepT_clean {ev : EnvFlags} {cv : SV} {m : Module} {sel np nr na : Nat} {K : Facts}
    {stack : List CReturn} {pos : Pos} {env : CEnv} {st : SState} {ph : Phase} {cl cl' : Bool} {r : CNext}
    (h : symStepT ev cv m sel np nr na K stack pos env st ph cl = some (r, cl'))
    (hc : cl = true → MemClean na st.mem) : cl' = true → ∀ st', r.st? = some st' → MemClean na st'.mem := by
  cases pos with
  | enter fn pred b =>
    simp only [symStepT] at h
    repeat' split at h
    all_goals first
      | exact symSegmentT_clean h hc
      | simp at h
  | resume fn b insts term => exact symSegmentT_clean h hc

end SolidCore.Refinement.Generic
