import VerifiedCompiler.Layout.Certificate

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Flow
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

/-! Transfer control with the uncommitted local and storage state.
Continuations for the next statement, the loop exit and the loop update
are distinct. A normal return skips all three. A call that reaches
a failed guard rolls the entire journal back. -/

abbrev Targets := List (Option Nat)

-- Tuple writes commit from right to left *after* the RHS values are
-- evaluated in the old environment. An omitted target still consumes
-- a value. Malformed vectors fail rather than silently truncate.
def assign (d : World) : Targets → List Word → Proceed → Proceed
   | [],[],k => k
   | none::xs,_::vs,k => assign d xs vs k
   | some i::xs,v::vs,k => assign d xs vs (d.store i v k)
   | _,_,_ => fun _ _ => .failure []

def applyAll (d : World) (xs : Targets) (r : Reply) (k : Proceed) : Proceed :=
   match r with
   | .ok words => assign d xs words k
   | .error which => fun _ _ => .failure (report which)

def assertOrRequire (panics : Bool) : Behavior :=
   if panics then .failure (report 1) else .failure []

inductive Stmt where
   | nop
   | abort
   | out
   | again
   | load (dest : Targets) (right : List Expr)
   | require (panics : Bool) (guard : Expr)
   | give (values : List Expr)
   | chain (first second : Stmt)
   | branch (test : Expr) (yes no : Stmt)
   | range (index start count : Nat) (body : Stmt)

abbrev Run := Proceed → Proceed → Proceed → Proceed

def enumerate (body : Run) (slot first : Nat) : Nat → Proceed → Proceed
   | 0,next => next
   | n+1,next =>
      let rest := enumerate body slot (first+1) n next
      fun v w => body rest next rest (record v slot (Series.w first)) w

def denote (d : World) : Stmt → Run
   | .nop,k,_,_ => k
   | .abort,_,_,_ => fun _ _ => .failure []
   | .out,_,done,_ => done
   | .again,_,_,step => step
   | .load xs es,k,_,_ => fun v w => applyAll d xs (Width.columns (d.visible v w) es) k v w
   | .require panics e,k,_,_ => fun v w =>
        use (e.run (d.visible v w)) fun b => if b=0 then assertOrRequire panics else k v w
   | .give es,_,_,_ => fun v w => reply w (Width.columns (d.visible v w) es)
   | .chain s t,k,done,step => denote d s (denote d t k done step) done step
   | .branch e yes no,k,done,step => fun v w =>
       use (e.run (d.visible v w)) fun b =>
         if b=0 then denote d no k done step v w else denote d yes k done step v w
   | .range i start count b,k,_,_ => enumerate (denote d b) i start count k

def outside : Proceed := fun _ _ => .failure []
def quit (d : World) (outs : List Nat) : Proceed := fun v w =>
   reply w (Width.columns (d.visible v w) (outs.map Expr.ref))

structure Method where
    name : WordVM.Reader.Text
    args : List ScalarType
    payable : Bool
    returns : List Nat
    body : Stmt

abbrev Context := Packing.Fields

def behavior (fs : Context) (m : Method) (ro : Bool) (a : Input) (w : Store Word) :=
   let d : World := ⟨fs,m.args.length,ro⟩
   denote d m.body (quit d m.returns) outside outside (d.locals a) w

def commit (i : Nat) (x : Expr) : Stmt := .load [some i] [x]

theorem oneStore (d : World) (i : Nat) (x : Expr) (k br cont : Proceed) :
    denote d (commit i x) k br cont = d.denote (.put i x) k := by
   funext v w
   simp only [commit,denote,World.denote,Width.columns]
   cases x.run (d.visible v w) <;> rfl

/-- Storage invariants closed under individual writes compose across
a statement. This covers out-of-layout interference and padding. -/
abbrev Predicate := Store Word → Prop

def Closed (fs : Context) (I : Predicate) :=
    ∀ w, I w → ∀ f ∈ fs, ∀ x, I (put w f.key (f.part.write x (w f.key)))

def Carries (I : Predicate) (k : Proceed) :=
    ∀ v w, I w → I ((k v w).next w)

def Invariant (I : Predicate) (exec : Run) :=
   ∀ {k b c}, Carries I k → Carries I b → Carries I c → Carries I (exec k b c)

variable {d : World} {I : Predicate} {k : Proceed}

theorem unroll {old post : Store Word} {run : Behavior}
    (hi : I old) (go : I (run.next post)) : I (run.next old) := by
    cases run
    · exact go
    all_goals exact hi

theorem assigns (closed : Closed d.fields I) (h : Carries I k) (i : Nat) (x : Word) :
    Carries I (d.store i x k) := by
   intro v w hi
   rw [World.store]
   cases ent : d.entry i with
   | none => exact h _ _ hi
   | some f =>
      have inside : f ∈ d.fields := by
         unfold World.entry at ent
         split at ent
         · contradiction
         exact List.mem_of_getElem? ent
      simp only
      split
      · exact hi
      exact unroll hi (h v _ (closed _ hi _ inside _))

theorem writes (closed : Closed d.fields I) (xs : Targets)
    (vs : List Word) (h : Carries I k) : Carries I (assign d xs vs k) := by
   induction xs generalizing vs k
   case nil =>
      cases vs
      · exact h
      exact fun _ _ hk => hk
   case cons i is ih =>
      cases vs
      case nil =>
         cases i <;> exact fun _ _ hk => hk
      case cons x xs =>
         cases i
         · exact ih xs h
         next i => exact ih _ (assigns closed h i x)

theorem repeats {body : Run} (ih : Invariant I body) (index first count : Nat)
    (h : Carries I k) : Carries I (enumerate body index first count k) := by
   induction count generalizing first with
   | zero => exact h
   | succ n go =>
      intro v w hi
      exact ih (go (first+1)) h (go (first+1)) (record v index (Series.w first)) w hi

theorem carries (closed : Closed d.fields I) (s : Stmt) : Invariant I (denote d s) := by
   induction s <;> intro k done resume h yes no
   case nop => exact h
   case out => exact yes
   case again => exact no
   case abort => exact fun _ _ hi => hi
   case chain s t ix iy => exact ix (iy h yes no) yes no
   case range i first count body ih => exact repeats ih i first count h
   case load xs es =>
      intro v w hi
      simp only [denote]
      cases Width.columns (d.visible v w) es
      · exact hi
      next vals => exact writes closed xs vals h v w hi
   case give es =>
      intro v w hi
      simp only [denote]
      cases Width.columns (d.visible v w) es <;> exact hi
   case require panic e =>
      intro v w hi
      simp only [denote]
      cases e.run (d.visible v w)
      · exact hi
      simp only [use]
      split
      · cases panic <;> exact hi
      exact h v w hi
   case branch e _ _ left right =>
      intro v w hi
      simp only [denote]
      cases e.run (d.visible v w)
      · exact hi
      simp only [use]
      split
      · exact right h yes no v w hi
      exact left h yes no v w hi

theorem after {fs : Context} (closed : Closed fs I) (m : Method) (ro a)
    {p : Store Word} (ok : I p) : I ((behavior fs m ro a p).next p) := by
   let d : World := ⟨fs,m.args.length,ro⟩
   have h : Carries I (quit d m.returns) := by
      intro v w hi
      unfold quit
      cases Width.columns (d.visible v w) (List.map Expr.ref m.returns) <;> exact hi
   have fallback : Carries I outside := fun _ _ hi => hi
   exact carries (d:=d) closed m.body h fallback fallback (d.locals a) p ok

theorem paddingRemains {fs : Context} (m : Method) (ro a)
    {p : Store Word} (ok : Clear fs p) : Clear fs ((behavior fs m ro a p).next p) :=
   after (I:=Clear fs) (fun _ hi _ mem x => clearWrite x hi mem) m ro a ok

theorem outsideLayout {fs : Context} (m : Method) (ro a) (p : Store Word)
    {k : Loc} (absent : k ∉ Packing.table fs) : (behavior fs m ro a p).next p k = p k := by
   have stable : Closed fs (fun w => w k = p k) := by
      intro w prior f mem v
      have different : k ≠ f.key := fun hit => absent (hit.symm ▸ member mem)
      rw [put,ite_eq_right different];exact prior
   exact after stable m ro a rfl

/-- The actual loop index of a counted loop never wraps a word. -/
theorem stepExact {counter endAt : Nat} (inside : counter < endAt)
    (cap : endAt < 2^256) :
    (Series.w counter + 1).toNat = counter+1 ∧
    Series.w counter + 1 = Series.w (counter+1) := by
    have h : (Series.w counter+1).toNat = counter+1 := by
       rw [BitVec.toNat_add,natWord _ (by omega)]
       exact Nat.mod_eq_of_lt (show counter+1 < 2^256 by omega)
    exact ⟨h,BitVec.eq_of_toNat_eq (h.trans (natWord _ (by omega)).symm)⟩

end Flow
end Language
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Flow
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

/-! Read and update packed cells directly in a symbolic continuation.
Locals live in a disjoint namespace. This also works for tuple writes:
each destination sees the updated cell, with a value frozen beforehand. -/
def boolean (x : Signal) := compactOne (compactOne x .boolNot) .boolNot

theorem bitValue (a : Input) (x : Signal) :
   (boolean x).eval a = boolWord (x.eval a) := by
   rw [boolean,oneSimple,oneSimple]
   exact boolBits _

def packed (x : Signal) : ScalarType → Signal
  | .bytes n => compactOne x (.unpack n)
  | .bit => boolean x
  | _ => x

def unpacked (x : Signal) : ScalarType → Signal
  | .bytes n => compactOne x (.pack n)
  | .sint n => compactOne x (.cast (.sint n))
  | .bit => boolean x
  | _ => x

theorem packLaw (a : Input) (x : Signal) (t : ScalarType) :
    (packed x t).eval a = packValue t (x.eval a) := by
   cases t <;> first | rfl | exact bitValue _ _ | exact oneSimple a (.unpack _) x

theorem unpackLaw (a : Input) (x : Signal) (t : ScalarType) :
    (unpacked x t).eval a = unpackValue t (x.eval a) := by
   cases t <;> first | rfl | exact bitValue _ _ | exact oneSimple a (.pack _) x

def getPart (f : Span) (x : Signal) :=
  let shift := Signal.binary .shr (.literal (Series.w f.lo)) x
  unpacked (Width.cleaned (.uint (unitSize f.ty)) shift) f.ty

theorem getPartLaw (a : Input) (f : Span) (x : Signal) :
    (getPart f x).eval a = f.read (x.eval a) := by
   simp only [getPart,unpackLaw,narrowedSignal]
   change unpackValue f.ty (clipped (unitSize f.ty) (Evm.shr (Series.w f.lo) (x.eval a))) = _
   rw [rightValue _ _ (baseBound f)];rfl

def putPart (f : Span) (x y : Signal) : Signal :=
   let old := Signal.binary .band (.literal (~~~(lowMask f.count <<< f.lo))) y
   let data := Width.cleaned (.uint (unitSize f.ty)) (packed x f.ty)
   .binary .bor old (.binary .shl (.literal (Series.w f.lo)) data)

theorem putPartLaw (a : Input) (f : Span) (x y : Signal) :
    (putPart f x y).eval a = f.write (x.eval a) (y.eval a) := by
   simp only [putPart,Signal.eval,Binary.apply,narrowedSignal,packLaw]
   rw [shlEquation _ _ (baseBound f),Evm.and,Evm.or,BitVec.and_comm]
   rfl

def place (fs : Context) (n i : Nat) := World.entry ⟨fs,n,false⟩ i

def load (fs : Context) (n : Nat) (s : Symbols) (p : Registers) : Symbols :=
   fun i => match place fs n i with
     | none => s i
     | some f => getPart f.part (p f.key)

theorem placeLaw (d : World) (i : Nat) :
   place d.fields d.arity i = d.entry i := rfl

theorem loadLaw (d : World) {a : Input} (s : Symbols) {p : Registers} {w : Store Word}
    (matchState : ∀ key ∈ Packing.table d.fields, view a p key = w key) :
    instantiate a (load d.fields d.arity s p) = d.visible (instantiate a s) w := by
   funext i
   simp only [instantiate,load,placeLaw,World.visible]
   cases h : d.entry i
   · rfl
   next f =>
      exact (getPartLaw _ _ _).trans (congrArg f.part.read (matchState _ (d.fieldMember h)))

def store (fs : Context) (n i : Nat) (x : Signal) (k : Width.Handler) : Width.Handler :=
   fun s p =>
      match place fs n i with
      | none => k (record s i x) p
      | some f => .ask frozen fault (k s (put p f.key (putPart f.part x (p f.key))))

open FromSource

theorem storeLaw (d : World) (a : Input)
    (stat : frozen.eval a = if d.readonly then 1 else 0) {k j}
    (ok : Respects a (Packing.table d.fields) k j) (i : Nat) (x : Signal) :
    Respects a (Packing.table d.fields) (store d.fields d.arity i x k)
      (d.store i (x.eval a) j) := by
   intro s p w state
   simp only [store,placeLaw,World.store]
   cases h : d.entry i
   · rw [ok _ _ _ state,insert]
   next f =>
      have after : ∀ q ∈ Packing.table d.fields,
          view a (put p f.key (putPart f.part x (p f.key))) q =
          put w f.key (f.part.write (x.eval a) (w f.key)) q := by
         rw [saving,putPartLaw]
         have key : (p f.key).eval a = w f.key := state _ (d.fieldMember h)
         rw [key]
         intro q hq
         unfold put
         split
         · rfl
         exact state _ hq
      simp only [Tree.eval,stat,ok _ _ _ after]
      cases d.readonly <;> rfl

def reject : Width.Handler := fun _ _ => .halt .refuse

theorem rejects (l : Layout) (a : Input) : Respects a l reject outside :=
  fun _ _ _ _ => rfl

def assignMany (fs : Context) (n : Nat) : Targets → Stack → Width.Handler → Width.Handler
   | [],[],k => k
   | none::xs,_::vs,k => assignMany fs n xs vs k
   | some i::xs,v::vs,k => assignMany fs n xs vs (store fs n i v k)
   | _,_,_ => reject

theorem assignLaw (d : World) (a : Input)
    (stat : frozen.eval a = if d.readonly then 1 else 0) {k j}
    (ok : Respects a (Packing.table d.fields) k j) (xs : Targets) (vs : Stack) :
    Respects a (Packing.table d.fields) (assignMany d.fields d.arity xs vs k)
       (assign d xs (vs.map (Signal.eval a)) j) := by
   induction xs generalizing vs k j with
   | nil =>
      cases vs
      · exact ok
      exact rejects _ _
   | cons x xs ih =>
      cases vs
      case nil =>
         cases x <;> exact rejects _ _
      case cons y ys =>
         cases x
         · exact ih ok ys
         next i => exact ih (storeLaw _ _ stat ok i y) ys

def multiple (fs : Context) (n : Nat) (kit : Path.Rule)
    (xs : Targets) (es : List Expr) (k : Width.Handler) : Width.Handler :=
    fun s p => Path.emitVector kit (load fs n s p) es fun vs => assignMany fs n xs vs k s p

theorem multipleLaw (d : World) (a : Input) (kit : Path.Rule) (safe : kit.valid a)
    (stat : frozen.eval a = if d.readonly then 1 else 0) {k j}
    (ok : Respects a (Packing.table d.fields) k j) (xs : Targets) (es : List Expr) :
    Respects a (Packing.table d.fields) (multiple d.fields d.arity kit xs es k)
       (fun v w => applyAll d xs (Width.columns (d.visible v w) es) j v w) := by
   intro s p w state
   have transfer (r : Reply) :
      encode (Packing.table d.fields) (applyAll d xs r j (instantiate a s) w) =
      results (fun vs => encode (Packing.table d.fields)
          (assign d xs vs j (instantiate a s) w)) r := by cases r <;> rfl
   rw [multiple,transfer,← loadLaw d _ state]
   exact Path.emitVectorLaw kit a safe _ _ (fun vs => assignLaw d a stat ok xs vs s p w state)

def finish (fs : Context) (n : Nat) (kit : Path.Rule) (es : List Expr) : Width.Handler :=
   fun s p => Path.give kit (Packing.table fs) es (load fs n s p) p

theorem replyLaw (d : World) (a : Input) (kit : Path.Rule) (safe : kit.valid a) (es) :
    Respects a (Packing.table d.fields) (finish d.fields d.arity kit es)
       (fun v w => reply w (Width.columns (d.visible v w) es)) := by
   intro s p w state
   rw [finish,Path.output kit a safe _ _ _ _ _ state,loadLaw d _ state]

abbrev Test := Width.Handler → Width.Handler → Width.Handler

def condition (fs : Context) (n : Nat) (kit : Path.Rule) (e : Expr) : Test :=
   fun k j s p => Path.emitExpr kit (load fs n s p) e (fun x => choose x (k s p) (j s p))

theorem conditionLaw (d : World) (a : Input) (kit : Path.Rule) (safe : kit.valid a) (e)
    {k j l r} (yes : Respects a (Packing.table d.fields) k l)
    (no : Respects a (Packing.table d.fields) j r) :
    Respects a (Packing.table d.fields) (condition d.fields d.arity kit e k j)
      (fun v w => use (e.run (d.visible v w)) fun x =>
         if x=0 then r v w else l v w) := by
   intro s p w state
   rw [condition,Symbolic.takeValue,← loadLaw d _ state]
   apply Path.emitExprLaw kit a safe
   intro x
   dsimp only
   rw [branch,yes _ _ _ state,no _ _ _ state]
   split <;> rfl

end Flow
end Language
end LedgerVM

end
