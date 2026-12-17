import VerifiedCompiler.Effects.Branch

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace EffectTree

/-! Effect summaries used by the tree decision procedure. Success
    carries a self-delimiting sequence of writes (newest first) followed
    by the return payload. A revert discards the entire list. An empty
    success vector is reserved for a static-protection failure. This
    encoding is for the proof and is never emitted to EVM memory. -/

structure Edit where
   side : Bool
   key : Signal
   value : Signal

abbrev Log := List Edit

def Edit.loc (α : Input) (w : Edit) : Loc := (w.side,w.key.eval α)

def applyLog (α : Input) (initial : Store Word) : Log → Store Word
  | [] => initial
  | w::ws => put (applyLog α initial ws) (w.loc α) (w.value.eval α)

def coding : Log → Stack → Stack
  | [],xs => .literal 0 :: xs
  | w::ws,xs => .literal (if w.side then 2 else 1) :: w.key :: w.value :: coding ws xs

def commit (k : Loc) (v : Word) : Behavior → Behavior
  | .normal s bytes => .normal (put s k v) bytes
  | y => y

def readBack (s : Store Word) : List Word → Behavior
  | [] => .violation
  | x::xs =>
    if x = 0 then .normal s (flatten xs) else
    match xs with
    | k::v::tail => commit (decide (x = 2),k) v (readBack s tail)
    | _ => .violation

theorem recovered (α : Input) (s : Store Word) (log : Log) (xs : Stack) :
    readBack s ((coding log xs).map (Signal.eval α)) =
       .normal (applyLog α s log) (flatten (xs.map (Signal.eval α))) := by
   induction log with
   | nil =>
      rw [coding,List.map_cons,Signal.eval,readBack.eq_def]
      simp [applyLog]
   | cons w ws ih =>
     simp only [coding,List.map_cons,Signal.eval,readBack]
     cases w with
     | mk side k v =>
        cases side <;> simp [ih,commit,Edit.loc,applyLog]

def Reflects (s : Store Word) (x : Observation) (y : Behavior) :=
   if x.ok then ∃ ws, x.bytes = flatten ws ∧ readBack s ws = y else y = .failure x.bytes

theorem unique {s x y z} (h : Reflects s x y) (k : Reflects s x z) : y = z := by
   unfold Reflects at h k
   split at h
   next yes =>
     rw [ite_eq_left yes] at k
     obtain ⟨u,hu,rfl⟩ := h
     obtain ⟨v,hv,rfl⟩ := k
     rw [Grid.words_unique _ _ (hu.symm.trans hv)]
   next no =>
     rw [ite_eq_right no] at k
     exact h.trans k.symm

def finishAt (v : Slots) (log : Log) : Exit → Tree
  | .refuse => .halt .refuse
  | .panic why => .halt (.panic (plug v why))
  | .give xs => .halt (.give (coding log (xs.map (plug v))))

theorem reflectExit {e α v a} (pin : Pinned e α) (rep : Represents α v a)
    (init : Store Word) (log : Log) (x : Exit) :
   Reflects init ((finishAt v log x).eval α)
      (conclude (applyLog α init log) (x.outcome (input a e))) := by
  cases x with
  | refuse => rfl
  | panic why =>
    change Behavior.failure (report (why.eval (input a e))) =
      Behavior.failure (report ((plug v why).eval α))
    rw [plugged pin rep]
  | give xs =>
    refine ⟨(coding log (xs.map (plug v))).map (Signal.eval α),rfl,?_⟩
    rw [recovered]
    simp only [conclude,Exit.outcome,ite_true,List.map_map,Function.comp_def,plugged pin rep]
def consult (b : Book) (side : Bool) (key : Signal) (go : Signal → Option Tree) :
    Log → Option Tree
  | [] => do go (← tryRead b (.peek side key))
  | w::ws =>
     if side = w.side then
       if key = w.key then go w.value
       else do
         let found ← go w.value
         let miss ← consult b side key go ws
         return .ask (.binary .eq key w.key) found miss
     else consult b side key go ws

theorem chooseKey (x y : Signal) (α : Input) :
    (Signal.binary .eq x y).eval α ≠ 0 ↔ x.eval α = y.eval α := by
   rw [Signal.eval,Binary.apply,eqTest]
   simp [flagWord]

theorem viaLog {α : Input} {s : Store Word} {b : Book}
    {go : Signal → Option Tree} {side : Bool} {key : Signal}
    (env : Real s α b) (answer : Word → Behavior)
    (ih : ∀ {v t}, go v = some t → Reflects s (t.eval α) (answer (v.eval α)))
    {log : Log} {result : Tree} (hit : consult b side key go log = some result) :
    Reflects s (result.eval α) (answer (applyLog α s log (side,key.eval α))) := by
  induction log generalizing result with
  | nil =>
     obtain ⟨x,hx,step⟩ := Option.bind_eq_some_iff.mp hit
     have ok := ih step
     rw [tried env hx] at ok
     exact ok
  | cons w ws rec0 =>
     rw [consult] at hit
     rw [applyLog,put,Edit.loc]
     by_cases st : side = w.side
     · subst side
       rw [ite_eq_left rfl] at hit
       by_cases exactKey : key = w.key
       · rw [ite_eq_left exactKey] at hit
         rw [exactKey,ite_eq_left rfl]
         exact ih hit
       rw [ite_eq_right exactKey] at hit
       simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq] at hit
       obtain ⟨x,cx,y,cy,rfl⟩ := hit
       rw [Tree.eval]
       by_cases equal : key.eval α = w.key.eval α
       · rw [ite_eq_right ((chooseKey _ _ _).mpr equal),equal,ite_eq_left rfl]
         exact ih cx
       have miss : (w.side,key.eval α) ≠ (w.side,w.key.eval α) := fun h => equal (congrArg Prod.snd h)
       rw [ite_eq_left (Classical.not_not.mp (mt (chooseKey _ _ _).mp equal)),ite_eq_right miss]
       exact rec0 cy
     have miss : (side,key.eval α) ≠ (w.side,w.key.eval α) := fun h => st (congrArg Prod.fst h)
     rw [ite_eq_right st] at hit
     rw [ite_eq_right miss]
     exact rec0 hit
/-! Extend an existing dictionary as execution discovers distinct
    reads. This producer cannot authorize any substitution: all of its
    results go back through valid and lower. -/
def addQuery (book : Book) (q : Query) : Book × Signal :=
  match tryRead book q with
  | some x => (book,x)
  | none => (q::book,ref book.length)

def discover : Plan → Slots → Book → Book
  | .finish _,_,b => b
  | .branch _ yes no,v,b => discover no v (discover yes v b)
  | .read t key r p,v,b =>
    let (b',x) := addQuery b (.peek t (plug v key))
    discover p (extendSlots v r x) b'
  | .write _ _ _ p,v,b => discover p v b
  | .digest xs r p,v,b =>
    let (b',x) := addQuery b (.crush (xs.map (plug v)))
    discover p (extendSlots v r x) b'

def lower (book : Book) : Plan → Slots → Log → Option Tree
  | .finish x,v,log => some (finishAt v log x)
  | .branch g y n,v,log => do
     return .ask (plug v g) (← lower book y v log) (← lower book n v log)
  | .read side key r p,v,log =>
     consult book side (plug v key) (fun x => lower book p (extendSlots v r x) log) log
  | .write side k x p,v,log => do
     let t ← lower book p v (⟨side,plug v k,plug v x⟩::log)
     return .ask frozen fault t
  | .digest xs r p,v,log => do
     let x ← tryRead book (.crush (xs.map (plug v)))
     lower book p (extendSlots v r x) log

theorem mode {e : Env} {α : Input} (pin : Pinned e α) :
    frozen.eval α = if e.isStatic then 1 else 0 := pin.2

theorem lowered {α : Input} {s : Store Word} {e : Env} {b : Book}
    (env : Real s α b) (pin : Pinned e α)
    {p : Plan} {v : Slots} {log : Log} {a : Input} {tree : Tree}
    (active : Represents α v a)
    (hit : lower b p v log = some tree) :
    Reflects s (tree.eval α) (p.eval e a (applyLog α s log)).outcome := by
  induction p generalizing v log a tree with
  | finish x =>
    rw [lower] at hit
    cases hit
    exact reflectExit pin active s log x
  | branch g y n iy ino =>
    simp only [lower,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨u,hu,z,hz,rfl⟩ := hit
    rw [Plan.eval,Tree.eval,plugged pin active]
    by_cases h : g.eval (input a e) = 0
    · rw [ite_eq_left h,ite_eq_right (Classical.not_not.mpr h)]
      exact ino active hz
    rw [ite_eq_right h,ite_eq_left h]
    exact iy active hu
  | read t key r p ih =>
    rw [lower] at hit
    have k := viaLog env (fun w => (p.eval e (bind a r w) (applyLog α s log)).outcome)
      (fun {x _} run => ih (remembers active r (x:=x) rfl) run) hit
    rw [plugged pin active] at k
    exact k
  | write t key x p ih =>
    simp only [lower,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨u,hu,rfl⟩ := hit
    have q := ih active hu
    rw [applyLog,Edit.loc,plugged pin active,plugged pin active] at q
    rw [Tree.eval,mode pin]
    cases ro : e.isStatic with
    | false =>
      simp only [Bool.false_eq_true,ite_false,ite_true]
      simpa only [Plan.eval,Report.attempt,ro,Bool.false_eq_true,ite_false,index] using q
    | true =>
      rw [ite_eq_right (by decide)]
      simp only [Plan.eval,Report.attempt,ro,ite_true]
      exact ⟨[],rfl,rfl⟩
  | digest xs r p ih =>
    rw [lower] at hit
    obtain ⟨x,look,step⟩ := Option.bind_eq_some_iff.mp hit
    have q := tried env look
    simp only [Query.value,List.map_map,Function.comp_def,plugged pin active] at q
    exact ih (remembers active r q) step
open Language Language.Packing

theorem realPins {e α} (pin : Pinned e α) : α = input α e := by
   funext i
   rw [input]
   split
   · rfl
   next h => exact pin.1 _ h

theorem padded {e α} (pin : Pinned e α) (len : e.input.length < 4)
   {x : Signal} (no : impossible x = true) : x.eval α = 0 := by
   unfold impossible at no
   split at no
   next k u =>
      rw [decide_eq_true_eq] at no
      rw [no.1,realPins pin]
      change Evm.eq k (Gate.selector e.input) = 0
      rw [eqTest,flagWord,ite_eq_right (fun held : k = Gate.selector e.input =>
        no.2 (by rw [held];exact Select.padded _ len))]
   cases no

theorem trim {e α} (pin : Pinned e α) (len : e.input.length < 4)
    (t : Tree) : (pruneShort t).eval α = t.eval α := by
    induction t with
    | halt => rfl
    | ask c x y left right =>
       rw [pruneShort,Tree.eval]
       split
       next h => rw [padded pin len h,ite_eq_left rfl,right]
       rw [Tree.eval,left,right]

theorem prefixMatch {e α} (pin : Pinned e α) (len : e.input.length < 2^256)
    (t : Tree) : (completePrefix t).eval α = t.eval α := by
    cases t
    case halt => rfl
    case ask c x y =>
      rw [completePrefix,Tree.eval,Tree.eval]
      by_cases h : c = Language.Width.Path.short
      · subst c
        have t : Language.Width.Path.short.eval α = flagWord (e.input.length < 4) := by
           rw [realPins pin]
           change Evm.lt (Series.w e.input.length) (4:Word) = _
           rw [ltTest,natWord _ len]
           rfl
        rw [ite_eq_left rfl,t,flagWord]
        split
        next short => rw [ite_eq_right (by decide),trim pin short,ite_eq_right (by decide)]
        rfl
      rw [ite_eq_right h]
open Language.Product (paired reduced universalChange observed reassembleLaw)
open Language.Flow (guarded compacted)

theorem polish {e α} (pin : Pinned e α) (len : e.input.length < 2^256)
    (hs : List Shape) (x : Tree) : (observed hs [] false x).eval α = x.eval α := by
   unfold observed
   rw [reassembleLaw]
   change ((((lastPass hs).thenDo compacted).thenDo guarded).transform
       (completePrefix ((installPass hs).transform x))).eval α = _
   rw [(((lastPass hs).thenDo compacted).thenDo guarded).law,prefixMatch pin len,(installPass hs).law]

theorem compareLaw {e α} (pin : Pinned e α) (len : e.input.length < 2^256)
    {x y hs} (h : Reaching.matchesAt hs x y = true) : x.eval α = y.eval α := by
   have use {q} (m : paired reduced hs [] false x q = true) :
       x.eval α = q.eval α := by
     unfold Language.Product.paired at m
     have eq := compared m α
     rw [reduced.law,reduced.law,polish pin len,polish pin len] at eq
     exact eq
   rw [Reaching.matchesAt,Bool.or_eq_true] at h
   exact h.elim use (fun branch => (use branch).trans (Reaching.lifted _ _))

def Equivalent (p q : Plan) : Prop :=
  ∀ (e : Env) (s : Store Word), e.input.length < 2^256 → p.invoke e s = q.invoke e s

def test (b : Book) (hs : List Shape) (p q : Plan) : Bool :=
   if valid b then
     match lower b p empty [],lower b q empty [] with
     | some x,some y => Reaching.matchesAt hs x y
     | _,_ => false
   else false

theorem proved {b hs p q} (ok : test b hs p q = true) : Equivalent p q := by
   unfold test at ok
   split at ok
   next good =>
     split at ok
     next x y px qy =>
       intro e s len
       obtain ⟨α,pin,live⟩ := existsValuation good s e
       have same := compareLaw pin len ok
       have zero : Represents α empty (fun _ => 0) := fun _ => rfl
       have left := lowered live pin zero px
       have right := lowered live pin zero qy
       rw [same] at left
       exact unique left right
     cases ok
   cases ok
def compare (hs : List Shape) (p q : Plan) :=
   test (discover q empty (discover p empty [])) hs p q

theorem checked {hs p q} (ok : compare hs p q = true) : Equivalent p q := proved ok

theorem transfer {m : Image} {code : Program} (safe : priceSafe m = true)
    {n p} (hit : extract m n = some p)
    (same : ∀ (e : Env) (s : Store Word), e.input.length < 2^256 →
       p.invoke e s = code e s) : Correct m code :=
  EffectTree.join safe fun c fee =>
     implements_congr (((inferred safe hit).2.2.2 c fee).2.1) same

/-- Equality is proved on open states; neither a compiler-supplied
    layout nor the existence of a satisfying prestate is assumed. -/
theorem exactCode {m : Image} {n q hs p}
    (safe : priceSafe m = true) (hit : extract m n = some q)
    (ok : compare hs p q = true) : Correct m p.invoke :=
  transfer safe hit (fun e s bound => (checked ok e s bound).symm)
end EffectTree
end LedgerVM

end
