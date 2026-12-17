import VerifiedCompiler.Validation.Choice

set_option Elab.async false

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! Linear jump proof. Skip the entire immediate of a PUSH, exactly as
    the bytecode decoder does, without re-reading the code from position
    zero for every instruction in the prefix. -/
namespace Locate
open Align (Aligned)

def search : Nat → Nat → Bytes → Bool
  | 0,_,_ | _,_,[] => false
  | _+1,0,b::_ => b == 0x5b
  | fuel+1,n+1,b::bs =>
     let k := Align.skip b
     decide (k ≤ n) && search fuel (n-k) (bs.drop k)

theorem comesFrom {fuel d code} (ok : search fuel d code = true) :
    ∃ pre suffix : Bytes, code = pre ++ 0x5b::suffix ∧ pre.length = d ∧ Aligned pre := by
  induction fuel generalizing d code with
  | zero => contradiction
  | succ fuel ih =>
    cases code with
    | nil => simp [search] at ok
    | cons b bs =>
      cases d with
      | zero =>
        rw [search] at ok
        have e : b = 0x5b := eq_of_beq ok
        exact ⟨[],bs,by rw [e];rfl,rfl,Align.empty⟩
      | succ d =>
        rw [search] at ok
        obtain ⟨bound,later⟩ := (Bool.and_eq_true _ _).mp ok
        have fit := of_decide_eq_true bound
        obtain ⟨lead,suffix,e,len,safe⟩ := ih later
        have room : Align.skip b ≤ bs.length := by
          have k := congrArg List.length e
          simp only [List.length_drop,List.length_append,List.length_cons] at k
          omega
        have next : Align.skip b = (bs.take (Align.skip b)).length := by
          rw [List.length_take,Nat.min_eq_left room]
        refine ⟨(b :: bs.take (Align.skip b)) ++ lead,suffix,?_,?_,(Align.one b _ next).join safe⟩
        · simp only [List.cons_append,List.append_assoc,←e,List.take_append_drop]
        simp only [List.length_append,List.length_cons,len,←next]
        omega

def redirect (bytes : Bytes) (s : Stack) (fee : Nat) (d : Word) : Option Move :=
    if search (d.toNat+1) d.toNat bytes then
      some ⟨⟨bytes.take d.toNat,bytes.drop d.toNat,s⟩,fee⟩
    else none

theorem issued {code s g d t} (h : redirect code s g d = some t) :
    transfer code s g d = some t := by
  unfold redirect at h
  split at h
  next ok =>
    obtain ⟨pre,suffix,rfl,len,safe⟩ := comesFrom ok
    rw [transfer, ite_eq_left ⟨by rw [List.length_append,len];omega,Align.target _ _ _ safe len.symm⟩]
    exact h
  contradiction

def redirected (q : Cursor) : Option Move := do
   let .literal d::s := q.stk | none
   guard (s.length+1 ≤ 1024)
   redirect (q.pre ++ q.post) s 8 d

def linear (m : Machine) : Option Edge :=
  if m.atPC.post.head? = some 0x56 then
    (redirected m.atPC).map (liftEdge m.output)
  else march m

def choice (q : Cursor) : Option Harvest.Fork := do
  let op::rest := q.post | none
  guard (op = 0x57)
  let .literal d::b::s := q.stk | none
  guard (s.length+2 ≤ 1024)
  let yes ← redirect (q.pre++q.post) s 10 d
  return ⟨b,yes,⟨⟨q.pre++[op],rest,s⟩,10⟩⟩

theorem samePath {m : Machine} {y} (h : linear m = some y) : march m = some y := by
  unfold linear at h
  split at h
  next eq =>
    obtain ⟨⟨pre,_|⟨op,rest⟩,stk⟩,out⟩ := m
    · contradiction
    change some op = some (0x56 : Byte) at eq
    cases eq
    obtain ⟨z,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    have reached : advance ⟨pre,0x56::rest,stk⟩ = some z := by
      simp only [redirected,guard,Option.bind_eq_bind,Option.pure_def] at ok
      split at ok
      next s t u =>
        split at ok
        next fit =>
          simp only [advance,ite_true,guard,fit,Option.bind_eq_bind,Option.pure_def,
            Option.bind_some]
          exact issued ok
        contradiction
      contradiction
    simp only [march,reached]
  exact h

theorem forked {q : Cursor} {r} (h : choice q = some r) :
    targets q = some r ∧ ∀ s, march ⟨q,s⟩ = none := by
  obtain ⟨pre,_|⟨op,rest⟩,stk⟩ := q
  · contradiction
  simp only [choice,guard,Option.bind_eq_bind,Option.pure_def] at h
  split at h
  next imp =>
    subst op
    refine ⟨?_,fun s => rfl⟩
    simp only [Option.bind_some] at h
    split at h
    next =>
      split at h
      next fit =>
        simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at h
        obtain ⟨v,ok,rfl⟩ := h
        simp only [targets,guard,ite_true,Option.bind_eq_bind,Option.pure_def,
          Option.bind_some,fit,issued ok]
      contradiction
    contradiction
  contradiction

def follow : Nat → Machine → Option Summary
  | 0,m => (recognized m).map Summary.one
  | n+1,m =>
    match recognized m with
    | some x => some (.one x)
    | none =>
      match linear m with
      | some edge => (follow n edge.next).map (Summary.more edge.gas)
      | none => do onFork (follow n) m.output (← choice m.atPC)

theorem liftBranches {u v : Machine → Option Summary} {s r x}
    (cut : ∀ {m z}, u m = some z → v m = some z)
    (h : onFork u s r = some x) : onFork v s r = some x := by
  have hit {y : Summary} {p : Move}
       (ok : (u ⟨p.point,s⟩).map (Summary.more p.cost) = some y) :
       (v ⟨p.point,s⟩).map (Summary.more p.cost) = some y := by
     obtain ⟨b,eq,rfl⟩ := Option.map_eq_some_iff.mp ok
     rw [cut eq];rfl
  simp only [onFork] at h ⊢
  cases j : fixed r.guard <;> rw [j] at h
  case some b => cases b <;> exact hit h
  case none =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h ⊢
    obtain ⟨l,hl,t,ht,rfl⟩ := h
    exact ⟨l,hit hl,t,hit ht,rfl⟩

theorem refines {n m x} (h : follow n m = some x) : walk n m = some x := by
  induction n generalizing m x with
  | zero => exact h
  | succ n ih =>
    rw [follow] at h
    rw [walk]
    cases hi : recognized m with
    | some p => rw [hi] at h; exact h
    | none =>
      rw [hi] at h
      cases e : linear m with
      | some edge =>
        rw [e] at h
        obtain ⟨s,ok,rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [samePath e,ih ok,Option.map_some]
      | none =>
        rw [e] at h
        obtain ⟨r,ok,done⟩ := Option.bind_eq_some_iff.mp h
        have eq : march m = none := (forked ok).2 m.output
        rw [eq]
        simp only [(forked ok).1,Option.bind_eq_bind,Option.bind_some]
        exact liftBranches (@ih) done
end Locate

def verifyFast (n j : Nat) (m : Image) : Bool :=
  match WordVM.Reader.parse m.source with
  | none => false
  | some p =>
    !p.methods.isEmpty && decide p.lower.keys.Nodup && FromSource.accepts p.lower &&
    m.target.valid && decide (m.target.required < 2^64 ∧ m.reserve.gas < 2^64) &&
    match Locate.follow n (root m.target.code) with
    | none => false
    | some s => decide (s.bound.gas ≤ m.reserve.gas ∧ s.bound.steps ≤ m.reserve.steps) &&
        agrees j (FromSource.contract p.lower) s.tree

theorem fastEq {n j m} (h : verifyFast n j m = true) : verify n j m = true := by
  unfold verifyFast at h
  unfold verify
  cases p : WordVM.Reader.parse m.source with
  | none => rw [p] at h;contradiction
  | some r =>
    rw [p] at h
    cases z : Locate.follow n (root m.target.code) with
    | none =>
      rw [z] at h
      simp at h
    | some x =>
      rw [z] at h
      rw [infer,Locate.refines z]
      exact h

theorem fastValid {n j m} (h : verifyFast n j m = true) : Certified m :=
    correct (fastEq h)

end Harvest

end

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! A cut is a supplied, untrusted intermediate normal form. Both
    equations producing it are checked independently and then composed.
    It must equal the whole symbolic tree, including every failure case. -/
deriving instance DecidableEq for Harvest.Exit
deriving instance DecidableEq for Harvest.Tree

namespace Cut
def front (s : Bytes) : Option Tree := do
   let p ← WordVM.Reader.parse s
   guard (!p.methods.isEmpty && decide p.lower.keys.Nodup && FromSource.accepts p.lower)
   return FromSource.contract p.lower

def back (n : Nat) (m : Image) : Option Tree := do
   guard (m.target.valid && decide (m.target.required < 2^64 ∧ m.reserve.gas < 2^64))
   let x ← Locate.follow n (root m.target.code)
   guard (x.bound.gas ≤ m.reserve.gas ∧ x.bound.steps ≤ m.reserve.steps)
   return x.tree

theorem bind {m : Image} {n j : Nat} {left right : Tree}
    (s : front m.source = some left) (b : back n m = some right)
    (paired : agrees j left right = true) :
    verifyFast n j m = true := by
  simp only [front,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at s
  obtain ⟨p,parsed,ok⟩ := s
  split at ok
  next good =>
    obtain ⟨_,_,eq⟩ := ok;cases eq
    simp only [back,guard,Option.bind_eq_bind,Option.pure_def] at b
    split at b
    next valid =>
      simp only [Option.bind_some,Option.bind_eq_some_iff] at b
      obtain ⟨q,res,done⟩ := b
      split at done
      next costs =>
        obtain ⟨_,_,eq⟩ := done;cases eq
        obtain ⟨v,z⟩ := (Bool.and_eq_true _ _).mp valid
        simp only [verifyFast,parsed,good,res,v,z,costs,paired,Bool.and_true]
        decide
      obtain ⟨_,f,_⟩ := done;contradiction
    contradiction
  obtain ⟨_,f,_⟩ := ok;contradiction

theorem checked {m n j left right}
    (s : front (Image.source m) = some left) (b : back n m = some right)
    (eq : agrees j left right = true) : Certified m :=
  fastValid (bind s b eq)

end Cut
end Harvest

end

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! A consumer supplies its own complete image. No mutable digest is
    authoritative. A verified image is usable at the independently
    requested source, init, runtime and both runtime reserves. -/
namespace Sealed

def identical (x y : Image) : Bool :=
    x.source == y.source && x.target.init == y.target.init &&
    x.target.code == y.target.code && x.reserve.gas == y.reserve.gas &&
    x.reserve.steps == y.reserve.steps

theorem exactBytes {x y} : identical x y = true ↔ x = y := by
   rcases x with ⟨s,⟨i,b⟩,⟨g,t⟩⟩
   rcases y with ⟨r,⟨j,c⟩,⟨h,u⟩⟩
   simp [identical, and_assoc]

def check (wanted sent : Image) (n j : Nat) : Bool :=
  identical wanted sent && verifyFast n j sent

theorem bound {x y n j} (ok : check x y n j = true) :
    x = y ∧ Certified x := by
  obtain ⟨h,v⟩ := (Bool.and_eq_true _ _).mp ok
  have eq := exactBytes.mp h
  exact ⟨eq,eq.symm ▸ fastValid v⟩

def checkpoint : Journal :=
  Found.mark Found.initial (Found.creator Found.initial Found.root) Found.sampleAddress

def entry (cfg : Config) (m : Image) : MessageOutcome :=
  m.target.deposit cfg checkpoint Found.sampleAddress m.target.required

def FromEmpty (cfg : Config) (m : Image) : Prop :=
  let a := Found.sampleAddress
  let w := (entry cfg m).world
  a ≠ 0 ∧
  executeCreation (run 10 cfg) cfg Found.initial Found.root none 0
     m.target.init m.target.required = .ok (entry cfg m) ∧
  (account w a).code = m.target.code ∧
  (account w a).storage = [] ∧ (account w a).transient = [] ∧
  ∃ p, WordVM.Reader.parse m.source = some p ∧ p.methods ≠ [] ∧
    ∀ d ∈ p.methods, ∀ (xs : List Word), xs.length = d.inputs →
      let e := {Found.root with address:=a,codeAddress:=a,depth:=0,input:=d.encode xs}
      ∃ r, Persistent.invoke cfg m.reserve.steps m.reserve.gas w e = .ok r ∧
           Complete w (response (d.eval (values xs))) m.reserve m.reserve.gas r

theorem inhabits {m : Image} (cert : Certified m) {cfg} (sch : Schedule cfg) :
    FromEmpty cfg m := by
  obtain ⟨p,ps,nonempty,_,_,_,_,create,_,all,_⟩ := cert cfg sch
  obtain ⟨free,loc,nz,valid⟩ := Found.ready []
  have addr : Found.named (Found.creator Found.initial Found.root) none m.target.init =
      Found.sampleAddress := loc
  rw [loc] at nz valid
  have ok := create Found.initial Found.root none 0 m.target.required 10 (Nat.le_refl _) (Nat.le_refl _)
  simp only [Pair.prediction,free,addr,valid,Bool.false_eq_true,ite_false,ite_true] at ok
  obtain ⟨live,store,temp⟩ := m.target.installed cfg checkpoint Found.sampleAddress m.target.required
  refine ⟨nz,ok,live.1,store,temp,p,ps,nonempty,?_⟩
  intro d mem xs ar
  exact all d mem xs ar (entry cfg m).world
     {Found.root with address:=Found.sampleAddress,codeAddress:=Found.sampleAddress,depth:=0} live.1

theorem refuses {x y : Image} (bad :
    x.source ≠ y.source ∨ x.target.init ≠ y.target.init ∨
    x.target.code ≠ y.target.code ∨ x.reserve.gas ≠ y.reserve.gas ∨
    x.reserve.steps ≠ y.reserve.steps) (n j : Nat) :
    check x y n j = false := by
  cases test : check x y n j
  · rfl
  have := (bound test).1
  subst y
  simp at bad

theorem recorded {x : Image} (cert : Certified x) (y : Image) (ok : identical x y = true) :
    y = x ∧ Certified y ∧ ∀ cfg, Schedule cfg → FromEmpty cfg y := by
  cases exactBytes.mp ok
  exact ⟨rfl,cert,fun _ k => inhabits cert k⟩

end Sealed
end Harvest

end
