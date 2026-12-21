import VerifiedCompiler.Effects.Log

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace EffectTree

/-! A write killed on every normal path can still be the only check
    of the CALL's write permission. Check the two obligations separately.
    No assumption about values at unrelated addresses is needed. -/

def inevitable : Plan → Bool
  | .finish _ => false
  | .branch _ x y => inevitable x && inevitable y
  | .read _ _ _ tail | .digest _ _ tail => inevitable tail
  | .write .. => true

def separate (side : Bool) (key : Signal) (t : Bool) (x : Signal) :=
   if side = t then
      match key,x with
      | .literal m,.literal n => decide (m ≠ n)
      | _,_ => false
   else true

def hidden (side : Bool) (key : Signal) : Plan → Bool
  | .finish .refuse | .finish (.panic _) => true
  | .finish (.give _) => false
  | .branch _ x y => hidden side key x && hidden side key y
  | .read t x r tail => separate side key t x && absent r key && hidden side key tail
  | .write t x _ tail => decide (t = side ∧ x = key) || hidden side key tail
  | .digest _ r tail => absent r key && hidden side key tail

theorem forced {e : Env} (ro : e.isStatic = true)
    {p} (hit : inevitable p = true) (a : Input) (s : Store Word) :
    (Plan.eval e p a s).outcome = .violation := by
  induction p generalizing a s with
  | finish => cases hit
  | branch g x y ix iy =>
    rw [inevitable,Bool.and_eq_true] at hit
    rw [Plan.eval]
    split
    · exact ix hit.1 _ _
    exact iy hit.2 _ _
  | read _ _ _ _ ih => exact ih hit _ _
  | digest _ _ _ ih => exact ih hit _ _
  | write =>
     rw [Plan.eval,Report.attempt,ite_eq_left ro]

theorem apart {t x u y} (h : separate t x u y = true) (a : Input) (e : Env) :
    index u y a e ≠ index t x a e := by
   intro same
   have eq := congrArg Prod.fst same
   change u = t at eq
   subst u
   simp only [separate,ite_true] at h
   cases x <;> cases y <;> try contradiction
   have d := congrArg Prod.snd same
   exact (of_decide_eq_true h) d.symm

theorem stableIndex {k : Signal} {r j} (ok : absent r k = true)
    (e : Env) (a : Input) (v : Word) :
    index j k (bind a r v) e = index j k a e := by
  rw [index,index,←instanceOf,rebase ok,instanceOf]

theorem swapWrites {l k : Loc} (d : l ≠ k) (s : Store Word) (x y : Word) :
    put (put s l x) k y = put (put s k y) l x := by
  funext i
  by_cases h : i = l
  · rw [h];simp [put,d]
  simp [put,h]

theorem shadow (s : Store Word) (l : Loc) (x y : Word) :
    put (put s l x) l y = put s l y := by
  funext i; by_cases h : i = l <;> simp [put,h]

theorem invisible {p t k} (dead : hidden t k p = true)
    (e : Env) (a : Input) (s : Store Word) (v : Word) :
    (p.eval e a (put s (index t k a e) v)).outcome = (p.eval e a s).outcome := by
   induction p generalizing a s with
   | finish x =>
     cases x
     · rfl
     · rfl
     cases dead
   | branch g x y ix iy =>
     rw [hidden,Bool.and_eq_true] at dead
     rw [Plan.eval,Plan.eval]
     split
     · exact ix dead.1 _ _
     exact iy dead.2 _ _
   | digest xs r u ih =>
     rw [hidden,Bool.and_eq_true] at dead
     have h := ih dead.2 (bind a r (hash xs a e)) s
     rw [stableIndex dead.1] at h
     exact h
   | read side x r u ih =>
     simp only [hidden,Bool.and_eq_true] at dead
     let l := index side x a e
     have unchanged : put s (index t k a e) v l = s l := ite_eq_right (apart dead.1.1 a e)
     simp only [Plan.eval,Report.touch,show index side x a e = l by rfl,unchanged]
     have h := ih dead.2 (bind a r (s l)) s
     rw [stableIndex dead.1.2] at h
     exact h
   | write side x y u ih =>
     simp only [hidden,Bool.or_eq_true,decide_eq_true_eq] at dead
     simp only [Plan.eval,Report.attempt]
     by_cases same : index t k a e = index side x a e
     · rw [same,shadow]
     have tail := dead.resolve_left (by rintro ⟨rfl,rfl⟩;exact same rfl)
     rw [swapWrites same,ih tail]
def remove (t : Bool) (key : Signal) (p : Plan) := inevitable p && hidden t key p

theorem drop (t : Bool) (key x : Signal) (tail : Plan) (ok : remove t key tail = true)
    (e : Env) (a : Input) (s : Store Word) :
    ((Plan.write t key x tail).eval e a s).outcome = (tail.eval e a s).outcome := by
  rw [remove,Bool.and_eq_true] at ok
  rw [Plan.eval,Report.attempt]
  split
  next ro => exact (forced ro ok.1 a s).symm
  exact invisible ok.2 _ _ _ _

def prune : Plan → Plan
  | .finish x => .finish x
  | .branch v y n => .branch v (prune y) (prune n)
  | .read t k r p => .read t k r (prune p)
  | .digest xs r p => .digest xs r (prune p)
  | .write t k x p =>
     let tail := prune p
     if remove t k tail then tail else .write t k x tail

theorem pruneLaw (p : Plan) (e : Env) (a : Input) (s : Store Word) :
    ((prune p).eval e a s).outcome = (p.eval e a s).outcome := by
  induction p generalizing a s with
  | finish => rfl
  | digest _ _ _ ih => exact ih _ _
  | read _ _ _ _ ih => exact ih _ _
  | branch v y n iy ino =>
     rw [prune,Plan.eval,Plan.eval]
     split
     · exact iy _ _
     exact ino _ _
  | write t key x tail ih =>
     have h : ((Plan.write t key x (prune tail)).eval e a s).outcome =
          ((Plan.write t key x tail).eval e a s).outcome := by
       simp only [Plan.eval,Report.attempt,ih]
     rw [prune]
     split
     next dead => exact (drop t key x _ dead e a s).symm.trans h
     exact h

theorem pruned (p : Plan) : Equivalent (prune p) p := fun e s _ => pruneLaw p e _ s
def SameOn (p q : Plan) := ∀ e a s,
   (p.eval e a s).outcome = (q.eval e a s).outcome

/-- Exact criterion when there is no value dependence, not just
    sufficiency of the syntactic inevitable test. A storage store that
    is followed by an arithmetic revert can still be observed. -/
theorem permissionIff {t k p} (x : Signal) (dead : hidden t k p = true) :
    SameOn (.write t k x p) p ↔
      ∀ e : Env, e.isStatic = true → ∀ a s, (p.eval e a s).outcome = .violation := by
   constructor
   · intro eq e mode a s
     have h := eq e a s
     rw [Plan.eval,Report.attempt,ite_eq_left mode] at h
     exact h.symm
   intro needs e a s
   rw [Plan.eval,Report.attempt]
   split
   next ro => exact (needs e ro a s).symm
   exact invisible dead _ _ _ _

theorem failureIsNotProtection (t : Bool) (k x n : Signal) (e : Env)
    (mode : e.isStatic = true) (a : Input) (s : Store Word) :
    ((Plan.write t k x (.finish (.panic n))).eval e a s).outcome = .violation ∧
    (Plan.eval e (.finish (.panic n)) a s).outcome = .failure (report (n.eval (input a e))) ∧
    remove t k (.finish (.panic n)) = false := by
   simp only [Plan.eval,Report.attempt,mode,ite_true]
   exact ⟨trivial,rfl,rfl⟩
end EffectTree
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace EffectTree

open Language Language.Packing
open Harvest.Driver (Proposal)

/-- Neither proposal availability nor the success of a validator
    is part of the domain. This test concerns physical limits only. -/
def artifact (src : Bytes) (p : Plan) :=
   assemble src (PlanEmit.layout p [] [] 0).piece

def fits (src : Bytes) (p : Plan) :=
   (PlanEmit.layout p [] [] 0).fits && priceSafe (artifact src p)

theorem compiles {src : Bytes} {p : Plan} (ok : fits src p = true) :
    Correct (artifact src p) p.invoke := by
   obtain ⟨fit,safe⟩ := (Bool.and_eq_true _ _).mp ok
   exact PlanEmit.correct fit safe

theorem transplant {m : Image} {p q : Plan} (h : Correct m p.invoke)
    (eq : Equivalent p q) : Correct m q.invoke :=
   ⟨h.1,h.2.1,h.2.2.1,fun c fee =>
     let a := h.2.2.2 c fee
     let opr := implements_congr a.2.1 eq
     let hist := deploys (m:=m) opr
     ⟨a.1,opr,hist,created a.1 hist⟩⟩

def optimized (s : Bytes) (p : Plan) :=
    if fits s (prune p) then artifact s (prune p) else artifact s p

theorem generated {s : Bytes} {p : Plan} (ok : fits s p = true) :
    (optimized s p).source = s ∧ Correct (optimized s p) p.invoke := by
   unfold optimized
   split
   next prunable => exact ⟨rfl,transplant (compiles prunable) (pruned p)⟩
   exact ⟨rfl,compiles ok⟩

def testImage (p : Plan) (n : Nat) (types : List Shape) (m : Image) : Bool :=
   priceSafe m && match extract m n with
   | none => false
   | some q => compare types p q || compare types (prune p) (prune q)

theorem accepted {p n types m} (h : testImage p n types m = true) :
    Correct m p.invoke := by
  unfold testImage at h
  obtain ⟨safe,ok⟩ := (Bool.and_eq_true _ _).mp h
  split at ok
  · contradiction
  next q hit =>
   rcases (Bool.or_eq_true _ _).mp ok with yes | after
   · exact exactCode safe hit yes
   refine transfer safe hit ?_
   intro e s bound
   rw [←pruned q e s bound,←pruned p e s bound]
   exact (checked after e s bound).symm

def prefer (s : Bytes) (p : Plan) (n : Nat) (types : List Shape) :
    List Proposal → Option Image
  | [] => none
  | x::xs =>
    let m := x.claim s
    if testImage p n types m then some m else prefer s p n types xs

theorem chosen {s p n types offers m} (h : prefer s p n types offers = some m) :
    m.source = s ∧ Correct m p.invoke ∧ ∃ x ∈ offers, m = x.claim s := by
  induction offers with
  | nil => contradiction
  | cons x xs ih =>
    simp only [prefer] at h
    split at h
    next pass =>
      cases h
      exact ⟨rfl,accepted pass,x,by simp,rfl⟩
    obtain ⟨a,b,y,c,d⟩ := ih h
    exact ⟨a,b,y,List.mem_cons_of_mem _ c,d⟩

/-- A statically verified frontend only has to prove agreement
    with a plan. It supplies no facts about the bytecode backend. -/
structure Front (α : Type) where
   parse : Bytes → Option α
   lower : α → Plan
   meaning : α → Program
   hints : α → List Shape
   law : ∀ s p, parse s = some p → ∀ (e : Env) (w : Store Word),
      e.input.length < 2^256 → (lower p).invoke e w = meaning p e w

variable {α : Type} (f : Front α)
def Domain (s : Bytes) := ∃ p, f.parse s = some p ∧ fits s (f.lower p) = true

def Preserves (m : Image) : Prop :=
   ∃ p, f.parse m.source = some p ∧ Correct m (f.meaning p)

def baseline (s : Bytes) : Option Image := do
   let p ← f.parse s
   guard (fits s (f.lower p))
   return optimized s (f.lower p)

def compile (s : Bytes) (n : Nat) (offers : List Proposal) : Option Image := do
   let p ← f.parse s
   guard (fits s (f.lower p))
   return (prefer s (f.lower p) n (f.hints p) offers).getD (optimized s (f.lower p))

theorem transport {s p m} (parseOK : f.parse s = some p)
    (same : m.source = s)
    (valid : Correct m (f.lower p).invoke) : Preserves f m := by
  refine ⟨p,same.symm ▸ parseOK,?_⟩
  refine ⟨valid.1, valid.2.1, valid.2.2.1,?_⟩
  intro c fee
  have a := valid.2.2.2 c fee
  have h := implements_congr a.2.1 (f.law s p parseOK)
  have hist := deploys (m:=m) h
  exact ⟨a.1,h,hist,created a.1 hist⟩

theorem outputs {s n offers m} (built : compile f s n offers = some m) :
    Domain f s ∧ m.source = s ∧ Preserves f m := by
   obtain ⟨p,src,rest⟩ := Option.bind_eq_some_iff.mp built
   obtain ⟨_,h,r⟩ := Option.bind_eq_some_iff.mp rest
   have ok : fits s (f.lower p) = true := by
      unfold guard at h
      split at h
      · assumption
      contradiction
   refine ⟨⟨p,src,ok⟩,?_⟩
   change some ((prefer s (f.lower p) n (f.hints p) offers).getD
     (optimized s (f.lower p))) = some m at r
   cases r
   cases choose : prefer s (f.lower p) n (f.hints p) offers with
   | none =>
      have a := generated ok
      exact ⟨a.1,transport f src a.1 a.2⟩
   | some y =>
      have a := chosen choose
      exact ⟨a.1,transport f src a.1 a.2.1⟩

theorem firstChoice {s n p} {x : Proposal} (xs : List Proposal)
    (ps : f.parse s = some p) (ok : fits s (f.lower p) = true)
    (hit : testImage (f.lower p) n (f.hints p) (x.claim s) = true) :
    compile f s n (x::xs) = some (x.claim s) ∧ Preserves f (x.claim s) := by
   have out : compile f s n (x::xs) = some (x.claim s) := by
     simp [compile,ps,ok,guard,prefer,hit]
   exact ⟨out,(outputs f out).2.2⟩

/-- Totality and semantic correctness for all valid sources, any
    fuel and an arbitrary finite sequence of untrusted alternatives.
    A rejected optimizer cannot cause compilation to fail. -/
def Guarantee : Prop :=
  (∀ s n offers, Domain f s ↔ ∃ m, compile f s n offers = some m) ∧
  (∀ s n offers m, compile f s n offers = some m →
     Domain f s ∧ m.source = s ∧ Preserves f m) ∧
  (∀ s n offers p, f.parse s = some p →
      prefer s (f.lower p) n (f.hints p) offers = none →
        compile f s n offers = baseline f s) ∧
  (∀ s n offers p m, f.parse s = some p → fits s (f.lower p) = true →
      prefer s (f.lower p) n (f.hints p) offers = some m →
      compile f s n offers = some m ∧ Preserves f m ∧ ∃ x ∈ offers, m = x.claim s)

theorem every : Guarantee f := by
  refine ⟨?_,fun _ _ _ _ => outputs f,?_,?_⟩
  · intro s n offers
    constructor
    · rintro ⟨p,ps,ok⟩
      simp [compile,ps,guard,ok]
    · rintro ⟨m,hit⟩
      exact (outputs f hit).1
  · intro s n offers p parsed nope
    simp [compile,baseline,parsed,nope]
  intro s n offers p m parsed ok hit
  have out : compile f s n offers = some m := by simp [compile,parsed,guard,ok,hit]
  exact ⟨out,(outputs f out).2.2,(chosen hit).2.2⟩

def Generated (m : Image) := Domain f m.source ∧ baseline f m.source = some m ∧ Preserves f m

def wasCompiled (m : Image) :=
  match baseline f m.source with
  | some out => Sealed.identical out m
  | none => false

theorem cameFrom {m : Image} (ok : wasCompiled f m = true) : Generated f m := by
  unfold wasCompiled at ok
  split at ok
  next b cut =>
     cases Sealed.exactBytes.mp ok
     have out : compile f m.source 0 [] = some m := by
        simpa only [compile,prefer,Option.getD_none,baseline] using cut
     obtain ⟨dom,_,law⟩ := outputs f out
     exact ⟨dom,cut,law⟩
  contradiction

def judge (m : Image) (n : Nat) :=
   match f.parse m.source with
   | some p => testImage (f.lower p) n (f.hints p) m
   | none => false

theorem validated {m n} (ok : judge f m n = true) : Preserves f m := by
   unfold judge at ok
   split at ok
   next p src => exact transport f src rfl (accepted ok)
   contradiction

def Row (src : Bytes) (own : Proposal) (modes : List Proposal) (n : Nat) :=
    Generated f (own.claim src) ∧
      ∀ proposal ∈ modes, judge f (proposal.claim src) n = true ∧
        Preserves f (proposal.claim src) ∧ ∀ rest,
        compile f src n (proposal::rest) = some (proposal.claim src)

theorem together {src own modes n}
    (localCode : wasCompiled f (Proposal.claim own src) = true)
    (fresh : ∀ p ∈ modes, judge f (Proposal.claim p src) n = true) :
    Row f src own modes n := by
  have good := cameFrom f localCode
  obtain ⟨p,ps,ok⟩ := good.1
  change f.parse src = some p at ps
  refine ⟨good,?_⟩
  intro b mem
  have hit := fresh b mem
  refine ⟨hit,validated f hit,?_⟩
  intro rest
  unfold judge at hit
  change (match f.parse src with
        | some q => testImage (f.lower q) n (f.hints q) (b.claim src)
        | none => false) = true at hit
  rw [ps] at hit
  exact (firstChoice f (x:=b) rest ps ok hit).1
end EffectTree
end LedgerVM

end
