import VerifiedCompiler.Effects.Offsets

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace CheckedChoice

open EffectTree
open Language (priceSafe)
open Harvest.Driver (Proposal)

variable {α : Type} (f : Front α)

/-- A second independent path to accept a candidate. The only
    additional rewrites are applied *after* proving the extracted
    program for the actual proposed bytes. -/
def agrees (src : Bytes) (p q : Plan) :=
   let hs := hintsFor f src
   EffectTree.compare hs p q || Offsets.agree hs p q

def judge (m : Image) (n : Nat) :=
   priceSafe m && match program f m.source, extract m n with
   | some p,some q => agrees f m.source p q
   | _,_ => false

theorem certified {m n} (ok : judge f m n = true) : Preserves f m := by
   obtain ⟨safe,test⟩ := (Bool.and_eq_true _ _).mp ok
   split at test
   next p q ps target =>
     obtain ⟨a,src,h⟩ := Option.bind_eq_some_iff.mp ps
     cases h
     refine transport f src rfl ?_
     rcases (Bool.or_eq_true _ _).mp test with x|y
     · exact exactCode safe target x
     refine transfer safe target ?_
     intro e s len
     exact (Offsets.exactMatch y e s len).symm
   cases test

theorem composed {m : Image} {n p q}
    (ok : priceSafe m = true)
    (source : program f m.source = some p)
    (native : extract m n = some q)
    (same : agrees f m.source p q = true) : judge f m n = true := by
   simp only [judge,source,native,ok,same,Bool.true_and]

/-- Priority is in the order given by the caller. A missing proof
    causes rejection of this option, not the source program. -/
def pick (s : Bytes) (n : Nat) : List Proposal → Option Image
  | [] => none
  | x::xs =>
    let m := x.claim s
    if judge f m n then some m else pick s n xs

theorem accepts {s n xs m} (h : pick f s n xs = some m) :
    m.source = s ∧ Preserves f m ∧ ∃ x ∈ xs, m = x.claim s := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [pick] at h
    split at h
    next pass =>
      cases h
      exact ⟨rfl,certified f pass,x,by simp,rfl⟩
    obtain ⟨a,b,y,c,d⟩ := ih h
    exact ⟨a,b,y,List.mem_cons_of_mem _ c,d⟩
def build (src : Bytes) (n : Nat) (offers : List Proposal) : Option Image := do
   let generated ← baseline f src
   return (pick f src n offers).getD generated

theorem emits {s n xs m} (ok : build f s n xs = some m) :
    Domain f s ∧ m.source = s ∧ Preserves f m := by
   obtain ⟨b,out,eq⟩ := Option.bind_eq_some_iff.mp ok
   have original : EffectTree.compile f s 0 [] = some b := by
     simpa only [EffectTree.compile,EffectTree.prefer,Option.getD_none,baseline] using out
   obtain ⟨dom,src,valid⟩ := outputs f original
   change some ((pick f s n xs).getD b) = _ at eq
   cases eq
   cases choice : pick f s n xs with
   | none => exact ⟨dom,src,valid⟩
   | some img => exact ⟨dom,(accepts f choice).1,(accepts f choice).2.1⟩

def Complete : Prop :=
  (∀ s n xs, Domain f s ↔ ∃ m, build f s n xs = some m) ∧
  (∀ s n xs m, build f s n xs = some m → Domain f s ∧ m.source = s ∧ Preserves f m) ∧
  (∀ s n xs, pick f s n xs = none → build f s n xs = baseline f s) ∧
  (∀ s n xs m, Domain f s → pick f s n xs = some m →
      build f s n xs = some m ∧ Preserves f m ∧ ∃ x ∈ xs, m = x.claim s)

theorem built {s} (dom : Domain f s) : ∃ b, baseline f s = some b := by
    obtain ⟨a,ps,ok⟩ := dom
    simp [baseline,ps,ok,guard]

theorem every : Complete f := by
  refine ⟨?_,fun _ _ _ _ => emits f,?_,?_⟩
  · intro s n xs
    constructor
    · intro h
      obtain ⟨b,compiled⟩ := built f h
      simp [build,compiled]
    · rintro ⟨m,hit⟩
      exact (emits f hit).1
  · intro s n xs nope
    simp only [build,nope,Option.getD_none]
    cases baseline f s <;> rfl
  intro s n xs m dom hit
  obtain ⟨b,compiled⟩ := built f dom
  exact ⟨by simp [build,compiled,hit],(accepts f hit).2⟩

def Images (b : Collection) :=
    Generated f (b.generated.claim b.file) ∧
    ∀ q ∈ b.offers, judge f (q.claim b.file) 800 = true ∧
      Preserves f (q.claim b.file) ∧
      ∀ rest, build f b.file 800 (q::rest) = some (q.claim b.file)

def Included (bs : List Collection) := ∀ b ∈ bs, Images f b

theorem first {b : Collection} (own : wasCompiled f (b.generated.claim b.file) = true)
    (p : judge f (b.plain.claim b.file) 800 = true)
    (g : judge f (b.gas.claim b.file) 800 = true)
    (s : judge f (b.size.claim b.file) 800 = true) :
    Included f [b] := by
  intro row h
  cases List.mem_singleton.mp h
  have o := cameFrom f own
  refine ⟨o,?_⟩
  intro q mem
  have pass : judge f (q.claim b.file) 800 = true := by
    simp only [Collection.offers,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact p
    · exact g
    exact s
  refine ⟨pass,certified f pass,?_⟩
  intro more
  exact ((every f).2.2.2 b.file 800 (q::more) (q.claim b.file) o.1 (by simp [pick,pass])).1

theorem appendSets {a b} (x : Included f a) (y : Included f b) : Included f (a++b) :=
  fun k h => (List.mem_append.mp h).elim (x k) (y k)

theorem allOutputs {bs} (h : Included f bs) : ∀ b ∈ bs, Domain f b.file ∧
    ∀ x ∈ b.generated :: b.offers, Preserves f (x.claim b.file) := by
   intro b present
   obtain ⟨localCode,others⟩ := h b present
   refine ⟨localCode.1,?_⟩
   intro x mem
   cases List.mem_cons.mp mem with
   | inl k => cases k; exact localCode.2.2
   | inr k => exact (others _ k).2.1
end CheckedChoice
end LedgerVM

end
