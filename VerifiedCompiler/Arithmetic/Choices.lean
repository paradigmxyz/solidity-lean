import VerifiedCompiler.Arithmetic.Shifts

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Width
open WordVM FromSource
namespace Path

/-! A strict translation checker and a separately named, productive
compiler. A failed proposal never receives credit for fallback bytes.
The recipe, layout, hints, budgets and proof-search bounds are untrusted. -/

inductive Route where
    | plain | sliced | ordered (pad : Bool)

def Route.pick : Route → Selection
    | .plain => numeric false
    | .sliced => numeric true
    | .ordered pad => routes pad

structure Recipe where
    route : Route
    slots : Layout
    hints : List Shape
    steps : Nat
    depth : Nat

def Recipe.compare (p : Recipe) : Tree → Tree → Bool :=
  match p.route with
  | .plain => compatible p.hints p.depth
  | .sliced => relation p.hints p.depth
  | .ordered _ => established p.hints p.depth

def check (p : Recipe) (m : Image) : Bool :=
    match sourceTree (target p.route.pick) m.source p.slots,nativeTree m p.slots p.steps with
    | some x,some y => p.compare x y
    | _,_ => false

theorem stepsOK (p : Recipe) {m : Image} {x y : Tree}
    (front : sourceTree (target p.route.pick) m.source p.slots = some x)
    (code : nativeTree m p.slots p.steps = some y)
    (same : p.compare x y = true) :
    check p m = true := by
   rw [check,front,code]
   exact same

theorem valid {p : Recipe} {m : Image} (ok : check p m = true) :
    Preserves sourceModel m := by
    unfold check at ok
    split at ok
    next x y parsed covered =>
       rcases p with ⟨route,l,h,n,j⟩
       cases route
       · exact approveTrace (numeric false) (hints:=h) (depth:=j) parsed covered ok
       · exact matchesCode (numeric true) (hints:=h) (depth:=j) parsed covered ok
       next mask => exact orderCert (routes mask) (hints:=h) (depth:=j) parsed covered ok
    contradiction

def pinned (p : Recipe) (expected offered : Image) : Bool :=
   Sealed.identical expected offered && check p offered

theorem binds {p : Recipe} {expected offered : Image} (ok : pinned p expected offered = true) :
    expected = offered ∧ Preserves sourceModel expected := by
   obtain ⟨same,yes⟩ := (Bool.and_eq_true _ _).mp ok
   cases Sealed.exactBytes.mp same
   exact ⟨rfl,valid yes⟩
/-- No recipe, alternate creation prefix, or larger budget can turn
a proved observable disagreement into a successful translation. -/
theorem rejectEvery {m e x y} (bad : Loss sourceModel m e x y)
    (p : Recipe) (opening : Bytes) (bound : Budget) :
    check p ⟨m.source,⟨opening,m.target.code⟩,bound⟩ = false := by
   cases how : check p ⟨m.source,⟨opening,m.target.code⟩,bound⟩
   · rfl
   exact False.elim (disjoint bad (other:=⟨m.source,⟨opening,m.target.code⟩,bound⟩)
       rfl (valid how) rfl)

structure Offer where
   proposal : Harvest.Driver.Proposal
   tactic : Recipe

def submit (profile : Recipe) (m : Image) : Offer :=
   ⟨⟨m.target,m.reserve⟩,profile⟩

/-- The strict mode is the only one that credits a native image. -/
def strict (s : Bytes) : List Offer → Option Image
   | [] => none
   | o::os =>
       let m := o.proposal.claim s
       if check o.tactic m then some m else strict s os

def Appears (s : Bytes) (os : List Offer) (m : Image) : Prop :=
    ∃ o ∈ os, o.proposal.claim s = m ∧ check o.tactic m = true

theorem chosenNative {s os m} (h : strict s os = some m) :
    m.source = s ∧ Preserves sourceModel m ∧ Appears s os m := by
    induction os with
    | nil => contradiction
    | cons o os ih =>
      simp only [strict] at h
      split at h
      next ok =>
        cases h
        exact ⟨rfl,valid ok,o,List.mem_cons_self,rfl,ok⟩
      obtain ⟨a,b,q,hq,qm,validq⟩ := ih h
      exact ⟨a,b,q,List.mem_cons_of_mem _ hq,qm,validq⟩

theorem absent {s os} : strict s os = none ↔ ¬ ∃ m, Appears s os m := by
    constructor
    · rintro out ⟨m,o,member,rfl,yes⟩
      induction os with
      | nil => cases member
      | cons a os ih =>
         simp only [strict] at out
         split at out
         · contradiction
         next no =>
           rcases List.mem_cons.mp member with rfl|tail
           · exact no yes
           exact ih out tail
    intro none
    cases h : strict s os with
    | some m => exact False.elim (none ⟨m,(chosenNative h).2.2⟩)
    | none => rfl
/-- Even when the two byte sequences happen to be identical the
driver reports which proof it used. No fallback on a request for strict. -/
inductive Provenance where
   | checked | emitted

def generateImage (s : Bytes) (os : List Offer) : Option (Provenance × Image) :=
    match strict s os with
    | some m => some (.checked,m)
    | none => (baseline arithmetic s).map fun m => (.emitted,m)

def InScope (s : Bytes) (os : List Offer) :=
   Domain arithmetic s ∨ ∃ m, Appears s os m

def Origin (s : Bytes) (os : List Offer) (m : Image) : Provenance → Prop
   | .checked => strict s os = some m ∧ Appears s os m
   | .emitted => strict s os = none ∧ baseline arithmetic s = some m

theorem soundChoice {s os kind m} (hit : generateImage s os = some (kind,m)) :
   m.source = s ∧ Preserves sourceModel m ∧ Origin s os m kind := by
   unfold generateImage at hit;split at hit
   next q ok =>
     cases hit
     obtain ⟨hs,hv,ho⟩ := chosenNative ok
     exact ⟨hs,hv,ok,ho⟩
   next no =>
     obtain ⟨old,emitted,eq⟩ := Option.map_eq_some_iff.mp hit
     cases eq
     obtain ⟨_,hs,hv⟩ := issued arithmetic emitted
     exact ⟨hs,hv,no,emitted⟩

theorem any (s : Bytes) (os : List Offer) :
    InScope s os ↔ ∃ kind m, generateImage s os = some (kind,m) ∧
            m.source = s ∧ Preserves sourceModel m := by
    constructor
    · intro h
      cases got : strict s os with
      | some m =>
        have hit : generateImage s os = some (.checked,m) := by rw [generateImage,got]
        exact ⟨_,_,hit,(soundChoice hit).1,(soundChoice hit).2.1⟩
      | none =>
        obtain ⟨m,ok⟩ := total arithmetic (h.resolve_right (absent.mp got))
        have hit : generateImage s os = some (.emitted,m) := by rw [generateImage,got,ok];rfl
        exact ⟨_,_,hit,(soundChoice hit).1,(soundChoice hit).2.1⟩
    rintro ⟨kind,m,h,_,_⟩
    have src := (soundChoice h).2.2
    cases kind
    · exact Or.inr ⟨m,src.2⟩
    exact Or.inl (issued arithmetic src.2).1

def Offered (p : Recipe) (m : Image) : Prop :=
    check p m = true ∧ pinned p m m = true ∧
    ∀ os, strict m.source (submit p m::os) = some m ∧
           generateImage m.source (submit p m::os) = some (.checked,m)

theorem useFirst {p : Recipe} {m : Image} (ok : check p m = true) : Offered p m := by
    refine ⟨ok,(Bool.and_eq_true _ _).mpr ⟨Sealed.exactBytes.mpr rfl,ok⟩,?_⟩
    intro os
    have hit : strict m.source (submit p m::os) = some m := by
       change (if check p m then some m else strict m.source os) = some m
       rw [ite_eq_left ok]
    exact ⟨hit,by rw [generateImage,hit]⟩
def Earned (m : Image) :=
   (∃ p, Offered p m) ∧ Preserves sourceModel m

theorem via (m : Image) (p : Recipe) {x y : Tree}
    (front : sourceTree (target p.route.pick) m.source p.slots = some x)
    (code : nativeTree m p.slots p.steps = some y)
    (same : p.compare x y = true)
    (proof : Preserves sourceModel m) : Earned m :=
   ⟨⟨p,useFirst (stepsOK p front code same)⟩,proof⟩

def CorrectDriver : Prop :=
    (∀ s os kind m, generateImage s os = some (kind,m) →
        m.source = s ∧ Preserves sourceModel m ∧ Origin s os m kind) ∧
    (∀ s os, InScope s os ↔ ∃ kind m, generateImage s os = some (kind,m) ∧
            m.source = s ∧ Preserves sourceModel m) ∧
    (∀ s os, strict s os = none ↔ ¬ ∃ m, Appears s os m) ∧
    (∀ s os m, strict s os = some m →
        m.source = s ∧ Preserves sourceModel m ∧ Appears s os m) ∧
    (∀ p m m', pinned p m m' = true → m = m' ∧ Preserves sourceModel m) ∧
    (∀ m e x y, Loss sourceModel m e x y → ∀ p opening bound,
         check p ⟨m.source,⟨opening,m.target.code⟩,bound⟩ = false)

theorem driverOK : CorrectDriver :=
    ⟨fun _ _ _ _ h => soundChoice h,any,fun _ _ => absent,fun _ _ _ h => chosenNative h,
      fun _ _ _ h => binds h,fun _ _ _ _ bad => rejectEvery bad⟩
end Path
end Width
end Language
end LedgerVM

end
