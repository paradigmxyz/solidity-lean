import VerifiedCompiler.State.Assembly

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language

/-! The acceptance statement is independent of the symbolic domain.
    A frontend supplies a literal source reader and the meaning of each
    decoded declaration. A proof must cover the complete dispatcher plus
    every source port individually. No port can have an empty domain. -/

abbrev Eval := Env → Store Word → Behavior
structure Port where
  label : Twin.Tag
  use : List Word → Prop
  body : Bool → Input → Store Word → Behavior

structure Model where
  layout : Layout
  ports : List Port
  meaning : Eval

def portCall (p : Port) (xs : List Word) (e : Env) : Env :=
   {e with input:=wire p.label xs,value:=0}

def Model.Protocol (d : Model) : Prop :=
   d.layout.Valid ∧ d.ports ≠ [] ∧ (d.ports.map (·.label.key)).Nodup ∧
   Local d.layout d.meaning ∧
   ∀ p ∈ d.ports, (∃ xs, p.use xs) ∧
     ∀ xs, p.use xs → (wire p.label xs).length < 2^256 ∧
       ∀ e s, d.meaning (portCall p xs e) s = p.body e.isStatic (values xs) s

open Persistent (invoke ready)
def Complete (c : Config) (m : Image) (d : Model) :=
   ∀ p ∈ d.ports, (∃ xs, p.use xs) ∧
    ∀ xs, p.use xs → ∀ (w : Journal) (e : Env), ready w e.address m.target.code →
    ∃ r, invoke c m.reserve.steps m.reserve.gas w (portCall p xs e) = .ok r ∧
       Done d.layout w e.address m.target.code m.reserve.gas m.reserve
        (p.body e.isStatic (values xs) (field w e.address)) r

def Boot (c : Config) (m : Image) (d : Model) : Prop :=
  let a := Found.sampleAddress
  let w := (Sealed.entry c m).world
  a ≠ 0 ∧
  executeCreation (run 10 c) c Found.initial Found.root none 0
    m.target.init m.target.required = .ok (Sealed.entry c m) ∧
  ready w a m.target.code ∧
  (account w a).storage = [] ∧ (account w a).transient = [] ∧
  ∀ (qs : List WordVM.Routes.Call), (∀ q ∈ qs, Adequate m.reserve q.env q.fuel q.budget) →
      Sessions d.layout m.reserve m.target.code c d.meaning a (fun _ => 0) w qs

abbrev Read := Bytes → Option Model

def Sound (read : Read) (c : Config) (m : Image) :=
    ∃ d, read m.source = some d ∧ d.Protocol ∧
       m.target.code.length ≤ 24576 ∧ m.target.required < 2^64 ∧ m.reserve.gas < 2^64 ∧
       m.target.Creates c ∧
       Models d.layout m.reserve m.target.code c d.meaning ∧
       Complete c m d ∧ Booted d.layout m.reserve m.target c d.meaning ∧ Boot c m d

def Preserves (read : Read) (m : Image) := ∀ c, Fees c → Sound read c m

theorem complete {c : Config} {m : Image} {d : Model} (p : d.Protocol)
    (ok : Models d.layout m.reserve m.target.code c d.meaning) :
    Complete c m d := by
  intro f mem
  obtain ⟨has,beh⟩ := p.2.2.2.2 f mem
  refine ⟨has,?_⟩
  intro xs use w e live
  obtain ⟨bound,chosen⟩ := beh xs use
  have step := ok w (portCall f xs e) _ _ live ⟨bound,(Nat.le_refl _),(Nat.le_refl _)⟩
  rw [chosen] at step
  exact step

theorem created {c : Config} {m : Image} {d : Model}
    (creation : m.target.Creates c)
    (hist : Booted d.layout m.reserve m.target c d.meaning) : Boot c m d := by
  obtain ⟨free,loc,nz,valid⟩ := Found.ready []
  have addr : Found.named (Found.creator Found.initial Found.root) none m.target.init =
      Found.sampleAddress := loc
  rw [loc] at nz valid
  have ok := creation Found.initial Found.root none 0 m.target.required 10 (Nat.le_refl _) (Nat.le_refl _)
  simp only [Pair.prediction,free,addr,valid,Bool.false_eq_true,ite_false,ite_true] at ok
  obtain ⟨live,store,tmp⟩ := m.target.installed c Sealed.checkpoint Found.sampleAddress m.target.required
  exact ⟨nz,ok,live,store,tmp,
    fun qs enough => (hist Sealed.checkpoint Found.sampleAddress m.target.required qs enough).2.2⟩

theorem assembles {read : Read} {m : Image} {d : Model}
    (src : read m.source = some d) (p : d.Protocol)
    (deployment : m.target.valid = true)
    (bounds : m.target.required < 2^64 ∧ m.reserve.gas < 2^64)
    (code : ∀ c, Fees c → Models d.layout m.reserve m.target.code c d.meaning) :
    Preserves read m := by
  intro c fees
  have calls := code c fees
  have create := m.target.installs fees.toSchedule deployment
  have sessions := install (m:=m.target) calls p.2.2.2.1
  simp only [Pair.valid,Bool.and_eq_true,decide_eq_true_eq] at deployment
  exact ⟨d,src,p,deployment.1.2.2,bounds.1,bounds.2,create,calls,
         complete p calls,sessions,created create sessions⟩

/-- Only the parser and declarative denotation occur on the source side
    of the public theorem. The symbolic generator is separate. -/
structure Front (α : Type) where
    parse : Bytes → Option α
    semantics : α → Model

def Front.read {α} (f : Front α) (s : Bytes) := (f.parse s).map f.semantics

structure Circuit {α} (f : Front α) where
    tree : α → Tree
    admissible : α → Bool
    proof : ∀ p, admissible p = true → (f.semantics p).Protocol ∧
      ∀ (e : Env) (w : Journal), e.input.length < 2^256 →
        let d := f.semantics p
        (tree p).eval (atEntry d.layout w e) =
           encode d.layout (d.meaning e (field w e.address))

variable {α : Type} {f : Front α}

def judge (h : Circuit f) (m : Image) (n j : Nat) : Bool :=
    match f.parse m.source with
    | none => false
    | some p =>
      h.admissible p &&
       match back n (f.semantics p).layout m with
       | none => false
       | some r => agrees j (h.tree p) r

theorem attach (h : Circuit f) {m : Image} {p : α} {n j : Nat} {r : Tree}
   (parsed : f.parse m.source = some p) (good : h.admissible p = true)
   (image : back n (f.semantics p).layout m = some r)
   (paired : agrees j (h.tree p) r = true) :
   Preserves f.read m := by
  obtain ⟨protocol,correct⟩ := h.proof p good
  have front : f.read m.source = some (f.semantics p) := by rw [Front.read,parsed];rfl
  simp only [back,guard,Option.bind_eq_bind,Option.pure_def] at image
  split at image
  next init =>
    simp only [Option.bind_some,Option.bind_eq_some_iff] at image
    obtain ⟨z,path,cost⟩ := image
    simp only [Bool.and_eq_true,decide_eq_true_eq] at init
    split at cost
    next budget =>
      obtain ⟨_,_,same⟩ := cost
      cases same
      exact assembles front protocol init.1 init.2 (fun c fees =>
        realizes fees protocol.1 path budget paired _ correct)
    obtain ⟨_,no,_⟩ := cost
    contradiction
  contradiction

theorem validated (h : Circuit f) {m : Image} {n j}
   (accepted : judge h m n j = true) : Preserves f.read m := by
  unfold judge at accepted
  split at accepted
  · contradiction
  next p eq =>
    obtain ⟨good,rest⟩ := (Bool.and_eq_true _ _).mp accepted
    split at rest
    · contradiction
    next r correct => exact attach h eq good correct rest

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

/-! Parametric code generation. A frontend supplies a simulation of
    source effects into a guarded circuit. Emission is then total for
    its representable terms without any need for a producer hint. -/

variable {α : Type} {f : Front α}

def artifact (h : Circuit f) (p : α) :=
   Emit.build (f.semantics p).layout (h.tree p)

def within (a : Emit.Artifact) :=
   a.fits && (a.piece.bytes[0]?.getD 0 == 0x34) &&
   decide (1 ≤ a.piece.bytes.length ∧ a.piece.bytes.length ≤ 24576 ∧
      a.piece.gas < 2^64 ∧ Deploy.fee a.piece.bytes.length < 2^64)

def assemble (s : Bytes) (p : Piece) : Image :=
    ⟨s,⟨Deploy.image p.bytes,p.bytes⟩,Emit.budget p⟩

theorem fullSize (s : Bytes) (a : Piece) :
    (assemble s a).target.compact = false := rfl

theorem deployment {a : Emit.Artifact} (s : Bytes) (fits : within a = true) :
    (assemble s a.piece).target.valid = true ∧
    (assemble s a.piece).target.required < 2^64 ∧
    (assemble s a.piece).reserve.gas < 2^64 := by
  simp only [within,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at fits
  obtain ⟨⟨_,first⟩,lo,hi,g,bill⟩ := fits
  rw [Pair.valid,Pair.required,fullSize]
  simp only [assemble,Emit.budget,first,lo,hi,g,bill,Bool.false_eq_true,ite_false,
    beq_self_eq_true,and_self,decide_true,Bool.and_self]

theorem original (h : Circuit f) {s : Bytes} {p : α}
    (pinned : f.parse s = some p) (legal : h.admissible p = true)
    (fits : within (artifact h p) = true) :
    Preserves f.read (assemble s (artifact h p).piece) := by
  obtain ⟨protocol,law⟩ := h.proof p legal
  have src : f.read s = some (f.semantics p) := by rw [Front.read,pinned];rfl
  have dep := deployment s fits
  refine assembles (m:=assemble s (artifact h p).piece) src protocol dep.1 dep.2 ?_
  intro c fees w e n g live args
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at fits
  obtain ⟨size,work,gas⟩ := args
  have step := Emit.execution (t:=h.tree p) fees.toSchedule protocol.1 fits.1.1 fits.2.2.1
      w e n g work gas
  obtain ⟨r,run,t,frame,fee⟩ := step
  refine ⟨settled w r,?_,settles live ⟨?_,frame,fee⟩⟩
  · rw [Persistent.invoke,live.1,SolarTV.EVM.State.execute]
    simp only [assemble,artifact,run]
    rfl
  rw [law e w size] at t
  exact t

def Domain (h : Circuit f) (s : Bytes) : Prop :=
    ∃ p, f.parse s = some p ∧ h.admissible p = true ∧ within (artifact h p) = true

def baseline (h : Circuit f) (s : Bytes) := do
   let p ← f.parse s
   guard (h.admissible p)
   let b := artifact h p
   guard (within b)
   return assemble s b.piece

theorem total (h : Circuit f) {s : Bytes} (valid : Domain h s) :
   ∃ x, baseline h s = some x := by
  obtain ⟨p,read,typed,phys⟩ := valid
  simp [baseline,guard,read,typed,phys]

theorem issued (h : Circuit f) {s : Bytes} {m : Image} (built : baseline h s = some m) :
   Domain h s ∧ m.source = s ∧ Preserves f.read m := by
  simp only [baseline,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at built
  obtain ⟨p,fr,_,hp,_,hb,eq⟩ := built
  cases eq
  simp only [guard] at hp hb
  split at hp
  next good =>
    split at hb
    next ok => exact ⟨⟨p,fr,good,ok⟩,rfl,original h fr good ok⟩
    contradiction
  contradiction

open Harvest.Driver (Proposal)
variable (k : Circuit f)
/-- Search for a validated native artifact. No checksum, name or
    producer success flag can bypass validation of the actual object. -/
def prefer (s : Bytes) (n j : Nat) : List Proposal → Option Image
  | [] => none
  | x::xs =>
    let m := x.claim s
    if judge k m n j then some m else prefer s n j xs

theorem chosen {s n j offers m} (h : prefer k s n j offers = some m) :
    m.source = s ∧ Preserves f.read m ∧ ∃ x ∈ offers, m = x.claim s := by
  induction offers with
  | nil => contradiction
  | cons x xs ih =>
    simp only [prefer] at h
    split at h
    next pass =>
      cases h
      exact ⟨rfl,validated k pass,x,by simp,rfl⟩
    obtain ⟨a,b,y,c,d⟩ := ih h
    exact ⟨a,b,y,List.mem_cons_of_mem _ c,d⟩

def compile (s : Bytes) (n j : Nat) (offers : List Proposal) : Option Image := do
   let fall ← baseline k s
   return (prefer k s n j offers).getD fall

theorem issues {s n j offers m} (out : compile k s n j offers = some m) :
    Domain k s ∧ m.source = s ∧ Preserves f.read m := by
  obtain ⟨b,built,select⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨dom,pin,valid⟩ := issued k built
  refine ⟨dom,?_⟩
  change some ((prefer k s n j offers).getD b) = _ at select
  cases select
  cases choice : prefer k s n j offers with
  | none => exact ⟨pin,valid⟩
  | some y => exact ⟨(chosen k choice).1,(chosen k choice).2.1⟩

theorem fromBaseline {s n j offers m} (built : baseline k s = some m)
    (empty : prefer k s n j offers = none) :
    compile k s n j offers = some m ∧ Preserves f.read m := by
  refine ⟨?_,(issued k built).2.2⟩
  rw [compile,built,empty]
  rfl

def Guarantee : Prop :=
  (∀ s n j offers, Domain k s ↔
    ∃ m, compile k s n j offers = some m ∧ m.source = s ∧ Preserves f.read m) ∧
  (∀ s n j offers m, compile k s n j offers = some m →
    Domain k s ∧ m.source = s ∧ Preserves f.read m) ∧
  (∀ s n j offers m, Domain k s → prefer k s n j offers = some m →
    compile k s n j offers = some m ∧ Preserves f.read m ∧ ∃ x ∈ offers, m = x.claim s) ∧
  (∀ s n j offers, prefer k s n j offers = none → compile k s n j offers = baseline k s)

theorem every : Guarantee k := by
  refine ⟨?_,fun _ _ _ _ _ out => issues k out,?_,?_⟩
  · intro s n j offers
    constructor
    · intro eligible
      obtain ⟨b,built⟩ := total k eligible
      have go : compile k s n j offers = some ((prefer k s n j offers).getD b) := by
        rw [compile,built];rfl
      exact ⟨_,go,(issues k go).2⟩
    · rintro ⟨_,hit,_⟩
      exact (issues k hit).1
  · intro s n j os m dom found
    obtain ⟨b,built⟩ := total k dom
    refine ⟨?_,(chosen k found).2⟩
    rw [compile,built,found]
    rfl
  intro s n j os empty
  unfold compile
  rw [empty]
  cases baseline k s <;> rfl

theorem direct {s n j} {offer : Proposal} (accept : judge k (offer.claim s) n j = true)
    (allowed : Domain k s) (more : List Proposal) :
    compile k s n j (offer::more) = some (offer.claim s) ∧ Preserves f.read (offer.claim s) := by
  have h : prefer k s n j (offer::more) = some (offer.claim s) := by
    rw [prefer]
    simp only [accept,ite_true]
  have q := (every k).2.2.1 _ _ _ _ _ allowed h
  exact ⟨q.1,q.2.1⟩

end Language
end LedgerVM

end
