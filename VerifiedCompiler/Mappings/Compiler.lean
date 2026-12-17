import VerifiedCompiler.Mappings.Assembly

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace MapEmit

open Emit
open Language.Variable (mapPreimage)

/-! Prove actual JUMPDEST and stack placement while keeping the two
    scratch words available in every continuation. Absolute addresses
    include the prelude that computed the hash arguments. -/
def Executes (base : Word) (c : Config) (o : Start) (pc : Nat) (p : Piece) (t : Tree) :=
   ∀ pre post, List.length pre = pc → Align.Aligned pre →
      RunsAt c o (pcAt pre (p.bytes++post) [] (mapPreimage base)) (initial o.layout) (spec p t)

variable {base w : Word}
variable {c : Config} {o : Start} {pc : Nat} {v : Signal} {x y : Tree}
    {p q : Piece} {pre post : Bytes} {d : Bool}

variable (k : Schedule c)
include k

theorem left (len : pre.length = pc) (aligned : Align.Aligned pre)
    (small : dest pc p < 65536) (zero : v.eval o.args = 0)
    (run : Executes base c o (pc+4) p x) :
    RunsAt c o (pcAt pre ((forks pc p q).bytes++post) [v] (mapPreimage base))
      (initial o.layout) (spec (forks pc p q) x) := by
  let r := flag (dest pc p)
  have t := run (pre++r.bytes) (0x5b::(q.bytes++post))
     (by simp [len,r]) (aligned.join (flagGood _))
  have z : Block c o (initial o.layout) r [v] [] (mapPreimage base) (mapPreimage base) := by
     refine ordinary ?_
     simp only [showStack,List.map_cons,List.map_nil,zero]
     exact flagZero k (memory o (mapPreimage base)) _ small (by decide)
  have rj := z pre _ _ t
  rw [show (forks pc p q).bytes++post =
      r.bytes ++ (p.bytes ++ (0x5b::(q.bytes++post))) by
        simp only [forks,front,r,Piece.join,List.append_assoc,List.cons_append]]
  refine weaken rj ?_ rfl
  change 13+p.gas ≤ 13+max p.gas (1+q.gas) ∧ 2+p.steps ≤ 2+max p.steps (1+q.steps)
  omega

theorem right (len : pre.length = pc) (aligned : Align.Aligned pre)
    (small : dest pc p < 65536) (nz : v.eval o.args ≠ 0)
    (body : Exact p) (run : Executes base c o (dest pc p+1) q x) :
    RunsAt c o (pcAt pre ((forks pc p q).bytes++post) [v] (mapPreimage base))
      (initial o.layout) (spec (forks pc p q) x) := by
  let pre' := pre++(front pc p).bytes
  have aligned' : Align.Aligned pre' := aligned.join ((flagGood _).join body)
  have pos : pre'.length = dest pc p := by
    simp only [pre',front,dest,Piece.join,List.length_append,len,flagLen,Nat.add_assoc]
  have last := run (pre'++label.bytes) post (by simp [pos,label,inst])
     (aligned'.join (goodInst 0x5b 1 (by decide)))
  have lab : Block c o (initial o.layout) label [] [] (mapPreimage base) (mapPreimage base) :=
      ordinary (goLabel k _ (by simp))
  have t := lab pre' _ _ last
  let jump : Piece := ⟨(front pc p).bytes,13,2⟩
  have u : RunsAt c o (pcAt pre ((forks pc p q).bytes++post) [v] (mapPreimage base))
        (initial o.layout) (goal jump (goal label (spec q x))) := by
    apply attach jump _ t
    intro j g
    rw [atPC,atPC]
    have step := goRight k j (memory o (mapPreimage base)) g [] (v.eval o.args) nz pre
      (q.bytes++post) p (by decide) aligned body len small
    simpa only [forks,List.append_assoc,List.cons_append,showStack,List.map_cons,List.map_nil,
      jump,label,inst,List.nil_append,pre'] using step
  refine weaken u ?_ rfl
  change 13+(1+q.gas) ≤ 13+max p.gas (1+q.gas) ∧ 2+(1+q.steps) ≤ 2+max p.steps (1+q.steps)
  omega

omit k in
theorem decideBranch (toll : Keyed.Tariff c) (ok : Scope o base w) (admitted : supports 0 v = true)
    (body : Exact p) (small : dest (pc+(gen v).bytes.length) p < 65536)
    (yes : Executes base c o (dest (pc+(gen v).bytes.length) p+1) q (mask d x))
    (no : Executes base c o (pc+(gen v).bytes.length+4) p (mask d y)) :
    Executes base c o pc ((gen v).join
       (forks (pc+(gen v).bytes.length) p q)) (mask d (.ask v x y)) := by
  intro pre post len prior
  let t := gen v
  let f := forks (pc+t.bytes.length) p q
  have length : (pre++t.bytes).length = pc+t.bytes.length := by simp [len]
  have valid : Align.Aligned (pre++t.bytes) := prior.join (aligned _)
  have transition : RunsAt c o (pcAt (pre++t.bytes) (f.bytes++post) [v] (mapPreimage base))
       (initial o.layout) (spec f (mask d (.ask v x y))) := by
    by_cases zero : v.eval o.args = 0
    · refine weaken (left (q:=q) (post:=post) toll.toSchedule length valid small zero no) ⟨(Nat.le_refl _),(Nat.le_refl _)⟩ ?_
      simp only [spec,select,ite_eq_left zero]
    refine weaken (right (post:=post) toll.toSchedule length valid small zero body yes) ⟨(Nat.le_refl _),(Nat.le_refl _)⟩ ?_
    simp only [spec,select,ite_eq_right zero]
  obtain ⟨refs,depth⟩ := (Bool.and_eq_true _ _).mp admitted
  have r := expression (xs:=[]) toll ok v refs
     (of_decide_eq_true depth) pre (f.bytes++post) _ transition
  simpa only [Piece.join,List.append_assoc,t,f,goal,spec] using r

omit k

def physical : Tree → Nat → Bool → Artifact
  | .halt x, _, d => ⟨terminal d (value x) (result x),admittedEnd d x⟩
  | .ask v yes no, pc, d =>
    if v = frozen ∧ yes = fault then physical no pc true else
    let prefixCode := gen v
    let here := pc + prefixCode.bytes.length
    let a := physical no (here+4) d
    let b := physical yes (dest here a.piece + 1) d
    ⟨prefixCode.join (forks here a.piece b.piece),
     supports 0 v && a.fits && b.fits⟩

theorem alignment (t : Tree) (pc : Nat) (d : Bool) :
    Exact (physical t pc d).piece := by
  induction t generalizing pc d with
  | halt x => exact terminalExact _ _ _
  | ask v yes no iy ino =>
    rw [physical]
    split
    · exact ino _ _
    exact (aligned _).join (Emit.placed _ (ino _ _) (iy _ _))

theorem compileTree {c : Config} {o : Start} {base w : Word} (sched : Keyed.Tariff c)
    (ok : Scope o base w) (t : Tree) (pc : Nat) (d : Bool)
    (sized : pc + (physical t pc d).piece.bytes.length ≤ 24576)
    (scope : (physical t pc d).fits = true) :
    Executes base c o pc (physical t pc d).piece (mask d t) := by
   induction t generalizing pc d with
   | halt x =>
     intro pre post _ _
     exact atEnd sched ok scope
   | ask v yes no iy ino =>
     rw [physical] at sized scope ⊢
     split at sized
     next h =>
       rw [ite_eq_left h] at scope ⊢
       obtain ⟨rfl' ,rfl''⟩ := h
       subst v;subst yes
       intro pre post len aligned
       have carried := ino pc true sized scope pre post len aligned
       refine weaken carried ⟨(Nat.le_refl _),(Nat.le_refl _)⟩ ?_
       cases d
       · rfl
       exact (collapse true no o.args).symm
     next h =>
       rw [ite_eq_right h] at scope ⊢
       dsimp only at sized scope ⊢
       let front := gen v
       let here := pc + front.bytes.length
       let a := physical no (here+4) d
       let b := physical yes (dest here a.piece + 1) d
       have bound : here + (forks here a.piece b.piece).bytes.length ≤ 24576 := by
         simp only [Piece.join,List.length_append] at sized
         unfold here
         rw [Nat.add_assoc]
         exact sized
       rw [distance] at bound
       obtain ⟨⟨feasibleV,validA⟩,validB⟩ := (by
         simpa only [Bool.and_eq_true] using scope :
           (supports 0 v = true ∧ a.fits = true) ∧ b.fits = true)
       have fitsA : here+4+a.piece.bytes.length ≤ 24576 := by unfold dest at bound;omega
       have fitsB : dest here a.piece + 1 + b.piece.bytes.length ≤ 24576 := bound
       have branch : dest here a.piece < 65536 := by omega
       exact decideBranch sched ok feasibleV (alignment _ _ _) branch
         (iy _ _ fitsB validB) (ino _ _ fitsA validA)

def build (base : Word) (t : Tree) : Artifact :=
   let root := prime base
   let body := physical t root.bytes.length false
   ⟨root.join body.piece,body.fits⟩

theorem execution (toll : Keyed.Tariff c) {t : Tree} (base : Word)
    (fit : (build base t).fits = true) (bound : (build base t).piece.bytes.length ≤ 24576)
    (state : Journal) (e : Env) (fuel g : Nat)
    (enough : (build base t).piece.steps ≤ fuel) (funded : (build base t).piece.gas ≤ g) :
    let w := Language.Variable.keyAt base (Tape.args e.input)
    ∃ r, run fuel c state {environment:=e,code:=(build base t).piece.bytes,gas:=g} = .ok r ∧
      More (budget (build base t).piece) g r (Keyed.layout w) state e.address
      (t.eval (atEntry (Keyed.layout w) state e)) := by
  intro w
  let o : Start := ⟨Keyed.layout w,state,{environment:=e,code:=[],gas:=0}⟩
  have h : Scope o base w := ⟨rfl,(Language.Variable.mapKey base).1,
    (Language.Variable.mapKey base).2 _ e state⟩
  let m := (physical t (prime base).bytes.length false).piece
  have hi : (prime base).bytes.length + m.bytes.length ≤ 24576 := by
    rw [←List.length_append]
    exact bound
  have step := compileTree toll h t (prime base).bytes.length false hi fit
     (prime base).bytes [] rfl (alignedStart base)
  rw [List.append_nil] at step
  have run0 := beginFrame toll h [] m.bytes _ step
  exact run0 state (entered h.valid e state) fuel g enough funded
end MapEmit
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Variable
open WordVM Timeline
open Persistent (ready invoke atHome)
open LedgerVM.Source (Proceed use reply)

/-! Code generation starts from the literal declaration, not a
compiler-supplied selector list, slot, layout or preimage. -/
def Unit.tree (p : Unit) := program (Keyed.layout 0) p.entries
def Unit.body (p : Unit) := MapEmit.build p.field.base p.tree
def Unit.output (p : Unit) (src : Bytes) := Language.assemble src p.body.piece

def eligibleProduct (p : Unit) (src : Bytes) :=
   p.body.fits && priceSafe (p.output src)

theorem original {src : Bytes} {p : Unit} (parseOK : parse src = some p)
    (valid : eligibleProduct p src = true) : Preserves read (p.output src) := by
  obtain ⟨fit,safe⟩ := (Bool.and_eq_true _ _).mp valid
  have good := accepted parseOK
  have meaning := interface p.field.slot good
  have srcOk : read (p.output src).source = some p.asModel := by
    change read src = _
    rw [read,parseOK];rfl
  refine assemble srcOk meaning safe ?_
  have length : p.body.piece.bytes.length ≤ 24576 := by
    simp only [priceSafe,admissibleImage,Bool.and_eq_true,decide_eq_true_eq] at safe
    exact safe.1.1.2.2
  intro c prog w e n g live args
  obtain ⟨size,work,gas⟩ := args
  obtain ⟨r,hit,t,frame,cost⟩ := MapEmit.execution (t:=p.tree)
      prog p.field.base fit length w e n g work gas
  refine ⟨settled w r,?_,settles live ⟨?_,frame,cost⟩⟩
  · rw [Persistent.invoke,live.1,SolarTV.EVM.State.execute]
    simp only [Unit.output,Unit.body,Language.assemble,hit]
    rfl
  rw [Unit.asModel,←dynamic good w e size]
  exact t

/-- The parser and physical limits define the domain without invoking
any translation validator or compiler proposal. -/
def Domain (src : Bytes) := ∃ p, parse src = some p ∧ eligibleProduct p src = true

def baseline (src : Bytes) : Option Image := do
   let p ← parse src
   guard (eligibleProduct p src)
   return p.output src

theorem total {src} (admitted : Domain src) : ∃ b, baseline src = some b := by
   obtain ⟨p,h,ok⟩ := admitted
   simp [baseline,guard,h,ok]

theorem issued {s m} (built : baseline s = some m) :
    Domain s ∧ m.source = s ∧ Preserves read m := by
  simp only [baseline,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at built
  obtain ⟨p,parsed,_,h,eq⟩ := built
  cases eq
  simp only [guard] at h
  split at h
  next ok => exact ⟨⟨p,parsed,ok⟩,rfl,original parsed ok⟩
  contradiction

def judge (m : Image) (n j : Nat) : Bool := Id.run do
  if !priceSafe m then return false
  let some p := parse m.source | return false
  let some z := Keyed.analyze (mapPreimage p.field.base) n m.target.code | return false
  return decide (z.bound.gas ≤ m.reserve.gas ∧ z.bound.steps ≤ m.reserve.steps) &&
      agrees j p.tree z.tree

theorem validated {m n j} (ok : judge m n j = true) : Preserves read m := by
  simp only [judge,Id.run] at ok
  split at ok
  · contradiction
  next safe =>
   split at ok
   next p hp =>
    split at ok
    next z hit =>
      have pass : priceSafe m = true := by simpa using safe
      obtain ⟨fit,eq⟩ := (Bool.and_eq_true _ _).mp ok
      have source : read m.source = some p.asModel := by rw [read,hp];rfl
      have valid := accepted hp
      have room := of_decide_eq_true fit
      exact assemble source (interface p.field.slot valid) pass (fun _ t =>
        runs t valid (mapKey _) hit room (compared eq))
    contradiction
   contradiction

open Harvest.Driver (Proposal)

/-- Search for a validated native artifact. No checksum, name or
    producer success flag can bypass validation of the actual object. -/
def prefer (s : Bytes) (n j : Nat) : List Proposal → Option Image
  | [] => none
  | x::xs =>
    let m := x.claim s
    if judge m n j then some m else prefer s n j xs

theorem chosen {s n j offers m} (h : prefer s n j offers = some m) :
    m.source = s ∧ Preserves read m ∧ ∃ x ∈ offers, m = x.claim s := by
  induction offers with
  | nil => contradiction
  | cons x xs ih =>
    simp only [prefer] at h
    split at h
    next pass =>
      cases h
      exact ⟨rfl,validated pass,x,by simp,rfl⟩
    obtain ⟨a,b,y,c,d⟩ := ih h
    exact ⟨a,b,y,List.mem_cons_of_mem _ c,d⟩

def compile (s : Bytes) (n j : Nat) (offers : List Proposal) : Option Image := do
   let fall ← baseline s
   return (prefer s n j offers).getD fall

theorem issues {s n j offers m} (out : compile s n j offers = some m) :
    Domain s ∧ m.source = s ∧ Preserves read m := by
  obtain ⟨b,built,select⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨dom,pin,valid⟩ := issued built
  refine ⟨dom,?_⟩
  change some ((prefer s n j offers).getD b) = _ at select
  cases select
  cases choice : prefer s n j offers with
  | none => exact ⟨pin,valid⟩
  | some y => exact ⟨(chosen choice).1,(chosen choice).2.1⟩

theorem fromBaseline {s n j offers m} (built : baseline s = some m)
    (empty : prefer s n j offers = none) :
    compile s n j offers = some m ∧ Preserves read m := by
  refine ⟨?_,(issued built).2.2⟩
  rw [compile,built,empty]
  rfl

def Guarantee : Prop :=
  (∀ s n j offers, Domain s ↔
    ∃ m, compile s n j offers = some m ∧ m.source = s ∧ Preserves read m) ∧
  (∀ s n j offers m, compile s n j offers = some m →
    Domain s ∧ m.source = s ∧ Preserves read m) ∧
  (∀ s n j offers m, Domain s → prefer s n j offers = some m →
    compile s n j offers = some m ∧ Preserves read m ∧ ∃ x ∈ offers, m = x.claim s) ∧
  (∀ s n j offers, prefer s n j offers = none → compile s n j offers = baseline s)

theorem every : Guarantee := by
  refine ⟨?_,fun _ _ _ _ _ out => issues out,?_,?_⟩
  · intro s n j offers
    constructor
    · intro eligible
      obtain ⟨b,built⟩ := total eligible
      have go : compile s n j offers = some ((prefer s n j offers).getD b) := by
        rw [compile,built];rfl
      exact ⟨_,go,(issues go).2⟩
    · rintro ⟨_,hit,_⟩
      exact (issues hit).1
  · intro s n j os m dom found
    obtain ⟨b,built⟩ := total dom
    refine ⟨?_,(chosen found).2⟩
    rw [compile,built,found]
    rfl
  intro s n j os empty
  unfold compile
  rw [empty]
  cases baseline s <;> rfl

theorem direct {s n j} {offer : Proposal} (accept : judge (offer.claim s) n j = true)
    (allowed : Domain s) (more : List Proposal) :
    compile s n j (offer::more) = some (offer.claim s) ∧ Preserves read (offer.claim s) := by
  have h : prefer s n j (offer::more) = some (offer.claim s) := by
    rw [prefer]
    simp only [accept,ite_true]
  have q := every.2.2.1 _ _ _ _ _ allowed h
  exact ⟨q.1,q.2.1⟩

def Generated (m : Image) := Domain m.source ∧ baseline m.source = some m ∧ Preserves read m
def wasCompiled (m : Image) :=
  match baseline m.source with
  | some out => Sealed.identical out m
  | none => false

theorem cameFrom {m : Image} (ok : wasCompiled m = true) : Generated m := by
  unfold wasCompiled at ok
  split at ok
  next b cut =>
     cases Sealed.exactBytes.mp ok
     obtain ⟨dom,_,law⟩ := issued cut
     exact ⟨dom,cut,law⟩
  contradiction

def Accepted (m : Image) (n j : Nat) :=
  judge m n j = true ∧ Preserves read m

def Row (src : Bytes) (own : Harvest.Driver.Proposal) (modes : List Harvest.Driver.Proposal)
    (n j : Nat) :=
    Generated (own.claim src) ∧
      ∀ proposal ∈ modes, Accepted (proposal.claim src) n j ∧
        ∀ rest, compile src n j (proposal::rest) = some (proposal.claim src)

theorem together {src own modes n j}
    (localCode : wasCompiled (Harvest.Driver.Proposal.claim own src) = true)
    (fresh : ∀ p ∈ modes, judge (Harvest.Driver.Proposal.claim p src) n j = true) :
    Row src own modes n j := by
   obtain good := cameFrom localCode
   refine ⟨good,?_⟩
   intro b mem
   have hit := fresh b mem
   exact ⟨⟨hit,validated hit⟩,fun rest => (direct hit good.1 rest).1⟩
end Variable
end Language
end LedgerVM

end
