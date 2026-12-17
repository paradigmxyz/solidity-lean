import VerifiedCompiler.State.Symbolic

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! The top-level requirement is independent of the validation method.
    The target is the exact init plus runtime. No label table, symbolic
    equality witness, acceptance flag, or producer-provided interface is
    a premise of the statement. -/
open Persistent (ready invoke)
open Reader (Contract)

def AllSelectors (p : Contract) (c : Config) (m : Image) : Prop :=
   ∀ d ∈ p.file.methods, ∀ (xs : List Word), xs.length = d.inputs →
    ∀ (w : Journal) (e : Env), ready w e.address m.target.code →
    ∃ r, invoke c m.reserve.steps m.reserve.gas w {e with value:=0,input:=d.encode xs} = .ok r ∧
      Done p.layout w e.address m.target.code m.reserve.gas m.reserve
        (Source.method p.layout d e.isStatic (WordVM.values xs) (field w e.address)) r

def Sound (c : Config) (m : Image) :=
    ∃ p, Reader.parseFile m.source = some p ∧ p.file.methods ≠ [] ∧
       p.layout.Valid ∧ p.file.lower.keys.Nodup ∧ m.target.code.length ≤ 24576 ∧
       m.target.required < 2^64 ∧ m.reserve.gas < 2^64 ∧
       m.target.Creates c ∧
       Models p.layout m.reserve m.target.code c (Source.interpret p.layout p.file) ∧
       AllSelectors p c m ∧
       Booted p.layout m.reserve m.target c (Source.interpret p.layout p.file)

def Correct (m : Image) := ∀ c : Config, Fees c → Sound c m

theorem allMethods {p : Contract} {m : Image} {c : Config}
    (ok : Models p.layout m.reserve m.target.code c (Source.interpret p.layout p.file))
    (keys : p.file.lower.keys.Nodup) (size : Symbolic.fits p.file = true) :
    AllSelectors p c m := by
  intro d mem xs ar j e ready
  have bound : d.inputs ≤ bottom := of_decide_eq_true (List.all_eq_true.mp size d mem)
  have len : (d.encode xs).length < 2^256 := by
    change (wire d.lower.key xs).length < _
    rw [d.lower.payload,ar]
    unfold bottom at bound
    omega
  rw [←Source.canonical p.layout keys mem e xs ar]
  exact ok j {e with input:=d.encode xs,value:=0} _ _ ready ⟨len,(Nat.le_refl _),(Nat.le_refl _)⟩

instance (l : Layout) : Decidable l.Valid := by
  unfold Layout.Valid
  infer_instance

/-! A four-byte selector with nonzero final byte cannot occur in a
    zero-padded CALLDATALOAD of genuinely short calldata. This permits
    omission of the no-argument size test only after the key matched. -/
namespace TrimKey
open Symbolic FromSource

def mayDrop (d : Decl) : Bool :=
   d.inputs == 0 && Select.low d.tag.key != 0

def dispatch (l : Layout) : List Decl → Tree
  | [] => rejectCall
  | d::ds =>
    .ask (.binary .eq (.literal d.tag.key) headKey)
      (if mayDrop d then Symbolic.method l d else Symbolic.route l d)
      (dispatch l ds)

def choose (l : Layout) (f : WordVM.Reader.File) :=
  Tree.ask coin rejectCall (dispatch l f.methods)

theorem skips {l : Layout} (d : Decl) (ok : mayDrop d = true)
    (w : Journal) (e : Env) (bound : e.input.length < 2^256)
    (hit : d.lower.handler.sel = Gate.selector e.input) :
    (Symbolic.route l d).eval (atEntry l w e) = (Symbolic.method l d).eval (atEntry l w e) := by
  simp only [mayDrop,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  have right : ¬e.input.length < 4+32*d.inputs := by
    simp only [ok.1,Nat.mul_zero,Nat.add_zero]
    intro short
    exact ok.2 (show Select.low d.lower.handler.sel = 0 from hit.symm ▸ Select.padded e.input short)
  rw [Symbolic.route, Tree.eval,sizeKey _ _ _ d bound (by rw [ok.1];omega),
     flagWord,ite_eq_right right,ite_eq_left rfl]

theorem dispatchEq (l : Layout) (ds : List Decl)
    (w : Journal) (e : Env) (bound : e.input.length < 2^256) :
    (dispatch l ds).eval (atEntry l w e) = (Symbolic.table l ds).eval (atEntry l w e) := by
   induction ds with
   | nil => rfl
   | cons d ds ih =>
     rw [dispatch,Symbolic.table,Tree.eval,Tree.eval,costKey,ih]
     by_cases h : d.lower.handler.sel = Gate.selector e.input
     · rw [flagWord,ite_eq_left h,ite_eq_right (show (1 : Word) ≠ 0 by decide),ite_eq_right (show (1 : Word) ≠ 0 by decide)]
       split
       next good => exact (skips d good w e bound h).symm
       rfl
     rw [flagWord,ite_eq_right h,ite_eq_left rfl,ite_eq_left rfl]

theorem eq (l : Layout) (f : WordVM.Reader.File)
    (e : Env) (w : Journal) (bound : e.input.length < 2^256) :
    (choose l f).eval (atEntry l w e) = (Symbolic.program l f).eval (atEntry l w e) := by
   rw [choose,program,Tree.eval,Tree.eval,dispatchEq _ _ _ _ bound]

theorem read {l : Layout} (ok : l.Valid) {f} (fit : Symbolic.fits f = true)
    (e : Env) (w : Journal) (bound : e.input.length < 2^256) :
    (choose l f).eval (atEntry l w e) =
    encode l (Source.interpret l f e (field w e.address)) := by
  rw [eq _ _ _ _ bound,Symbolic.read ok fit _ _ bound]

end TrimKey

def check (fuel steps : Nat) (m : Image) : Bool :=
   match Reader.parseFile m.source with
   | none => false
   | some p =>
     decide p.layout.Valid && decide p.file.lower.keys.Nodup && Symbolic.fits p.file &&
     m.target.valid && decide (m.target.required < 2^64 ∧ m.reserve.gas < 2^64) &&
     match analyze fuel p.layout m.target.code with
     | none => false
     | some z => decide (z.bound.gas ≤ m.reserve.gas ∧ z.bound.steps ≤ m.reserve.steps) &&
       agrees steps (TrimKey.choose p.layout p.file) z.tree

theorem checked {fuel steps m} (h : check fuel steps m = true) : Correct m := by
  intro c k
  unfold check at h
  cases got : Reader.parseFile m.source with
  | none => rw [got] at h;contradiction
  | some p =>
    rw [got] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨valid,keys⟩,ar⟩,init⟩,lo,hi⟩,v⟩ := h
    cases att : analyze fuel p.layout m.target.code with
    | none => rw [att] at v;contradiction
    | some z =>
      rw [att] at v
      obtain ⟨fees,verified⟩ := (Bool.and_eq_true _ _).mp v
      have paid := of_decide_eq_true fees
      have room : z.bound.Fits m.reserve := paid
      have model := realizes k valid att room verified _ (TrimKey.read valid ar)
      have code := init
      simp only [Pair.valid,Bool.and_eq_true,decide_eq_true_eq] at code
      exact ⟨p,got,Reader.populated got,valid,keys,code.1.2.2,lo,hi,
         m.target.installs k.toSchedule init,model,allMethods model keys ar,
         install model (Source.locality _ _)⟩

def back (fuel : Nat) (l : Layout) (m : Image) : Option Tree := do
  guard (m.target.valid && decide (m.target.required < 2^64 ∧ m.reserve.gas < 2^64))
  let z ← analyze fuel l m.target.code
  guard (z.bound.gas ≤ m.reserve.gas ∧ z.bound.steps ≤ m.reserve.steps)
  return z.tree

def statement (l : Layout) (src : Bytes) : Option Tree := do
   let p ← Reader.parseFile src
   guard (l = p.layout)
   guard (p.layout.Valid ∧ p.file.lower.keys.Nodup ∧ Symbolic.fits p.file = true)
   return TrimKey.choose p.layout p.file

theorem byParts {l : Layout} {m : Image} {left right : Tree} {fuel steps}
    (s : statement l m.source = some left) (t : back fuel l m = some right)
    (eq : agrees steps left right = true) : Correct m := by
  apply checked (fuel:=fuel) (steps:=steps)
  simp only [statement,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at s
  obtain ⟨p,read,h⟩ := s
  split at h
  next size =>
    subst l
    split at h
    next test =>
      obtain ⟨_,_,_,_,finish⟩ := h
      cases finish
      simp only [back,guard,Option.bind_eq_bind,Option.pure_def] at t
      split at t
      next boots =>
        simp only [Option.bind_some,Option.bind_eq_some_iff] at t
        obtain ⟨z,tr,ht⟩ := t
        split at ht
        next gas =>
           obtain ⟨_,_,endEq⟩ := ht
           cases endEq
           simp only [check,read,tr,gas,decide_true,eq,Bool.and_true,and_true,Bool.and_eq_true,decide_eq_true_eq]
           simp only [Bool.and_eq_true,decide_eq_true_eq] at boots
           exact ⟨⟨⟨⟨test.1,test.2.1⟩,test.2.2⟩,boots.1⟩,boots.2⟩
        obtain ⟨_,q,_⟩ := ht;contradiction
      contradiction
    obtain ⟨_,_,_,q,_⟩ := h;contradiction
  obtain ⟨_,q,_⟩ := h;contradiction

end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! A failed translation check is not a counterexample. Here a witness
    additionally proves a source write-protection fault and a conflicting
    concrete outcome, on the installed result of a successful CREATE.
    EVM gas exhaustion and symbolic timeouts cannot certify a witness. -/
namespace Fault
open Persistent (invoke ready)
open Reader (Contract)
def state0 : Store Word := fun _ => 0

def frame (bs : Bytes) : Env :=
    {Found.root with
       address:=Found.sampleAddress,codeAddress:=Found.sampleAddress,
       input:=bs,isStatic:=true,value:=0}

inductive Actual where
   | succeeded (payload : Bytes)
   | reverted (payload : Bytes)

def Actual.asResult : Actual → Behavior
   | .succeeded out => .normal state0 out
   | .reverted out => .failure out

def Actual.produced (r : Result) : Actual → Prop
   | .succeeded out => r.stop = .success ∧ r.data = out
   | .reverted out => r.stop = .reverted ∧ r.data = out

def Outcome (m : Image) (d : Bytes) (got : Actual) (c : Config) : Prop :=
    let a := Found.sampleAddress
    let entry := Sealed.entry c m
    let w := entry.world
    let e := frame d
    d.length < 2^256 ∧ a ≠ 0 ∧
    executeCreation (run 10 c) c Found.initial Found.root none 0
      m.target.init m.target.required = .ok entry ∧
    ready w a m.target.code ∧ field w a = state0 ∧
    ∃ p, Reader.parseFile m.source = some p ∧
     Source.interpret p.layout p.file e state0 = .violation ∧
     ∀ (n g : Nat), m.reserve.steps ≤ n → m.reserve.gas ≤ g →
        ∃ r, invoke c n g w e = .ok r ∧ got.produced r ∧
             Trim m.reserve g r ∧ ready r.world a m.target.code

theorem conflict {m : Image} {d act c} (outcome : Outcome m d act c) (b : Budget) :
    ¬Sound c {m with reserve:=b} := by
  obtain ⟨len,_,_,live,clear,p,pr,fault,run⟩ := outcome
  rintro ⟨q,front,_,_,_,_,_,_,_,models,_⟩
  change Reader.parseFile m.source = some q at front
  cases Option.some.inj (pr.symm.trans front)
  let e := frame d
  let w := (Sealed.entry c m).world
  let n := max m.reserve.steps b.steps
  let g := max m.reserve.gas b.gas
  obtain ⟨r,hit,diff,_⟩ := run n g (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  obtain ⟨t,matchR,cons⟩ := models w e n g live ⟨len,Nat.le_max_right _ _,Nat.le_max_right _ _⟩
  cases (show r = t from by rw [hit] at matchR;cases matchR;rfl)
  have desc : Describes p.layout Found.sampleAddress r
      (Source.interpret p.layout p.file (frame d) (field (Sealed.entry c m).world Found.sampleAddress)) :=
      cons.viewOK
  rw [clear,fault] at desc
  cases act <;> have bad := desc.1.symm.trans diff.1 <;> contradiction

def sample (l : Layout) (d : Bytes) :=
   atEntry l Found.initial (frame d)

theorem clearInput {l : Layout} {e : Env} {w : Journal} (empty : field w e.address = state0) :
    atEntry l w e = atEntry l Found.initial e := by
  have base : field Found.initial e.address = state0 := by
    funext a; cases a with
    | mk t slot => cases t <;> rfl
  have h : start l w e = start l Found.initial e := by
    funext i
    simp only [start,empty,base]
  rw [atEntry,atEntry,h]

def SourceFault (p : Contract) (d : Bytes) : Bool :=
  match Source.interpret p.layout p.file (frame d) state0 with
  | .violation => true
  | _ => false

theorem framed {p : Contract} {d : Bytes} (h : SourceFault p d = true) :
    Source.interpret p.layout p.file (frame d) state0 = .violation := by
  unfold SourceFault at h
  split at h <;> first | assumption | contradiction

theorem alternate {l a r claimed} (valid : Describes l a r (Actual.asResult claimed)) :
    claimed.produced r := by
  cases claimed with
  | succeeded bs => exact ⟨valid.1,valid.2.1⟩
  | reverted => exact valid

theorem materialized {c : Config} (fees : Fees c) {d : Bytes} {m : Image} (a : Actual)
    (dep : m.target.valid = true)
    (small : d.length < 2^256)
    {p : Contract} (pr : Reader.parseFile m.source = some p) (ok : p.layout.Valid)
    (wrong : SourceFault p d = true)
    {n z} (tr : analyze n p.layout m.target.code = some z)
    (bound : z.bound.Fits m.reserve)
    (gives : z.tree.eval (sample p.layout d) = encode p.layout a.asResult) :
    Outcome m d a c := by
  have create := m.target.installs fees.toSchedule dep
  obtain ⟨free,loc,nz,valid⟩ := Found.ready []
  have addr : Found.named (Found.creator Found.initial Found.root) none m.target.init =
      Found.sampleAddress := loc
  rw [loc] at nz valid
  have issued := create Found.initial Found.root none 0 m.target.required 10 (Nat.le_refl _) (Nat.le_refl _)
  simp only [Pair.prediction,free,addr,valid,Bool.false_eq_true,ite_false,ite_true] at issued
  let w := (Sealed.entry c m).world
  let e := frame d
  obtain ⟨live,st,tmp⟩ := m.target.installed c Sealed.checkpoint Found.sampleAddress m.target.required
  have clear : field w e.address = state0 := by
    funext q
    change Gate.readSlot _ Found.sampleAddress q.1 q.2 = 0
    simp only [w, Sealed.entry, Gate.readSlot,st,tmp,ite_self,slotsRead]
    rfl
  refine ⟨small,nz,issued,live,clear,p,pr,framed wrong,?_⟩
  intro fuel gas nf ng
  obtain ⟨r,hit,x,y,b⟩ := machine fees ok tr w e fuel gas
     (Nat.le_trans bound.2 nf) (Nat.le_trans bound.1 ng)
  have same : atEntry p.layout w e = sample p.layout d := clearInput clear
  rw [same,gives] at x
  have full := settles (r:=r) (l:=p.layout) (w:=w) (a:=e.address)
    (code:=m.target.code) (g:=gas) (fee:=m.reserve) (b:=a.asResult) live ⟨x,y,b.grow bound⟩
  refine ⟨settled w r,?_,alternate full.viewOK,full.cost,full.retained⟩
  change invoke c fuel gas w e = _
  have found : (account w e.address).code = m.target.code := live.1
  rw [invoke,found,SolarTV.EVM.State.execute,hit];rfl

def evidence (fuel : Nat) (m : Image) (d : Bytes) (a : Actual) : Bool :=
   m.target.valid && decide (d.length < 2^256) &&
   match Reader.parseFile m.source with
   | none => false
   | some p =>
     decide p.layout.Valid && SourceFault p d &&
     match analyze fuel p.layout m.target.code with
     | none => false
     | some z =>
       let out := z.tree.eval (sample p.layout d)
       let expect := encode p.layout a.asResult
       decide (z.bound.gas ≤ m.reserve.gas ∧ z.bound.steps ≤ m.reserve.steps) &&
         out.ok == expect.ok && out.bytes == expect.bytes

def Counterexample (m : Image) (d : Bytes) (a : Actual) :=
   ∀ c, Fees c → Outcome m d a c ∧ ∀ b, ¬Sound c {m with reserve:=b}

theorem found {fuel m d a} (ok : evidence fuel m d a = true) :
    Counterexample m d a := by
   intro c fees
   unfold evidence at ok
   obtain ⟨basic,test⟩ := (Bool.and_eq_true _ _).mp ok
   simp only [Bool.and_eq_true,decide_eq_true_eq] at basic
   cases h : Reader.parseFile m.source with
   | none => rw [h] at test;contradiction
   | some p =>
     rw [h] at test
     simp only [Bool.and_eq_true,decide_eq_true_eq] at test
     obtain ⟨⟨layout,bad⟩,last⟩ := test
     cases scan : analyze fuel p.layout m.target.code with
     | none => rw [scan] at last;contradiction
     | some z =>
        rw [scan] at last
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at last
        obtain ⟨⟨cap,one⟩,two⟩ := last
        have eq : z.tree.eval (sample p.layout d) = encode p.layout a.asResult := by
          generalize z.tree.eval (sample p.layout d) = x at *
          generalize encode p.layout a.asResult = y at *
          cases x;cases y;congr
        have outcome := materialized fees a basic.1 basic.2 h layout bad scan cap eq
        exact ⟨outcome,conflict outcome⟩

end Fault
end LedgerVM

end
