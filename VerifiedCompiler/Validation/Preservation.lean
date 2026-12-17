import VerifiedCompiler.Validation.Normalize

set_option Elab.async false

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! Exact admission for a real init program and its runtime. The one-byte
    and two-byte PUSH spellings have different code biases, and potentially
    different CREATE2 addresses. No byte ranges are ignored. -/
structure Pair where
  init : Bytes
  code : Bytes

namespace Pair
variable (b : Pair)

def compact := b.init == Boot.image b.code

def deposit (cfg : Config) (ck : Journal) (a : Address) (g : Nat) :=
  if b.compact then Found.installed cfg ck a b.code g
  else Deploy.deposited cfg ck a b.code g

def required :=
  if b.compact then 79 + 200*b.code.length else Deploy.fee b.code.length

def valid : Bool :=
  b.code[0]?.getD 0 == 0x34 && decide (1 ≤ b.code.length ∧ b.code.length ≤ 24576) &&
    (if b.compact then decide (b.code.length < 256) else b.init == Deploy.image b.code)

def prediction (cfg : Config) (w : Journal) (e : Env)
    (salt : Option Word) (v : Word) (gas : Nat) : MessageOutcome :=
  let cr := Found.creator w e
  let a := Found.named cr salt b.init
  let ck := Found.mark w cr a
  if Found.limit cr e v then ⟨0,[],w,gas,0⟩ else
    if collision ck a then ⟨0,[],ck,0,0⟩ else
      if v = 0 then b.deposit cfg ck a gas else ⟨0,[],ck,gas-20,7⟩

def Creates (cfg : Config) :=
  ∀ w e salt amount gas fuel, 10 ≤ fuel → b.required ≤ gas →
    executeCreation (run fuel cfg) cfg w e salt amount b.init gas =
      .ok (b.prediction cfg w e salt amount gas)

variable {cfg : Config} (k : Schedule cfg)
include k

theorem installs (ok : b.valid = true) : b.Creates cfg := by
  intro w e salt v g n time cost
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨hd,lo,hi⟩,choice⟩ := ok
  have good : validDeployedCode cfg.fork b.code = true := by
     rw [validDeployedCode,hd]
     simp [hi]
  by_cases h : b.compact = true
  · rw [ite_eq_left h] at choice
    rw [required,ite_eq_left h] at cost
    have spelling : b.init = Boot.image b.code := eq_of_beq h
    rw [prediction,deposit,ite_eq_left h,spelling]
    exact SmallImage.all k.toPrices b.code lo (of_decide_eq_true choice) good n g time cost w e salt v
  · rw [ite_eq_right h] at choice
    rw [required,ite_eq_right h] at cost
    have spelling : b.init = Deploy.image b.code := eq_of_beq choice
    rw [prediction,deposit,ite_eq_right h,spelling]
    exact Deploy.all k b.code hi good n g time cost w e salt v

omit k in
theorem installed (cfg : Config) (ck : Journal) (a : Address) (g : Nat) :
    let w := (b.deposit cfg ck a g).world
    Persistent.ready w a b.code ∧ (account w a).storage = [] ∧ (account w a).transient = [] := by
  unfold deposit
  split
  · exact Persistent.deposit _ _ _ _ _
  · exact Deploy.codePresent _ _ _ _ _

end Pair

/-! The result of translation validation. There are no tests, optimizer
    internals or path assumptions in this statement. The source is read
    independently from the submitted bytes. -/
structure Image where
  source : Bytes
  target : Pair
  reserve : Budget

abbrev Adequate (b : Budget) (e : Env) (work gas : Nat) :=
  e.input.length < 2^256 ∧ b.steps ≤ work ∧ b.gas ≤ gas

def Complete (w : Journal) (o : Observation) (b : Budget) (gas : Nat) (r : Result) :=
  Program.SourceOutcome w o r ∧
    r.work ≤ b.steps ∧ r.gas ≤ gas ∧ gas ≤ r.gas + b.gas

def One (cfg : Config) (p : WordVM.Reader.File) (m : Image) :=
  ∀ w (e : Env) fuel gas, (account w e.address).code = m.target.code →
    Adequate m.reserve e fuel gas →
    ∃ r, Persistent.invoke cfg fuel gas w e = .ok r ∧
      Complete w (p.eval e) m.reserve gas r

def Every (cfg : Config) (p : WordVM.Reader.File) (m : Image) :=
  ∀ d ∈ p.methods, ∀ (xs : List Word), xs.length = d.inputs →
    ∀ w (e : Env), (account w e.address).code = m.target.code →
    ∃ r, Persistent.invoke cfg m.reserve.steps m.reserve.gas w
      {e with input:=d.encode xs,value:=0} = .ok r ∧
      Complete w (response (d.eval (values xs))) m.reserve m.reserve.gas r

open Persistent (ready atHome)
open Routes (Call)
inductive Chain (cfg : Config) (p : WordVM.Reader.File) (m : Image) (a : Address) :
    Journal → List Call → Prop where
  | done {w} (live : ready w a m.target.code) : Chain cfg p m a w []
  | cons {w} {q : Call} {qs r} (live : ready w a m.target.code)
      (ran : Persistent.invoke cfg q.fuel q.budget w (atHome q.env a) = .ok r)
      (correct : Complete w (p.eval (atHome q.env a)) m.reserve q.budget r)
      (rest : Chain cfg p m a r.world qs) : Chain cfg p m a w (q::qs)

def Histories (cfg : Config) (p : WordVM.Reader.File) (m : Image) :=
  ∀ ck a g (qs : List Call), (∀ q ∈ qs, Adequate m.reserve q.env q.fuel q.budget) →
    let w := (m.target.deposit cfg ck a g).world
    (account w a).storage = [] ∧ (account w a).transient = [] ∧ Chain cfg p m a w qs

def Preserved (cfg : Config) (m : Image) :=
  ∃ p, WordVM.Reader.parse m.source = some p ∧ p.methods ≠ [] ∧
    p.lower.keys.Nodup ∧ m.target.code.length ≤ 24576 ∧
    m.target.required < 2^64 ∧ m.reserve.gas < 2^64 ∧
    m.target.Creates cfg ∧ One cfg p m ∧ Every cfg p m ∧ Histories cfg p m

theorem histories {cfg p m} (step : One cfg p m) : Histories cfg p m := by
  intro ck a g qs all
  obtain ⟨live,s,t⟩ := m.target.installed cfg ck a g
  refine ⟨s,t,?_⟩
  suffices ∀ w, ready w a m.target.code → Chain cfg p m a w qs from this _ live
  induction qs with
  | nil => exact fun _ l => .done l
  | cons q qs ih =>
    intro w l
    obtain ⟨r,ran,correct⟩ := step w (atHome q.env a) q.fuel q.budget l.1 (all q List.mem_cons_self)
    refine .cons l ran correct (ih (fun x hx => all x (List.mem_cons_of_mem _ hx)) _ ?_)
    rw [correct.1.2.2]
    split
    · exact Persistent.finalize l
    exact l

theorem methods {cfg m} {p : WordVM.Reader.File} (step : One cfg p m)
    (keys : p.lower.keys.Nodup) (size : FromSource.accepts p.lower = true) : Every cfg p m := by
  intro d mem xs ar w e has
  have included : d.lower.handler ∈ p.lower.table :=
    List.mem_map.mpr ⟨d.lower,List.mem_map.mpr ⟨d,mem,rfl⟩,rfl⟩
  have small : d.inputs ≤ cap := of_decide_eq_true (List.all_eq_true.mp size _ included)
  have len : (d.encode xs).length < 2^256 := by
    change (wire d.lower.key xs).length < _
    rw [d.lower.payload,ar]
    unfold cap at small
    omega
  rw [←p.canonical keys mem e xs ar]
  exact step w {e with input:=d.encode xs,value:=0} _ _ has ⟨len,(Nat.le_refl _),(Nat.le_refl _)⟩

theorem realized {cfg : Config} {m : Image} {p : WordVM.Reader.File}
    {s : Summary} {n j : Nat} (k : Schedule cfg)
    (cost : s.bound.Fits m.reserve)
    (ok : infer n m.target.code = some s) (size : FromSource.accepts p.lower = true)
    (h : agrees j (FromSource.contract p.lower) s.tree = true) :
    One cfg p m := by
  intro w e fuel gas has enough
  obtain ⟨bytes,hf,hg⟩ := enough
  have hf' := Nat.le_trans cost.2 hf
  have hg' := Nat.le_trans cost.1 hg
  refine ⟨s.observed w e gas,Summary.fetch k ok e w fuel gas hf' hg' has,?_⟩
  have bound := Summary.accounts k ok e
  rw [←p.calls,valid size h e bytes]
  refine ⟨⟨rfl,rfl,rfl⟩,Nat.le_trans bound.2 cost.2,Nat.sub_le _ _,?_⟩
  change gas ≤ gas - (s.bill e).gas + m.reserve.gas
  have := Nat.le_trans bound.1 cost.1
  omega

def verify (n j : Nat) (m : Image) : Bool :=
  match WordVM.Reader.parse m.source with
  | none => false
  | some p =>
    !p.methods.isEmpty && decide p.lower.keys.Nodup && FromSource.accepts p.lower &&
    m.target.valid && decide (m.target.required < 2^64 ∧ m.reserve.gas < 2^64) &&
    match infer n m.target.code with
    | none => false
    | some s => decide (s.bound.gas ≤ m.reserve.gas ∧ s.bound.steps ≤ m.reserve.steps) &&
        agrees j (FromSource.contract p.lower) s.tree

def Certified (m : Image) := ∀ cfg : Config, Schedule cfg → Preserved cfg m

theorem correct {n j : Nat} {m : Image} (proof : verify n j m = true) :
    Certified m := by
  intro cfg k
  unfold verify at proof
  cases h : WordVM.Reader.parse m.source with
  | none => rw [h] at proof;contradiction
  | some p =>
    rw [h] at proof
    simp only [Bool.and_eq_true,decide_eq_true_eq] at proof
    obtain ⟨⟨⟨⟨⟨pop,keys⟩,size⟩,boot⟩,lo,hi⟩,test⟩ := proof
    cases take : infer n m.target.code with
    | none => rw [take] at test;contradiction
    | some s =>
      rw [take] at test
      obtain ⟨g,eq⟩ := (Bool.and_eq_true _ _).mp test
      have spent := of_decide_eq_true g
      have one := realized (m:=m) (p:=p) k spent take size eq
      have a := boot
      simp only [Pair.valid,Bool.and_eq_true,decide_eq_true_eq] at a
      exact ⟨p,h,by intro nil;rw [nil] at pop;contradiction,keys,a.1.2.2,lo,hi,
        m.target.installs k boot,one,methods one keys size,histories one⟩

def packed (src init code : LiteralData.Captured) (gas steps : Nat) : Image :=
  ⟨src.bytes,⟨init.bytes,code.bytes⟩,⟨gas,steps⟩⟩

end Harvest

end
