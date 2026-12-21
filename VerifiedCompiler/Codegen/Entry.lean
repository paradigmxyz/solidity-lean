import VerifiedCompiler.Codegen.Deployment

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! The actual EVM account code is fetched anew on every call.
    A failed invocation leaves the journal unchanged. A successful one
    finalizes it. This is not a transaction-inclusion theorem. -/
namespace Routes
open Persistent (atHome ready invoke)

def gas (t : Table) := reads.gas + gasCeiling t
def work (t : Table) := reads.steps + workCeiling t

theorem consumed (t : Table) (e : Env) :
    (charged e t).steps ≤ work t ∧ (charged e t).gas ≤ gas t :=
  ⟨Nat.add_le_add_left (budget e t _).2 _,Nat.add_le_add_left (budget e t _).1 _⟩

def raw (t : Table) (w : Journal) (e : Env) (g : Nat) : Result :=
  let ans := observe e t
  ⟨if ans.ok then .success else .reverted,ans.bytes,w,g-(charged e t).gas,(charged e t).steps⟩

def observed (t : Table) (w : Journal) (e : Env) (g : Nat) : Result :=
  let r := raw t w e g
  {r with world := if (observe e t).ok then finalize w else w}

def funded (t : Table) (e : Env) (fuel g : Nat) : Prop :=
  e.input.length < 2^256 ∧ work t ≤ fuel ∧ gas t ≤ g

structure Contract (t : Table) : Prop where
  methods : valid t = true
  space : (runtime t).length ≤ 24576

variable {cfg : Config} {t : Table} (k : Schedule cfg) (h : Contract t)
include k h

theorem evaluate (w : Journal) (e : Env) (fuel g : Nat) (ok : funded t e fuel g) :
    run fuel cfg w {environment:=e,code:=runtime t,gas:=g} = .ok (raw t w e g) := by
  let f : Frame := {environment:=e,code:=[],gas:=0}
  let p := charged e t
  obtain ⟨clean,hf,hg⟩ := ok
  have hf' : p.steps ≤ fuel := Nat.le_trans (consumed t e).1 hf
  have hg' : p.gas ≤ g := Nat.le_trans (consumed t e).2 hg
  have result := responds k f rfl t h.methods clean (Nat.le_trans h.space (by decide))
    w [] [] (g-p.gas) (fuel-p.steps) rfl Align.empty
  change run (fuel-p.steps+p.steps) cfg w
     (place f [] (p.bytes++[]) [] (g-p.gas+p.gas)) = _ at result
  rw [Nat.sub_add_cancel hf',Nat.sub_add_cancel hg',List.append_nil,show p.bytes=runtime t from emits _ _] at result
  exact result

theorem fetch (w : Journal) (e : Env) (fuel g : Nat) (ok : funded t e fuel g)
    (has : (account w e.address).code = runtime t) :
    invoke cfg fuel g w e = .ok (observed t w e g) := by
  rw [invoke,has,SolarTV.EVM.State.execute,evaluate k h w e fuel g ok]
  cases r : (observe e t).ok <;> simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,
    observed,raw,r] <;> rfl

structure Call where
  env : Env
  fuel : Nat
  budget : Nat

inductive Chain (cfg : Config) (t : Table) (a : Address) : Journal → List Call → Prop
  | done {w} (installed : ready w a (runtime t)) : Chain cfg t a w []
  | step {w c cs} (installed : ready w a (runtime t))
      (actual : invoke cfg c.fuel c.budget w (atHome c.env a) =
        .ok (observed t w (atHome c.env a) c.budget))
      (remainder : Chain cfg t a (observed t w (atHome c.env a) c.budget).world cs) :
      Chain cfg t a w (c::cs)

def Allowed (t : Table) (cs : List Call) :=
  ∀ c ∈ cs, funded t c.env c.fuel c.budget

theorem history (a : Address) (cs : List Call) (admitCalls : Allowed t cs)
    (w : Journal) (live : ready w a (runtime t)) : Chain cfg t a w cs := by
  induction cs generalizing w with
  | nil => exact .done live
  | cons x xs ih =>
    have spend : funded t (atHome x.env a) x.fuel x.budget := admitCalls x (by simp)
    refine .step live (fetch k h w _ _ _ spend live.1)
      (ih (fun c hc => admitCalls c (List.mem_cons_of_mem _ hc)) _ ?_)
    change ready (if (observe (atHome x.env a) t).ok then finalize w else w) a (runtime t)
    split
    · exact Persistent.finalize live
    exact live

end Routes
end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Calldata, signatures and selector completeness. The ABI contains
    uint/uint256 arguments; no padding or cleaning is assumed. -/
open Source (ascii)
structure Method where
  name : List Byte
  args : Nat
  results : Nat
  body : Body

abbrev Program := List Method
def wire (key : Twin.Tag) (xs : List Word) := key.bytes ++ xs.flatMap wordBytes
def values (xs : List Word) : Input := fun i => xs[i]?.getD 0

namespace Method
variable (f : Method)
def signature := f.name ++ [40] ++
   List.intercalate [44] (List.replicate f.args (ascii "uint256")) ++ [41]
def key := Two.tag f.signature
def handler : Handler := ⟨f.key.key,f.args,f.results,f.body⟩

theorem payload (xs : List Word) : (wire f.key xs).length = 4+32*xs.length := by
  rw [wire,List.length_append,Tape.sizeWords];rfl

theorem delivers (xs : List Word) : (wire f.key xs).take 4 = f.key.bytes := by
  rw [wire,show 4 = f.key.bytes.length by rfl,List.take_left]

theorem recover (xs : List Word) (h : xs.length = f.args) :
    arguments f.args (wire f.key xs) = values xs := by
  funext i
  unfold arguments values
  by_cases small : i < f.args
  · rw [ite_eq_left small]
    exact Tape.readOne xs f.key.bytes i
  rw [ite_eq_right small,List.getElem?_eq_none (by omega)]
  rfl

theorem matchPrefix (e : Env) (wide : 4 ≤ e.input.length) :
    f.handler.sel = Gate.selector e.input ↔ e.input.take 4 = f.key.bytes := by
  rw [Gate.firstFour,eq_comm];exact Twin.tagMatch _ _ wide

theorem short (e : Env) (small : e.input.length < 4) :
    f.handler.invoke e = deny := by
  have fail : ¬ f.handler.accepts e := by
    intro h
    have le := h.2
    unfold Handler.minBytes at le
    omega
  rw [Handler.invoke,ite_eq_right fail]
end Method

namespace Program
def table (p : Program) : Routes.Table := p.map Method.handler
def keys (p : Program) := p.map (fun f => f.key.key)

def matchInput (e : Env) : Program → Observation
 | [] => deny
 | f::fs =>
   if e.input.take 4 = f.key.bytes then
     if e.value = 0 ∧ 4+32*f.args ≤ e.input.length then
        response (f.body.eval (arguments f.args e.input))
     else deny
   else matchInput e fs

def denote (p : Program) (e : Env) :=
  if e.input.length < 4 then deny else matchInput e p

theorem dispatch (p : Program) (e : Env) :
    Routes.observe e (table p) = denote p e := by
  induction p with
  | nil => simp [denote,matchInput,table,Routes.observe]
  | cons f fs ih =>
    change Routes.observe e (f.handler :: table fs) = _
    rw [Routes.observe,ih]
    by_cases size : e.input.length < 4
    · simp [denote,size,f.short e size]
    rw [denote,denote,ite_eq_right size,ite_eq_right size,matchInput]
    by_cases eq : e.input.take 4 = f.key.bytes
    · rw [ite_eq_left ((f.matchPrefix e (by omega)).mpr eq),ite_eq_left eq]
      rfl
    · rw [ite_eq_right (mt (f.matchPrefix e (by omega)).mp eq),ite_eq_right eq]

theorem applyMethod (p : Program) (unique : (keys p).Nodup)
    {f : Method} (included : f ∈ p) (e : Env) (xs : List Word) (h : xs.length = f.args) :
    let env := {e with input := wire f.key xs,value := 0}
    Routes.observe env (table p) = response (f.body.eval (values xs)) := by
  intro env
  have len : env.input.length = 4+32*f.args := by simp only [env,f.payload,h]
  have right : f.handler.sel = Gate.selector env.input :=
     (f.matchPrefix env (by omega)).mpr (f.delivers xs)
  induction p with
  | nil => simp at included
  | cons g gs ih =>
    simp only [keys,List.map_cons,List.nodup_cons] at unique
    change Routes.observe env (g.handler::table gs) = _
    rw [Routes.observe]
    rcases List.mem_cons.mp included with eq|later
    · subst g
      have pass : f.handler.accepts env := ⟨rfl,Nat.le_of_eq len.symm⟩
      rw [ite_eq_left right,Handler.invoke,ite_eq_left pass]
      exact congrArg (fun s => response (f.body.eval s)) (f.recover xs h)
    · have no : g.handler.sel ≠ Gate.selector env.input := by
        rw [←right]
        intro eq
        exact unique.1 (List.mem_map.mpr ⟨f,later,eq.symm⟩)
      rw [ite_eq_right no]
      exact ih unique.2 later
end Program
end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! End-to-end compiler for the resolved source language. This
    is a theorem on arbitrary programs, not a finite run comparison. -/
namespace Program
open Routes (runtime charged funded Allowed Chain)
open Persistent (invoke ready)

structure Object where
  init : List Byte
  code : List Byte
  gas : Nat
  fuel : Nat
  installGas : Nat

variable (p : Program)
def emit : Object :=
  let bin := runtime p.table
  ⟨Deploy.image bin,bin,Routes.gas p.table,Routes.work p.table,Deploy.fee bin.length⟩

def check : Bool :=
  !p.isEmpty && decide (p.keys.Nodup) && Routes.valid p.table &&
    decide (p.emit.code.length ≤ 24576 ∧ p.emit.gas < 2^64 ∧ p.emit.installGas < 2^64)

def compile : Option Object := if p.check then some p.emit else none

theorem existsObject : p.check = true ↔ ∃ b, p.compile = some b := by
  simp [compile]

def SourceOutcome (w : Journal) (o : Observation) (r : Result) :=
  r.stop = (if o.ok then .success else .reverted) ∧ r.data = o.bytes ∧
    r.world = (if o.ok then finalize w else w)

def accounts (p : Program) (e : Env) (b : Object) (g : Nat) (r : Result) :=
  r.gas + (charged e p.table).gas = g ∧
  r.work = (charged e p.table).steps ∧ r.work ≤ b.fuel ∧ (charged e p.table).gas ≤ b.gas

structure Correct (cfg : Config) (p : Program) (b : Object) : Prop where
  nonempty : p ≠ []
  distinct : p.keys.Nodup
  small : b.code.length ≤ 24576 ∧ b.gas < 2^64 ∧ b.installGas < 2^64
  creation : ∀ w e salt amount g fuel, 10 ≤ fuel → b.installGas ≤ g →
    executeCreation (run fuel cfg) cfg w e salt amount b.init g =
      .ok (Deploy.expected cfg w e salt amount b.code g)
  step : ∀ w e g n, (account w e.address).code = b.code →
    e.input.length < 2^256 → b.gas ≤ g → b.fuel ≤ n →
    ∃ r, invoke cfg n g w e = .ok r ∧ SourceOutcome w (p.denote e) r ∧ accounts p e b g r
  each : ∀ f ∈ p, ∀ w (e : Env) xs, xs.length = f.args →
    (account w e.address).code = b.code →
    ∃ r, invoke cfg b.fuel b.gas w {e with input:=wire f.key xs,value:=0} = .ok r ∧
      SourceOutcome w (response (f.body.eval (values xs))) r
  history : ∀ ck a g cs, Allowed p.table cs →
    let w := (Deploy.deposited cfg ck a b.code g).world
    ready w a b.code ∧ (account w a).storage = [] ∧
      (account w a).transient = [] ∧ Chain cfg p.table a w cs

theorem answer (w : Journal) (e : Env) (g : Nat) (enough : p.emit.gas ≤ g) :
    let r := Routes.observed p.table w e g
    SourceOutcome w (p.denote e) r ∧ accounts p e p.emit g r := by
  have used := Routes.consumed p.table e
  have safe : (charged e p.table).gas ≤ g := Nat.le_trans used.2 enough
  refine ⟨?_,Nat.sub_add_cancel safe,rfl,used.1,used.2⟩
  rw [←dispatch];exact ⟨rfl,rfl,rfl⟩

theorem sound {cfg : Config} (k : Schedule cfg) (ok : p.check = true) :
    Correct cfg p p.emit := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨someFn,keys⟩,good⟩,small⟩ := ok
  have health : Routes.Contract p.table := ⟨good,small.1⟩
  refine ⟨?_,keys,small,?_,?_,?_,?_⟩
  · intro nil
    rw [nil] at someFn
    contradiction
  · intro w e salt amount g n steps header
    exact Deploy.all k _ small.1 (Deploy.acceptable _ _ small.1) n g steps header w e salt amount
  · intro w e g n has fit gas fuel
    exact ⟨_,Routes.fetch k health w e n g ⟨fit,fuel,gas⟩ has,p.answer w e g gas⟩
  · intro f member w e xs count has
    have valid : f.handler.valid = true := List.all_eq_true.mp good _ (List.mem_map.mpr ⟨f,member,rfl⟩)
    have le : f.args ≤ 65536 := of_decide_eq_true ((Bool.and_eq_true _ _).mp
       ((Bool.and_eq_true _ _).mp valid).1).1
    let m := {e with input:=wire f.key xs,value:=0}
    have length : m.input.length < 2^256 := by
      simp only [m,f.payload,count]
      omega
    have obs : p.denote m = response (f.body.eval (values xs)) :=
      (dispatch p m).symm.trans (applyMethod p keys member e xs count)
    refine ⟨_,Routes.fetch k health w m p.emit.fuel p.emit.gas ⟨length,(Nat.le_refl _),(Nat.le_refl _)⟩ has,?_⟩
    rw [←obs]
    exact (p.answer w m _ (Nat.le_refl _)).1
  · intro ck a g cs pre
    have installed := Deploy.codePresent cfg ck a p.emit.code g
    exact ⟨installed.1,installed.2.1,installed.2.2,
      Routes.history k health a cs pre _ installed.1⟩

theorem complete {cfg : Config} (k : Schedule cfg) :
    p.check = true ↔ ∃ b, p.compile = some b ∧ Correct cfg p b := by
  constructor
  · intro h
    exact ⟨_,ite_eq_left h,p.sound k h⟩
  · rintro ⟨b,eq,_⟩
    exact p.existsObject.mpr ⟨b,eq⟩

end Program
end WordVM

end
