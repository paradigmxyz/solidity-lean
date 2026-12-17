import VerifiedCompiler.Validation.Preservation

set_option Elab.async false

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! A proposal can improve the emitted code, but cannot create
    a new obligation for the caller. The fallback on the stated language
    has a compiler theorem and is total, whatever the proposals. -/
namespace Driver
open WordVM (Program)
open WordVM.Compiler (Domain)
abbrev File := WordVM.Reader.File

def pack (src : Bytes) (b : Program.Object) : Image :=
  ⟨src,⟨b.init,b.code⟩,⟨b.gas,b.fuel⟩⟩

theorem wide (src : Bytes) (p : Program) :
    (pack src p.emit).target.compact = false := rfl

theorem original {cfg : Config} {src : Bytes} {p : File}
    (srcEq : WordVM.Reader.parse src = some p)
    (checked : p.lower.check = true) (h : Program.Correct cfg p.lower p.lower.emit) :
    Preserved cfg (pack src p.lower.emit) := by
  let m := pack src p.lower.emit
  have cost : m.target.required = p.lower.emit.installGas := by
    unfold m
    rw [Pair.required,wide]
    rfl
  have create : m.target.Creates cfg := by
    intro w e salt v g n work gas
    rw [cost] at gas
    unfold m
    rw [Pair.prediction,Pair.deposit,wide]
    exact h.creation w e salt v g n work gas
  have step : One cfg p m := by
    intro w e n g has enough
    obtain ⟨r,a,b,c⟩ := h.step w e g n has enough.1 enough.2.2 enough.2.1
    rw [p.calls] at b
    obtain ⟨gas,_,time,price⟩ := c
    refine ⟨r,a,b,time,?_,?_⟩
    · omega
    change g ≤ r.gas + p.lower.emit.gas
    omega
  refine ⟨p,srcEq,?_,h.distinct,h.small.1,?_,h.small.2.1,create,step,?_,histories step⟩
  · intro nil
    apply h.nonempty
    simp [WordVM.Reader.File.lower,nil]
  · rw [cost];exact h.small.2.2
  intro d mem xs ar w e has
  have len : (d.encode xs).length < 2^256 := by
    have entry : d.lower.handler ∈ p.lower.table :=
        List.mem_map.mpr ⟨d.lower,List.mem_map.mpr ⟨d,mem,rfl⟩,rfl⟩
    have code : Routes.valid p.lower.table = true := by
      simp only [Program.check,Bool.and_eq_true] at checked
      exact checked.1.2
    have v := List.all_eq_true.mp code _ entry
    have le : d.inputs ≤ 65536 := of_decide_eq_true ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp v).1).1
    change (wire d.lower.key xs).length < _
    rw [d.lower.payload,ar]
    omega
  rw [←p.canonical h.distinct mem e xs ar]
  exact step w {e with input:=d.encode xs,value:=0} _ _ has ⟨len,(Nat.le_refl _),(Nat.le_refl _)⟩

theorem baseline {src : Bytes} {b : Program.Object}
    (built : WordVM.Compiler.compile src = some b) :
    Certified (pack src b) := by
  intro cfg sched
  obtain ⟨p,pr,ok,rfl⟩ := WordVM.Compiler.emitted.mp built
  exact original pr ok (p.lower.sound sched ok)

structure Proposal where
  pair : Pair
  budget : Budget

def Proposal.claim (x : Proposal) (s : Bytes) : Image := ⟨s,x.pair,x.budget⟩

/-- Search for a validated native artifact. No checksum, name or
    producer success flag can bypass validation of the actual object. -/
def prefer (s : Bytes) (n j : Nat) : List Proposal → Option Image
  | [] => none
  | x::xs =>
    let m := x.claim s
    if verify n j m then some m else prefer s n j xs

theorem chosen {s n j offers m} (h : prefer s n j offers = some m) :
    m.source = s ∧ Certified m ∧ ∃ x ∈ offers, m = x.claim s := by
  induction offers with
  | nil => contradiction
  | cons x xs ih =>
    simp only [prefer] at h
    split at h
    next pass =>
      cases h
      exact ⟨rfl,correct pass,x,by simp,rfl⟩
    obtain ⟨a,b,y,c,d⟩ := ih h
    exact ⟨a,b,y,List.mem_cons_of_mem _ c,d⟩

def compile (s : Bytes) (n j : Nat) (offers : List Proposal) : Option Image := do
   let b ← WordVM.Compiler.compile s
   return (prefer s n j offers).getD (pack s b)

theorem issues {s n j offers m} (out : compile s n j offers = some m) :
    Domain s ∧ m.source = s ∧ Certified m := by
  obtain ⟨b,checked,select⟩ := Option.bind_eq_some_iff.mp out
  have dom : Domain s := by
    obtain ⟨f,read,ok,_⟩ := WordVM.Compiler.emitted.mp checked
    exact ⟨f,read,ok⟩
  refine ⟨dom,?_⟩
  change some ((prefer s n j offers).getD (pack s b)) = _ at select
  cases select
  cases choice : prefer s n j offers with
  | none => exact ⟨rfl,baseline checked⟩
  | some y => exact ⟨(chosen choice).1,(chosen choice).2.1⟩

def Guarantee : Prop :=
  (∀ s n j offers, Domain s ↔
    ∃ m, compile s n j offers = some m ∧ m.source = s ∧ Certified m) ∧
  (∀ s n j offers m, compile s n j offers = some m →
    Domain s ∧ m.source = s ∧ Certified m) ∧
  (∀ s n j offers m, Domain s → prefer s n j offers = some m →
    compile s n j offers = some m ∧ Certified m ∧ ∃ x ∈ offers, m = x.claim s)

theorem every : Guarantee := by
  refine ⟨?_,fun _ _ _ _ _ out => issues out,?_⟩
  · intro s n j offers
    constructor
    · intro eligible
      obtain ⟨b,built,_⟩ := (WordVM.Compiler.complete (supported 0) _).mp eligible
      have go : compile s n j offers = some ((prefer s n j offers).getD (pack s b)) := by
        rw [compile,built];rfl
      exact ⟨_,go,(issues go).2⟩
    · rintro ⟨_,emit,_⟩
      exact (issues emit).1
  · intro s n j os m dom found
    obtain ⟨b,built,_⟩ := (WordVM.Compiler.complete (supported 0) _).mp dom
    refine ⟨?_,(chosen found).2⟩
    rw [compile,built,found]
    rfl
end Driver
end Harvest

end
