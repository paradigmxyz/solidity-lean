import VerifiedCompiler.Source.Unit

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Public boundary of this compiler. A certificate is relative to the
    literal independent parser, not a supplied AST. The full text must
    parse, all ABI selectors must be different, the stack and result
    memory must fit and the EIP-170 and gas limits must hold. No calls
    or traces, and no proof search outcomes, occur in admission. -/
namespace Compiler
open Program (Object SourceOutcome accounts)
open Reader (Decl File parse)
open Persistent (invoke)
abbrev Source := List Byte

def compile (src : Source) : Option Object :=
  (parse src).bind (fun f => f.lower.compile)

def Domain (src : Source) : Prop :=
  ∃ f, parse src = some f ∧ f.lower.check = true

/-- No restrictions on the size, payment or contents of the calldata
    beyond the width represented by CALLDATASIZE. In particular, invalid
    calls are *not* dropped from the quantifier in the result. -/
def Calls (cfg : Config) (f : File) (b : Object) : Prop :=
  ∀ w (e : Env) fuel gas, (account w e.address).code = b.code →
    e.input.length < 2^256 → b.fuel ≤ fuel → b.gas ≤ gas →
    ∃ r, invoke cfg fuel gas w e = .ok r ∧
      SourceOutcome w (f.eval e) r ∧ accounts f.lower e b gas r

def Covers (cfg : Config) (f : File) (b : Object) : Prop :=
  ∀ d ∈ f.methods, ∀ (xs : List Word), xs.length = d.inputs →
    ∀ w (e : Env), (account w e.address).code = b.code →
    ∃ r, invoke cfg b.fuel b.gas w {e with input:=d.encode xs,value:=0} = .ok r ∧
      SourceOutcome w (response (d.eval (values xs))) r

structure Realizes (cfg : Config) (f : File) (b : Object) : Prop where
  preservation : Program.Correct cfg f.lower b
  calls : Calls cfg f b
  methods : Covers cfg f b

def Correct (cfg : Config) (src : Source) (b : Object) : Prop :=
  ∃ f, parse src = some f ∧ Realizes cfg f b

theorem realize {cfg : Config} {f : File} {b : Object} (h : Program.Correct cfg f.lower b) :
    Realizes cfg f b := by
  refine ⟨h,?_,?_⟩
  · intro w e n g has bound fuel gas
    rw [← f.calls e]
    exact h.step w e g n has bound gas fuel
  · intro d hd xs arity w e has
    rw [← d.lowering]
    exact h.each d.lower (List.mem_map.mpr ⟨_,hd,rfl⟩) w e xs arity has

theorem emitted {src : Source} {b : Object} :
    compile src = some b ↔
      ∃ f, parse src = some f ∧ f.lower.check = true ∧ b = f.lower.emit := by
  unfold compile
  cases e : parse src with
  | none => simp
  | some f =>
    simp only [Option.bind_some, Option.some.injEq, exists_eq_left',Program.compile]
    split <;> rename_i v <;> simp [v,eq_comm]

theorem success {cfg : Config} (fees : Schedule cfg) (src : Source) (b : Object)
    (made : compile src = some b) : Correct cfg src b := by
  obtain ⟨f,r,ok,rfl⟩ := emitted.mp made
  exact ⟨f,r,realize (f.lower.sound fees ok)⟩

theorem complete {cfg : Config} (fees : Schedule cfg) (src : Source) :
    Domain src ↔ ∃ b, compile src = some b ∧ Correct cfg src b := by
  constructor
  · rintro ⟨f,r,h⟩
    have issued := emitted.mpr ⟨f,r,h,rfl⟩
    exact ⟨_,issued,success fees src _ issued⟩
  · rintro ⟨b,h,_⟩
    obtain ⟨f,e,v,_⟩ := emitted.mp h
    exact ⟨_,e,v⟩

theorem main (root : Address) :
    (∀ src, Domain src ↔ ∃ b, compile src = some b ∧ Correct (osaka root) src b) ∧
    (∀ src b, compile src = some b → Correct (osaka root) src b) :=
  ⟨complete (supported root),success (supported root)⟩

end Compiler
end WordVM

end
