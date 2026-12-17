import VerifiedCompiler.EVM.Alignment

set_option Elab.async false

section

namespace Persistent
open SolarTV SolarTV.Execution EvmRules
set_option maxRecDepth 15000
set_option maxHeartbeats 1400000

def ready (w : Journal) (a : Address) (bin : List Byte) : Prop :=
  (account w a).code = bin ∧ (account w a).destroyed = false

def atAddr (xs : List Account) (a : Address) : Account :=
  (xs.find? (fun u => u.address == a)).getD {address:=a}

theorem survives (xs : List Account) (a : Address) (live : (atAddr xs a).destroyed = false) :
    atAddr (xs.filter (fun u => !u.destroyed)) a = atAddr xs a := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    by_cases eq : u.address = a
    · have hu : u.destroyed = false := by simpa [atAddr,eq] using live
      simp [atAddr,hu,eq]
    · have hu : atAddr (u::us) a = atAddr us a := by simp [atAddr,eq]
      rw [hu] at live ⊢
      specialize ih live
      cases h : u.destroyed <;> simp [atAddr,eq,h] at ih ⊢ <;> assumption

variable {w : Journal} {a : Address} {bin : List Byte}

theorem finalize (live : ready w a bin) : ready (EVM.State.finalize w) a bin := by
  have h : account (EVM.State.finalize w) a = account w a :=
    survives w.accounts a live.2
  rw [ready,h]
  exact live

theorem deposit (cfg : EVM.State.Config) (ck : Journal) (a : Address) (code : List Byte)
    (gas : Nat) : let w := (Found.installed cfg ck a code gas).world
    ready w a code ∧ (account w a).storage = [] ∧ (account w a).transient = [] := by
  simp only [Found.installed,ready,Found.retrieve,Found.reset,Found.created,and_self]

end Persistent

end

section

namespace Persistent
open SolarTV SolarTV.Execution EvmRules
set_option maxRecDepth 17000
set_option maxHeartbeats 1600000

def atHome (e : World.Environment) (a : Address) : World.Environment :=
  {e with address:=a,codeAddress:=a}

def invoke (cfg : EVM.State.Config) (fuel gas : Nat) (w : Journal)
    (e : World.Environment) : EVM.State.Run :=
  EVM.State.execute fuel cfg w {environment:=e,code:=(account w e.address).code,gas}

end Persistent

end

section

namespace Two
open SolarTV SolarTV.EVM.State EvmRules
set_option maxRecDepth 17000
set_option maxHeartbeats 2400000

def tag (s : List Byte) : Twin.Tag :=
  let d := wordBytes (Keccak.hash s)
  ⟨d[0]?.getD 0,d[1]?.getD 0,d[2]?.getD 0,d[3]?.getD 0⟩

end Two

end

section

namespace SmallImage
open SolarTV SolarTV.EVM.State EvmRules Found
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000

/-!
Any nonempty deployable program up to 255 bytes, not just one output template.
The child executes the precise 17-byte setup. Its account and CREATE2 hashing
use the byte list being proved, not a supplied poststate.
-/
variable {cfg : Config} (p : Gate.Prices cfg)
    (code : List Byte) (lo : 1 ≤ code.length) (hi : code.length < 256)
    (valid : validDeployedCode cfg.fork code = true) (fuel gas : Nat)
    (long : 10 ≤ fuel) (bill : 79 + 200 * code.length ≤ gas)

include hi valid bill in
theorem settle (ck : Journal) (a sender : Address)
    (parent : World.Environment) (v : Word) :
    released cfg ck a (Boot.result code (entered cfg ck sender a v) (env parent sender a v) gas) =
      finish cfg ck a code v gas := by
  have paid : 200 * code.length ≤ gas-Boot.bill code.length := by
    unfold Boot.bill Boot.words
    omega
  by_cases h : v = 0
  · subst v
    rw [noPay,Boot.result,ite_eq_left (show (env parent sender a 0).value=0 by rfl)]
    change released cfg ck a ⟨.success,code,before cfg ck a,gas-Boot.bill code.length,10⟩ =
      finish _ _ _ code _ _
    simp only [released,valid,paid,decide_true,finish,↓reduceIte]
    rfl
  · rw [Boot.result,ite_eq_right (show (env parent sender a v).value≠0 from h),finish,ite_eq_right h]
    rfl

include p lo hi valid long bill
theorem inside (ck : Journal) (a : Address) (parent : World.Environment)
    (cr : Account) (v : Word) :
    produce (run fuel cfg) cfg parent cr v a (Boot.image code) ck gas =
      .ok (finish cfg ck a code v gas) := by
  let src := entered cfg ck cr.address a v
  let child : Frame := {environment:=env parent cr.address a v,code:=[],gas:=0}
  have eval := Boot.runImage p src child gas fuel code lo hi rfl (by omega) long
  change (do
    let r ← run fuel cfg src (Compact.place child [] (Boot.image code) [] gas)
    pure (released cfg ck a r)) = _
  rw [eval]
  exact congrArg Except.ok (settle code hi valid gas bill ck a cr.address parent v)

theorem all (w : Journal) (parent : World.Environment) (salt : Option Word) (v : Word) :
    executeCreation (run fuel cfg) cfg w parent salt v (Boot.image code) gas =
      .ok (expected cfg w parent salt v code gas) := by
  rw [factor,expected]
  dsimp only
  split
  · rfl
  split
  · rfl
  exact inside p code lo hi valid fuel gas long bill _ _ _ _ _
end SmallImage



end

section

namespace Found
open SolarTV SolarTV.EVM.State EvmRules
set_option maxRecDepth 36000
set_option maxHeartbeats 7000000

/-- Single CREATE witness. Its constant was cross-calculated from RLP
using an independent Keccak implementation; equality must reduce here. -/
def sampleAddress : Address := 0xfaa21d6c5fc9bab2ba0a7630e0425623ed8763ee

theorem addressCheck : createAddress 55555 0 = sampleAddress := by decide +kernel

def root : World.Environment := ⟨55555,55555,55555,123,0,0,[],false,1⟩
def initial : Journal := {accounts:=[],original:=[],warmAddresses:=[],warmSlots:=[]}

theorem ready (code : List Byte) :
    let cr := creator initial root
    let a := named cr none (Boot.image code)
    let ck := mark initial cr a
    limit cr root 0 = false ∧ a = sampleAddress ∧ a ≠ 0 ∧ collision ck a = false := by
  have e : named (creator initial root) none (Boot.image code) = sampleAddress := by
    unfold named
    exact addressCheck
  dsimp only
  rw [e]
  decide

end Found

end

section

namespace Flex
open Series SolarTV SolarTV.EVM.State EvmRules
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

theorem afterPrefix (front : List Byte) (value : Word) (rest : List Byte)
    (off : Nat) (eq : front.length = off) :
    readWord (front++(wordBytes value++rest)) off = value := by
  have z : readBytes (front++(wordBytes value++rest)) off 32 = wordBytes value := by
    refine List.ext_getElem (by simp [readBytes]) ?_
    intro i hi hj
    have si : off ≤ off+i := by omega
    have t : front.length ≤ off+i := by omega
    simp only [Execution.readBytes,List.getElem_map,List.getElem_range,
      List.getElem?_append_right t,eq,Nat.add_sub_cancel_left,List.getElem?_append_left hj,
      List.getElem?_eq_getElem hj,Option.getD_some]
  rw [Execution.readWord,z,← BitVec.flattenList_eq_flattenListFast]
  exact Execution.flatten_wordBytes value

end Flex

end
