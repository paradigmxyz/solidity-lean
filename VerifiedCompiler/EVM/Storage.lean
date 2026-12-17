import VerifiedCompiler.EVM.Accounting

set_option Elab.async false

section

/-!
On the actual typed MIR state machine, a second store to the identical
key subsumes an immediately preceding store, in both frame modes.
Conclusion is equality of the *whole* machine frame in ordinary mode.
-/
namespace RewriteM
open SolarTV SolarTV.MIR.State SolarTV.Execution EvmRules
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

theorem lookupSelf (w : Journal) (a : Address) : (account w a).address = a := by
  unfold account
  cases h : w.accounts.find? (fun x => x.address == a) with
  | none => rfl
  | some q =>
    simpa using List.find?_some h

theorem writeTwice (xs : Slots) (k x y : Word) :
    slotsWrite (slotsWrite xs k x) k y = slotsWrite xs k y := by
  simp [slotsWrite, List.filter_filter]

theorem warmTwice (j : Journal) (a : Address) (k : Word) :
    warmSlot (warmSlot j a k) a k = warmSlot j a k := by
  simp [warmSlot]
  split <;> simp_all

def change (u : Account) (t : Bool) (k x : Word) : Account :=
  if t then {u with transient := slotsWrite u.transient k x}
  else {u with storage := slotsWrite u.storage k x}

@[simp] theorem sameAddress (u : Account) (t : Bool) (k x : Word) :
    (change u t k x).address = u.address := by cases t <;> rfl

theorem lastWord (u : Account) (t : Bool) (k x y : Word) :
    change (change u t k x) t k y = change u t k y := by
  cases t <;> simp [change]

def openSlot (j : Journal) (a : Address) (t : Bool) (k : Word) :=
  if t then j else warmSlot j a k

def storeWorld (j : Journal) (a : Address) (t : Bool) (k x : Word) :=
  putAccount (openSlot j a t k) (change (account j a) t k x)

theorem fetch (j : Journal) (a : Address) (t : Bool) (k x : Word) :
    account (storeWorld j a t k x) a = change (account j a) t k x := by
  unfold storeWorld
  generalize openSlot j a t k = j'
  have ha := lookupSelf j a
  generalize hu : account j a = u at *
  simp only [putAccount,account,List.find?_cons,sameAddress,ha,beq_self_eq_true]
  rfl

theorem replaceTwice (j : Journal) (a b : Account) (eq : a.address = b.address) :
    putAccount (putAccount j a) b = putAccount j b := by
  simp [putAccount,eq,List.filter_filter]

theorem openTwice (j : Journal) (a : Address) (t : Bool) (k : Word) (u : Account) :
    openSlot (putAccount (openSlot j a t k) u) a t k = putAccount (openSlot j a t k) u := by
  cases t
  · show putAccount (warmSlot (warmSlot j a k) a k) u = putAccount (warmSlot j a k) u
    rw [warmTwice]
  · rfl

theorem overwrite (j : Journal) (a : Address) (t : Bool) (k x y : Word) :
    storeWorld (storeWorld j a t k x) a t k y = storeWorld j a t k y := by
  change putAccount _ (change (account (storeWorld j a t k x) a) t k y) = _
  rw [fetch,lastWord]
  unfold storeWorld
  rw [openTwice,replaceTwice _ _ _ (by simp)]

end RewriteM

end

section

namespace Deposit
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 24000
set_option maxHeartbeats 8200000

def tag (t : Bool) : Byte := if t then 0x5d else 0x55

structure Table (cfg : Config) : Prop extends Book cfg where
  store : ∀ t, ∃ price, available cfg (tag t).toNat = opInfo price 2 0

def fee (world : Journal) (owner : Address) (t : Bool) (k v : Word) : Storage.Price :=
  if t then ⟨100,0⟩ else
  let old := account world owner
  let original := slotsRead ((world.original.find? (fun x => x.address == owner)).getD {address := owner}).storage k
  Storage.writePrice .osaka (world.warmSlots.contains (owner,k)) original
    (slotsRead old.storage k) v

def commit (world : Journal) (owner : Address) (t : Bool) (k v : Word) : Journal :=
  { (RewriteM.storeWorld world owner t k v) with
    refund := world.refund + (fee world owner t k v).refund}

theorem charge (j : Journal) (owner : Address) (t : Bool) (k v : Word) :
    (fee j owner t k v).gas ≤ 22100 := by
  unfold fee
  cases t
  · simp only [Bool.false_eq_true,↓reduceIte]
    generalize slotsRead _ k = x
    generalize slotsRead _ k = y
    generalize j.warmSlots.contains (owner,k) = warm
    have london : Fork.osaka.atLeast .berlin = true := by rfl
    have net : Storage.netMetered .osaka = true := by rfl
    cases warm <;>
      simp only [Storage.writePrice,Storage.readPrice,london,net, Bool.not_true,
        Bool.not_false,Bool.false_eq_true,Bool.true_and,↓reduceIte] <;>
      split <;> first | (dsimp only; decide) | (split <;>
        first | (dsimp only; decide) | (split <;> dsimp only <;> decide))
  · exact show (100 : Nat) ≤ 22100 by decide

def effect (w : Journal) (env : World.Environment) (t : Bool) (k v : Word)
    (fr : Frame) (pre post : List Byte) (s : List Word) (g : Nat) : Action :=
  let price := fee w env.address t k v
  if env.isStatic then stepFailed w else
  if !t && g ≤ 2300 then stepExhausted w else
  if g < price.gas then stepExhausted w else
  .ok (.next (commit w env.address t k v)
    (place fr (pre++[tag t]) post s (g-price.gas)))

theorem actual {cfg : Config} (ht : Table cfg) (w : Journal) (fr : Frame)
    (pre post : List Byte) (s : List Word) (g : Nat) (t : Bool) (k v : Word)
    (limit : s.length+2 ≤ 1024) :
    instruction cfg w (place fr pre (tag t::post) (k::v::s) g) =
      effect w fr.environment t k v fr pre post s g := by
  obtain ⟨price,pin⟩ := ht.store t
  rw [headStep ht.toBook _ _ _ _ _ _ _ _ _ _ pin (by simp) (by simp;omega)]
  have p : cfg.fork = .osaka := ht.fork
  cases t
  · change (if fr.environment.isStatic then stepFailed w else
        if cfg.fork.atLeast .istanbul && g ≤ 2300 then stepExhausted w else
        if g < (Storage.writePrice cfg.fork (w.warmSlots.contains (fr.environment.address,k))
          (slotsRead ((w.original.find? (fun x => x.address == fr.environment.address)).getD
            {address := fr.environment.address}).storage k)
          (slotsRead (account w fr.environment.address).storage k) v).gas then stepExhausted w
        else _) = _
    rw [p]
    simp only [effect,tag,place,List.append_assoc,List.cons_append,List.nil_append,
      List.length_append,List.length_cons,List.length_nil]
    rfl
  · simp only [effect,tag,place,List.append_assoc,List.cons_append,List.nil_append,
      List.length_append,List.length_cons,List.length_nil]
    rfl

end Deposit

end

section

namespace Deposit
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 16000
set_option maxHeartbeats 5800000

def partialSchedule (n : Nat) : Opcode :=
  if n = 0x5f then opInfo 2 0 1
  else if 0x60 ≤ n ∧ n ≤ 0x7f then opInfo 3 0 1
  else if n = 0x19 then opInfo 3 1 1
  else if n = 0x1b ∨ n = 0x1c then opInfo 3 2 1
  else if n = 2 ∨ n = 4 then opInfo 5 2 1
  else if n = 0x55 then opInfo 5000 2 0
  else if n = 0x5d then opInfo 100 2 0
  else ⟨false,0,0,0,0⟩

end Deposit

end

section

namespace Compact
open SolarTV SolarTV.EVM.State EvmRules
set_option maxRecDepth 17000
set_option maxHeartbeats 7200000

structure Plus (cfg : Config) : Prop extends Deposit.Table cfg where
  dup : available cfg 0x80 = opInfo 3 1 2

theorem duplicate {cfg : Config} (ht : Plus cfg) (x : Word) (s : List Word)
    (room : s.length+2 ≤ 1024) :
    Acts cfg [0x80] 3 1 (x::s) (x::x::s) := by
  intro j fr pre post g
  refine .cons ?_ .nil
  change instruction cfg j (place fr pre (0x80::post) (x::s) (g+3)) = _
  rw [headStep ht.toBook _ _ _ _ _ _ 0x80 _ _ _ ht.dup (by simp) (by simp;omega)]
  let input := place fr pre (0x80::post) (x::s) (g+3)
  change (if g+3 < 3 then stepExhausted j else
    next j {input with gas := g+3-3} (x::x::s)) = _
  rw [ite_eq_right (by omega)]
  simp [input,place,next]

end Compact

end
