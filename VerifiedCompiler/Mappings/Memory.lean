import VerifiedCompiler.Product.Index

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Keyed

/-! Only the KECCAK256 charge changes on the touched instructions. -/
open Gate

def hashInfo : Opcode := ⟨true,30,6,2,1⟩
structure Tariff (c : Config) : Prop extends Fees c where
  hash : available c 0x20 = hashInfo

def cost (n : Nat) := if n = 0x20 then hashInfo else opPrice n

def profile (root : Address) : Config :=
  {fork:=.osaka,root,opcodes:=(List.range 256).map cost}

theorem priceAt (root : Address) (n : Nat) (hi : n < 256) :
    available (profile root) n = cost n := by
  simp [profile,available,hi]

theorem inherited (root : Address) : Series.Tariff (profile root) := by
  have active : ∀ n, 1 ≤ n → n ≤ 32 → available (profile root) (0x5f+n) = opInfo 3 0 1 := by
    intro n lo hi
    rw [priceAt _ _ (by omega)]
    have h : ∀ i : Fin 32, cost (0x5f+(i.val+1))=opInfo 3 0 1 := by decide +kernel
    simpa [Nat.sub_add_cancel lo] using h ⟨n-1,by omega⟩
  have book : Book (profile root) := by
    refine ⟨rfl,?_,active,?_,?_,?_,?_,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  have tab : Deposit.Table (profile root) := by
    refine ⟨book,?_⟩
    intro t
    cases t with
    | false => exact ⟨5000,priceAt root 0x55 (by decide)⟩
    | true => exact ⟨100,priceAt root 0x5d (by decide)⟩
  have plus : Plus (profile root) := ⟨tab,priceAt root 0x80 (by decide)⟩
  have gets : ∀ t, ∃ cost, available (profile root) (Gate.load t).toNat = opInfo cost 1 1 := by
    intro t
    cases t with
    | false => exact ⟨2100,priceAt root 0x54 (by decide)⟩
    | true => exact ⟨100,priceAt root 0x5c (by decide)⟩
  have gate : Prices (profile root) := by
    refine ⟨plus,?_,?_,?_,?_,?_,?_,?_,?_,gets,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  have more : Fused.Table (profile root) := by
    refine ⟨gate,?_,?_,?_,?_,?_⟩
    all_goals rw [priceAt _ _ (by decide)];rfl
  refine ⟨more,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [priceAt _ _ (by decide)];rfl

theorem original (root : Address) : Tape.Tariff (profile root) := by
  refine ⟨inherited root,?_,?_,?_⟩
  · intro n
    rw [priceAt root _ (by omega)]
    rw [cost,ite_eq_right (by omega),opPrice,ite_eq_right (by omega),price,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),show 128+n.val-128=n.val by omega]
  · intro n
    rw [priceAt root _ (by omega)]
    rw [cost,ite_eq_right (by omega),opPrice,ite_eq_right (by omega),price,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),show 144+n.val-144=n.val by omega]
  · exact priceAt root 80 (by decide)

theorem prices (root : Address) : Native.Tariff (profile root) :=
  ⟨original root,priceAt root 0x11 (by decide),priceAt root 0x15 (by decide)⟩

theorem oldRules (root : Address) : Schedule (profile root) := by
  refine ⟨prices root,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [priceAt root _ (by decide)];rfl

theorem covered (r : Address) : Fees (profile r) := by
  refine ⟨oldRules r,?_,?_,?_,?_,?_⟩
  all_goals rw [priceAt r _ (by decide)];rfl

theorem realized (r : Address) : Tariff (profile r) :=
  ⟨covered r,priceAt r 0x20 (by decide)⟩

variable {c : Config} (k : Tariff c)
include k

theorem hashStep (j : Journal) (f : Frame) (a b : Bytes) (s xs : List Word)
    (g : Nat) (room : s.length+2 ≤ 1024) (bound : xs.length < 2048) :
    instruction c j (place (stamped f xs) a (0x20::b)
      (0::pointer xs.length::s) (g+(30+6*xs.length))) =
      .ok (.next j (place (stamped f xs) (a++[0x20]) b (Keccak.hash (flatten xs)::s) g)) := by
  let u := place (stamped f xs) a (0x20::b) (0::pointer xs.length::s) (g+(30+6*xs.length))
  have hd : instruction c j u = decodeHead c j u 0x20 hashInfo := by
    have atpc : (a++(0x20::b))[a.length]? = some 0x20 := by simp
    have within : ¬a.length ≥ (a++(0x20::b)).length := by simp
    have old : c.fork.atLeast .amsterdam = false := by rw [k.fork]; rfl
    rw [onByte]
    simp only [u,place,within,↓reduceIte,atpc,Option.getD_some,
        show (0x20:Byte).toNat = 32 by decide,k.hash]
    rw [splitDecoder]
    simp only [hashInfo,List.length_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      old,Bool.false_and]
    apply ite_eq_right
    intro h
    rw [Bool.or_eq_true] at h
    rcases h with h|h <;> have := of_decide_eq_true h <;> omega
  rw [hd]
  change (withMemory j u (30+6*(((pointer xs.length).toNat+31)/32)) 0
    (pointer xs.length).toNat fun q => SolarTV.EVM.State.next j q
      (Keccak.hash (readBytes q.memory 0 (pointer xs.length).toNat)::s)) = _
  have ptr : (pointer xs.length).toNat = 32*xs.length := by
    simp [pointer,Tape.writeAt,Series.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 32*xs.length < 2^256 by omega)]
  rw [ptr]
  have len : u.memory.length = 32*xs.length := byteCount _
  have same : requiredWords u.memory 0 (32*xs.length) = memoryWords u.memory := by
    simp [requiredWords,memoryWords,len];omega
  have add : expand u.memory 0 (32*xs.length) = .ok (flatten xs) := by
    simp [expand,same,memoryWords,len,show ¬32*xs.length > 65536 by omega]
    rfl
  have gas : ¬u.gas < 30+6*xs.length := by simp [u,place]
  simp only [withMemory,show (32*xs.length+31)/32 = xs.length by omega,memoryCharge,
      same,Nat.sub_self,Nat.add_zero,gas,↓reduceIte,add,Bind.bind,Except.bind,fullRead]
  simp [u,place,SolarTV.EVM.State.next,stamped]

/-- Hash the precise scratch words. No injectivity hypothesis. -/
theorem digest {o : Start} {p : Site} {s : Registers} {z : Chart} {w : Word}
    (room : p.remaining.length+2 ≤ 1024) (size : p.output.length < 2048)
    (eq : Keccak.hash (flatten (p.output.map (Signal.eval o.args))) = w)
    (tail : RunsAt c o (p.after 0x20 [.literal w]) s z) :
    RunsAt c o (p.onOp 0x20 [.literal 0, .literal (pointer p.output.length)]) s
     (z.next (30+6*p.output.length)) := by
  apply LedgerVM.advance (edge:=⟨_,30+6*p.output.length⟩) _ tail
  intro j g
  refine .cons ?_ .nil
  have h := hashStep k j o.frame p.pre p.suffix (p.stk o)
    (showAt o.environment (useStack o.pin p.output)) g (by rwa [p.fits])
    (by rwa [count,preserveStack])
  rw [count,preserveStack,materialize] at h
  change Keccak.hash (flatten (List.map (Signal.eval (input o.pin o.environment)) p.output)) = w at eq
  rw [eq] at h
  rw [←materialize] at h
  exact h
end Keyed
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Keyed

/-! KECCAK256 leaves its memory footprint behind. A result or panic
    may overwrite either word without another expansion charge. -/
theorem first (x y z : Word) :
    writeBytes (flatten [x,y]) 0 (wordBytes z) = flatten [z,y] := by
  simp only [flatten,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [Execution.writeBytes,List.getElem_mapIdx]
  by_cases lt : i < 32
  · have mem : i < (wordBytes z).length := by simpa
    simp [lt,List.getElem_append_left]
  · have le : 32 ≤ i := Nat.le_of_not_gt lt
    simp [lt,le,List.getElem_append_right]

theorem second (x y z : Word) :
    writeBytes (flatten [x,y]) 32 (wordBytes z) = flatten [x,z] := by
  simp only [flatten,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simpa using Series.tailCopy (wordBytes x) (wordBytes y) (wordBytes z) (by simp)

theorem peek (x y : Word) : readBytes (flatten [x,y]) 0 32 = wordBytes x := by
   simp only [flatten,List.flatMap_cons,List.flatMap_nil,List.append_nil]
   apply List.ext_getElem
   · simp [readBytes]
   intro i hi hj
   simp [readBytes,List.getElem?_append_left hj,List.getElem?_eq_getElem hj]

variable {c : Config} (k : Schedule c) (j : Journal) (f : Frame)
   (a b : Bytes) (g : Nat) (x : Word) (s : List Word) (fit : s.length+2 < 1024)
include k fit

theorem low (v y : Word) :
    instruction c j (place (stamped f [v,x]) a (0x52::b) (0::y::s) (g+3)) =
      .ok (.next j (place (stamped f [y,x]) (a++[0x52]) b s g)) := by
  rw [headStep k.toBook j _ a b _ (g+3) 0x52 _ _ _ k.ms (by simp) (by simp;omega)]
  let u := place (stamped f [v,x]) a (0x52::b) (0::y::s) (g+3)
  change (withMemory j u 3 0 32 fun q => SolarTV.EVM.State.next j
    {q with memory:=writeBytes q.memory 0 (wordBytes y)} s) = _
  have n : u.memory.length=64 := by
    change (flatten [v,x]).length = _
    simp [byteCount]
  have same : requiredWords u.memory 0 32 = memoryWords u.memory := by
    rw [requiredWords,memoryWords,n];rfl
  have charge : 3+memoryCharge u.memory 0 32 = 3 := by
    rw [memoryCharge,same,Nat.sub_self]
  have add : expand u.memory 0 32 = .ok (flatten [v,x]) := by
    simp only [expand,same,memoryWords,n];rfl
  simp only [withMemory,charge,show ¬ u.gas < 3 by change ¬g+3<3; omega,
    ↓reduceIte,add,Bind.bind,Except.bind,first]
  simp [u,place,SolarTV.EVM.State.next,stamped]

theorem high (v y : Word) :
    instruction c j (place (stamped f [v,x]) a (0x52::b) (32::y::s) (g+3)) =
      .ok (.next j (place (stamped f [v,y]) (a++[0x52]) b s g)) := by
  rw [headStep k.toBook j _ a b _ (g+3) 0x52 _ _ _ k.ms (by simp) (by simp;omega)]
  let u := place (stamped f [v,x]) a (0x52::b) (32::y::s) (g+3)
  change (withMemory j u 3 32 32 fun q => SolarTV.EVM.State.next j
    {q with memory:=writeBytes q.memory 32 (wordBytes y)} s) = _
  have n : u.memory.length=64 := by
    change (flatten [v,x]).length = _
    simp [byteCount]
  have same : requiredWords u.memory 32 32 = memoryWords u.memory := by
    rw [requiredWords,memoryWords,n];rfl
  have charge : 3+memoryCharge u.memory 32 32 = 3 := by
    rw [memoryCharge,same,Nat.sub_self]
  have add : expand u.memory 32 32 = .ok (flatten [v,x]) := by
    simp only [expand,same,memoryWords,n];rfl
  simp only [withMemory,charge,show ¬ u.gas < 3 by change ¬g+3<3; omega,
    ↓reduceIte,add,Bind.bind,Except.bind,second]
  simp [u,place,SolarTV.EVM.State.next,stamped]

omit fit in
theorem emit {o : Start} {p : Site} {regs : Registers} {z v : Signal}
    (hw : p.output = [z,v]) (room : p.remaining.length+2 ≤ 1024) :
    RunsAt c o (p.onOp 0xf3 [.literal 0,.literal 32]) regs
        ⟨.halt (onExit o.layout regs (.give [z])),⟨0,1⟩⟩ := by
  intro world live n gas hn _
  obtain _|n := n
  · contradiction
  have m : p.mem o = stamped o.frame [z.eval o.args,v.eval o.args] := by
    rw [Site.mem,materialize,hw]; rfl
  have len : (p.mem o).memory.length = 64 := by
    rw [m]; exact byteCount _
  have h := Gate.giveBack k.toPrices world (p.mem o) p.pre p.suffix (p.stk o)
    gas 32 (by rw [len]; decide) (by rw [len])
    (by rw [len]; decide) (by rw [p.fits];omega) (by decide)
  have mem : readBytes (p.mem o).memory 0 32 = wordBytes (z.eval o.args) := by
    rw [m]; exact peek _ _
  rw [mem] at h
  refine ⟨_,run_done n h,?_,live.survives,(Nat.le_refl _),(Nat.le_refl _),fun _ => (Nat.le_refl _),?_⟩
  · change _ = some ((onExit o.layout regs (.give [z])).outcome o.args)
    rw [packExit,Start.args,←withJournal live]
    simp [inspect,conclude,Exit.outcome,flatten]
    rfl
  intro hx;contradiction

omit fit in
theorem overwrite {o : Start} {p : Site} {s : Registers} {z : Chart} {v w : Signal}
    (x : Signal) (right : Bool) (hw : p.output = [v,w])
    (room : p.remaining.length+2 < 1024)
    (tail : RunsAt c o (({p with output := if right then [v,x] else [x,w]} : Site).after 0x52 []) s z) :
    RunsAt c o (p.onOp 0x52 [.literal (if right then 32 else 0),x]) s (z.next 3) := by
  apply LedgerVM.advance (edge:=⟨_,3⟩) _ tail
  intro t r
  refine .cons ?_ .nil
  let α := fun (e : Signal) => (substReg o.pin e).eval (image o.environment)
  let y := p.stk o
  have fits : y.length+2 < 1024 := by rwa [show y.length = _ from p.fits o]
  have before : p.mem o = stamped o.frame [α v,α w] := by rw [Site.mem,hw];rfl
  cases right
  · have h := low k t o.frame p.pre p.suffix r (α w) y fits (α v) (α x)
    rw [←before] at h
    exact h
  · have h := high k t o.frame p.pre p.suffix r (α w) y fits (α v) (α x)
    rw [←before] at h
    exact h
end Keyed
end LedgerVM

end
