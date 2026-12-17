import VerifiedCompiler.Codegen.Methods

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Runtime dispatch. Every handler is guarded, even when the
    selector contains trailing zero bytes and the message is truncated. -/
structure Observation where
  ok : Bool
  bytes : List Byte

def deny : Observation := ⟨false,[]⟩
def response (x : Reply) : Observation := ⟨success x,replyData x⟩

def reads := (⟨Gate.read,11,4⟩ : Piece)
def reject := (⟨Gate.fail,5,4⟩ : Piece)
def screen (n : Nat) :=
  ((((push (Series.w n)).join (inst 0x36 2)).join (inst 0x10 3)).join
    (inst 0x34 2)).join (inst 0x17 3)
def compare (sel : Word) :=
  (((inst 0x80 3).join (push sel)).join (inst 0x14 3)).join (inst 0x15 3)

theorem laidOut : Exact reads := Align.extract
theorem alignedReject : Exact reject :=
  (Align.byte 0x5b (by decide)).join ((Align.byte 0x5f (by decide)).join
    ((Align.byte 0x5f (by decide)).join (Align.byte 0xfd (by decide))))
theorem alignedScreen (n : Nat) : Exact (screen n) :=
  ((((goodPush _).join (goodInst 0x36 _ (by decide))).join
      (goodInst 0x10 _ (by decide))).join (goodInst 0x34 _ (by decide))).join
    (goodInst 0x17 _ (by decide))
theorem alignedCompare (x : Word) : Exact (compare x) :=
  (((goodInst 0x80 _ (by decide)).join (goodPush _)).join
     (goodInst 0x14 _ (by decide))).join (goodInst 0x15 _ (by decide))

variable {c : Config} (k : Schedule c) (f : Frame)

include k

theorem readsLaw : Runs c f reads [] [Gate.selector f.environment.input] :=
  fun j a b g => Gate.extract k.toPrices j f a b g

theorem denied (empty : f.memory = []) (x : Word) :
    Ends c f reject [x] false [] :=
  fun j a b g u => Gate.fails k.toPrices j f a b g u [x] (by simp) empty

theorem screenLaw (key : Word) (n : Nat) :
    Runs c f (screen n) [key] [Fused.condition f (Series.w n),key] := by
  let off := Series.w n
  have len : Runs c f (inst 0x36 2) [off,key] [Fused.len f,off,key] :=
    fun j a b g => .cons (Fused.cdSize k.toFused j f a b g _ (by simp)) .nil
  have less := (Runs.pure (f:=f) (inst 0x10 3)
    (Fused.lt k.toFused [key] (Fused.len f) off (by simp)))
  have val : Runs c f (inst 0x34 2) [Evm.lt (Fused.len f) off,key]
      [f.environment.value,Evm.lt (Fused.len f) off,key] :=
    fun j a b g => .cons (Gate.payment k.toPrices j f a b g _ (by simp)) .nil
  exact ((((pushRuns k _ (by simp)).pair len).pair less).pair val).pair
    (Runs.pure _ (Fused.disjoin k.toFused [key] _ _ (by simp)))

theorem comparison (sel actual : Word) :
    Runs c f (compare sel) [actual] [flagWord (sel ≠ actual),actual] := by
  have r := Runs.pure (f:=f) (inst 0x80 3) (duplicate k.toPlus actual [] (by simp))
  have eq := Runs.pure (f:=f) (inst 0x14 3)
     (Binary.acts k .eq sel actual [actual] (by simp))
  have inv := Runs.pure (f:=f) (inst 0x15 3)
     (Unary.acts k .isZero (Evm.eq sel actual) [actual] (by simp))
  have checked := ((r.pair (pushRuns k sel (by simp))).pair eq).pair inv
  have law : Evm.iszero (Evm.eq sel actual) = flagWord (sel ≠ actual) := by
    rw [eqTest]
    exact UIntOp.invert _ _ Iff.rfl
  rw [←law]
  exact checked

omit k in
theorem noCollision (x y : Word) : flagWord (x ≠ y) = 0 ↔ x=y := by
  by_cases e : x = y
  · rw [e];simp [flagWord]
  · unfold flagWord
    rw [ite_eq_left e]
    simp only [e]
    decide

def switch (pc : Nat) (head pass fail : Piece) (x : Word) : Piece :=
  head.join (choose (pc+head.bytes.length) pass fail x)

def landing (pc : Nat) (head pass : Piece) : Nat :=
  dest (pc+head.bytes.length) pass + 1

omit k in
theorem switchSize (pc : Nat) (head pass fail : Piece) (x : Word) :
    pc + (switch pc head pass fail x).bytes.length =
      landing pc head pass + fail.bytes.length := by
  simp only [switch,landing,dest,choose,front,Piece.join,List.length_append,flagLen,List.length_cons]
  omega

omit k in
theorem switchLayout {head pass fail : Piece} (pc : Nat) (x : Word)
    (u : Exact head) (v : Exact pass) (w : Exact fail) :
    Exact (switch pc head pass fail x) := u.join (exactChoice _ _ v w)

theorem switchLaw {pc : Nat} {head pass fail : Piece} {x : Word}
    {xs : List Word} {key : Word} {obs : Observation}
    (entry : Runs c f head xs [x,key]) (a : Exact head) (b : Exact pass)
    (lt : landing pc head pass ≤ 65536)
    (hit : x = 0 → StopsAt c f (pc+head.bytes.length+4) pass [key] obs.ok obs.bytes)
    (miss : x ≠ 0 → StopsAt c f (landing pc head pass) fail [key] obs.ok obs.bytes) :
    StopsAt c f pc (switch pc head pass fail x) xs obs.ok obs.bytes := by
  change dest _ pass + 1 ≤ 65536 at lt
  refine entry.attach a ?_
  by_cases eq : x=0
  · rw [eq]
    exact chooseZero k f _ _ (by omega) (by simp) (hit eq)
  exact chooseNonzero k f _ _ _ eq (by omega) (by simp) b (miss eq)

end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! A source-level signature and return block. The signature hash is
    checked by the Solidity reader independently of the emitted code. -/
abbrev Env := World.Environment
def initial (n : Nat) : Symbols := fun i =>
  if h : i < 65536 then if i < n then .arg ⟨i,h⟩ else .literal 0 else .literal 0

def arguments (n : Nat) (xs : List Byte) : Input := fun i =>
  if i < n then readWord xs (4+32*i) else 0

theorem starts (n : Nat) (xs : List Byte) (small : n ≤ 65536) :
    instantiate (Tape.args xs) (initial n) = arguments n xs := by
  funext i
  simp only [instantiate,initial,arguments]
  by_cases h : i < n
  · rw [dite_eq_left (by omega),ite_eq_left h,ite_eq_left h];rfl
  · rw [ite_eq_right h]
    split <;> simp [Signal.eval]

structure Handler where
  sel : Word
  takes : Nat
  gives : Nat
  body : Body

namespace Handler
variable (h : Handler)
def minBytes := 4+32*h.takes
def block := h.body.lower (initial h.takes)
def valid : Bool := decide (h.takes ≤ 65536) && h.body.shape h.gives && h.block.validRoom
def accepts (e : Env) := e.value = 0 ∧ h.minBytes ≤ e.input.length
instance (e : Env) : Decidable (h.accepts e) :=
  inferInstanceAs (Decidable (e.value = 0 ∧ h.minBytes ≤ e.input.length))
def invoke (e : Env) : Observation :=
  if h.accepts e then response (h.body.eval (arguments h.takes e.input)) else deny

def failTest (e : Env) := e.value |||
    Evm.lt (Series.w e.input.length) (Series.w h.minBytes)

def entry (pc : Nat) := pc + (screen h.minBytes).bytes.length + 4
def scheduled (pc : Nat) (e : Env) : Piece :=
  let x := h.block.reason.eval (Tape.args e.input)
  switch pc (screen h.minBytes) (h.block.payload (h.entry pc) x) reject (h.failTest e)
def bytes (pc : Nat) :=
  (switch pc (screen h.minBytes) (h.block.payload (h.entry pc) 0) reject 0).bytes

theorem same (pc : Nat) (e : Env) : (h.scheduled pc e).bytes = h.bytes pc := rfl
theorem aligned (pc : Nat) (e : Env) : Exact (h.scheduled pc e) :=
  switchLayout _ _ (alignedScreen _) (h.block.correctLayout _ _) alignedReject

theorem test (f : Frame) (v : h.valid = true)
    (bound : f.environment.input.length < 2^256) :
    h.failTest f.environment = 0 ↔ h.accepts f.environment := by
  have le : h.takes ≤ 65536 := of_decide_eq_true ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp v).1).1
  have ok := Fused.passes f (Series.w h.minBytes) bound
  have val : (Series.w h.minBytes).toNat = h.minBytes :=
    Nat.mod_eq_of_lt (by unfold minBytes; omega)
  rw [val] at ok
  exact ok

theorem meaning (e : Env) (v : h.valid = true) :
    h.block.denote (Tape.args e.input) = h.body.eval (arguments h.takes e.input) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  unfold block
  rw [Body.simulation _ _ v.1.2,starts h.takes _ v.1.1]

theorem stopping {c : Config} (k : Schedule c) (f : Frame) (pc : Nat)
    (empty : f.memory = []) (v : h.valid = true) (actual : Word)
    (bound : f.environment.input.length < 2^256)
    (fits : pc+(h.bytes pc).length ≤ 65536) :
    StopsAt c f pc (h.scheduled pc f.environment) [actual]
      (h.invoke f.environment).ok (h.invoke f.environment).bytes := by
  let e := f.environment
  let x := h.block.reason.eval (Tape.args e.input)
  let b := h.block.payload (h.entry pc) x
  have len : pc+(h.bytes pc).length =
      landing pc (screen h.minBytes) b + reject.bytes.length := switchSize _ _ _ _ (h.failTest e)
  have lim : landing pc (screen h.minBytes) b ≤ 65536 := by omega
  have loc := h.block.layout (h.entry pc)
  have ready : h.block.spot (h.entry pc) < 65536 := by
    change (h.entry pc + (h.block.code (h.entry pc)).length)+1 ≤ 65536 at lim
    omega
  have pass := h.test f v bound
  refine switchLaw k f (screenLaw k f actual h.minBytes) (alignedScreen _)
    (h.block.correctLayout (h.entry pc) x) lim ?_ ?_
  · intro ok
    rw [invoke,ite_eq_left (pass.mp ok),←h.meaning _ v]
    have croom := h.block.validRoom_iff.mp ((Bool.and_eq_true _ _).mp v).2
    exact h.block.execute k f _ actual empty croom ready
  · intro fail
    rw [invoke,ite_eq_right (mt pass.mpr fail)]
    exact terminal (denied k f empty actual)

def maxGas := (screen h.minBytes).gas + (13+max h.block.cost (1+reject.gas))
def maxWork := (screen h.minBytes).steps + (2+max h.block.work (1+reject.steps))

theorem resources (pc : Nat) (e : Env) :
    (h.scheduled pc e).gas ≤ h.maxGas ∧ (h.scheduled pc e).steps ≤ h.maxWork := by
  have both := h.block.funded (h.entry pc) (h.block.reason.eval (Tape.args e.input))
  simp only [scheduled,switch,Piece.join,choose,maxGas,maxWork]
  split <;> omega
end Handler
end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! This assembler supports multiple selectors with independent arities,
    including leading zero selector bytes. All literal offsets are fixed
    before any environment, call, or result is known. -/
namespace Routes
abbrev Table := List Handler

def enter (h : Handler) (pc : Nat) := pc + (compare h.sel).bytes.length + 4
def next (h : Handler) (pc : Nat) :=
  enter h pc + (h.bytes (enter h pc)).length + 1

def table : Table → Nat → List Byte
  | [],_ => reject.bytes
  | h::hs,pc =>
    (compare h.sel).bytes ++ (flag (next h pc - 1)).bytes ++
      h.bytes (enter h pc) ++ (0x5b :: table hs (next h pc))

def schedule (e : Env) : Table → Nat → Piece
  | [],_ => reject
  | h::hs,pc =>
    switch pc (compare h.sel) (h.scheduled (enter h pc) e) (schedule e hs (next h pc))
      (flagWord (h.sel ≠ Gate.selector e.input))

def observe (e : Env) : Table → Observation
  | [] => deny
  | h::hs => if h.sel = Gate.selector e.input then h.invoke e else observe e hs

def valid (t : Table) := t.all Handler.valid

theorem atNext (h : Handler) (pc : Nat) (e : Env) :
    landing pc (compare h.sel) (h.scheduled (enter h pc) e) = next h pc := rfl

theorem pin (e : Env) (t : Table) (pc : Nat) : (schedule e t pc).bytes = table t pc := by
  induction t generalizing pc with
  | nil => rfl
  | cons h hs ih =>
    simp only [schedule,table,switch,Piece.join,choose,front,Handler.same,ih, List.append_assoc]
    rfl

theorem offset (h : Handler) (t : Table) (pc : Nat) :
    pc + (table (h::t) pc).length = next h pc + (table t (next h pc)).length := by
  simp only [table,List.length_append,flagLen,List.length_cons]
  unfold next enter
  omega

theorem layout (e : Env) (t : Table) (pc : Nat) : Exact (schedule e t pc) := by
  induction t generalizing pc with
  | nil => exact alignedReject
  | cons h hs ih =>
    exact switchLayout _ _ (alignedCompare _) (h.aligned _ _) (ih _)

theorem routes {c : Config} (k : Schedule c) (f : Frame) (pc : Nat)
    (empty : f.memory = []) (t : Table) (v : valid t = true)
    (bound : f.environment.input.length < 2^256)
    (fits : pc+(table t pc).length ≤ 65536) :
    let obs := observe f.environment t
    StopsAt c f pc (schedule f.environment t pc) [Gate.selector f.environment.input]
      obs.ok obs.bytes := by
  induction t generalizing pc with
  | nil => exact terminal (denied k f empty _)
  | cons h hs ih =>
    rw [offset] at fits
    have enough : next h pc ≤ 65536 := by omega
    simp only [valid,List.all_cons,Bool.and_eq_true] at v
    have left := h.stopping k f (enter h pc) empty v.1 (Gate.selector f.environment.input)
      bound (by unfold next at enough;omega)
    refine switchLaw k f (obs:=observe f.environment (h::hs)) (comparison k f _ _)
       (alignedCompare _) (h.aligned _ _) (by rw [atNext];exact enough) ?_ ?_
    · intro pass
      rw [observe,ite_eq_left ((noCollision _ _).mp pass)]
      exact left
    · intro fail
      rw [observe,ite_eq_right (mt (noCollision _ _).mpr fail),atNext]
      exact ih _ v.2 fits

def gasCeiling : Table → Nat
  | [] => reject.gas
  | h::t => (compare h.sel).gas + (13 + max h.maxGas (1+gasCeiling t))

def workCeiling : Table → Nat
  | [] => reject.steps
  | h::t => (compare h.sel).steps + (2 + max h.maxWork (1+workCeiling t))

theorem budget (e : Env) (t : Table) (pc : Nat) :
    (schedule e t pc).gas ≤ gasCeiling t ∧ (schedule e t pc).steps ≤ workCeiling t := by
  induction t generalizing pc with
  | nil => exact ⟨(Nat.le_refl _),(Nat.le_refl _)⟩
  | cons h hs ih =>
    have r := ih (next h pc)
    have s := h.resources (enter h pc) e
    simp only [schedule,switch,choose,Piece.join,gasCeiling,workCeiling]
    split <;> omega

def runtime (t : Table) := reads.bytes ++ table t reads.bytes.length
def charged (e : Env) (t : Table) := reads.join (schedule e t reads.bytes.length)
theorem emits (e : Env) (t : Table) : (charged e t).bytes = runtime t := by
  simp only [charged,runtime,Piece.join,pin]
theorem responds {c : Config} (k : Schedule c) (f : Frame)
    (empty : f.memory = []) (t : Table) (v : valid t = true)
    (bound : f.environment.input.length < 2^256)
    (fits : (runtime t).length ≤ 65536) :
    let obs := observe f.environment t
    StopsAt c f 0 (charged f.environment t) [] obs.ok obs.bytes := by
  rw [runtime,List.length_append] at fits
  refine (readsLaw k f).attach laidOut ?_
  rw [Nat.zero_add]
  exact routes k f _ empty t v bound fits

end Routes
end WordVM

end
