import VerifiedCompiler.Scalar.Reader

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language

/-! An integer literal conditional does not, in general, have type
    uint256. For a direct result we can widen the chosen literal to the
    return type. Do not feed the widened term to another arithmetic
    operator: the original conditional can have a much narrower width. -/
open WordVM.Reader

def atReturn (condition : Term) (a b : Nat) : Term :=
   .choose condition (.lit (Series.w a)) (.lit (Series.w b))

theorem selected (condition : Term) (x y : Nat) (a : Input) :
   (atReturn condition x y).eval a =
     match condition.eval a with
     | .error k => .error k
     | .ok value => .ok (Series.w (if value = 0 then y else x)) := by
  unfold atReturn
  rw [Term.eval]
  cases value : condition.eval a with
  | error => rfl
  | ok v =>
     by_cases eq : v = 0
     · subst v; rfl
     change (if v = (0 : Word) then Term.eval a (.lit (Series.w y)) else Term.eval a (.lit (Series.w x))) = Except.ok (Series.w (if v = 0 then y else x))
     rw [ite_eq_right eq, ite_eq_right eq]
     rfl

def returnLiteral (s : Scope) (expected : Ty) (ts : Tokens) : Option (Term × Tokens) := do
  guard (expected == .uint)
  let (c,[63]::x::[58]::y::tail) ← expr s false (4*ts.length+16) 2 ts | none
  guard (c.ty == .boolean)
  return (atReturn c.term (← nat? x) (← nat? y),tail)

def returns (s : Scope) : List Bound → Tokens → Option (List Term × Tokens)
  | [],_ => none
  | b::bs,ts => do
    let (head,t) ← get s false b.ty ts <|> returnLiteral s b.ty ts
    if bs.isEmpty then return ([head],t)
    let (rest,more) ← returns s bs (← eat [44] t)
    return (head::rest,more)

def directBody : MethodParser := fun st name args post => do
  let inputs ← LedgerVM.Reader.register (← bindArgs [] args) st
  let (scope,rets,more) ← sigEnd inputs post
  let tokens ← eat (word "return") (← eat [123] more)
  let multi := rets.length > 1
  let (es,r) ← returns scope rets (← (if multi then eat [40] tokens else some tokens))
  let tail ← if multi then eat [41] r else some r
  let [59]::[125]::next := tail | none
  return (⟨name,args.length,rets,.leave es⟩,next)

def withConditions : MethodParser := fun st name args post =>
   bodies st name args post <|> directBody st name args post

def fixedWidth := readWith withConditions

theorem allFixedWidth : Guarantee (generator fixedWidth) := certified _

def readFixed (s : String) := fixedWidth (WordVM.Reader.raw (word s))

theorem atBoundary :
    (readFixed "contract A { function f(bool b) external pure returns(uint){ return b ? 1 : 0; } }").isSome ∧
    (readFixed "contract A { function f(bool b) external pure returns(bool,uint){ return (!b,b?7:5); } }").isSome ∧
    (readFixed "contract A { function f(bool b) external pure returns(uint){ return (b?250:240)+20; } }").isNone ∧
    (readFixed "contract A { function f(bool b) external pure returns(uint){ return b?7:5+3; } }").isNone := by
    decide +kernel

end Language
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language

/-! The interpreter need not start with a payment guard. For instance,
    all-callable programs can begin at calldata dispatch. Enforce the
    deployed code validity conditions themselves, with the exact init
    byte strings consumed by the two verified creation templates. -/
def admissibleImage (b : Pair) : Bool :=
    decide (b.code[0]?.getD 0 ≠ 0xef ∧ 1 ≤ b.code.length ∧ b.code.length ≤ 24576) &&
    (if b.compact then decide (b.code.length < 256) else b.init == Deploy.image b.code)

theorem installs {b : Pair} {c : Config} (k : Schedule c)
   (ok : admissibleImage b = true) : b.Creates c := by
  intro w e salt v g n time cost
  simp only [admissibleImage,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hd,lo,hi⟩,choice⟩ := ok
  have good : validDeployedCode c.fork b.code = true := by
     simp [validDeployedCode,hi]
     exact Or.inr hd
  by_cases h : b.compact = true
  · rw [ite_eq_left h] at choice
    rw [Pair.required,ite_eq_left h] at cost
    have spelling : b.init = Boot.image b.code := eq_of_beq h
    rw [Pair.prediction,Pair.deposit,ite_eq_left h,spelling]
    exact SmallImage.all k.toPrices b.code lo (of_decide_eq_true choice) good n g time cost w e salt v
  · rw [ite_eq_right h] at choice
    rw [Pair.required,ite_eq_right h] at cost
    have spelling : b.init = Deploy.image b.code := eq_of_beq choice
    rw [Pair.prediction,Pair.deposit,ite_eq_right h,spelling]
    exact Deploy.all k b.code hi good n g time cost w e salt v

theorem assembled {read : Read} {m : Image} {d : Model}
    (src : read m.source = some d) (p : d.Protocol)
    (deployment : admissibleImage m.target = true)
    (bounds : m.target.required < 2^64 ∧ m.reserve.gas < 2^64)
    (code : ∀ c, Fees c → Models d.layout m.reserve m.target.code c d.meaning) :
    Preserves read m := by
  intro c fees
  have calls := code c fees
  have create := installs fees.toSchedule deployment
  have sessions := install (m:=m.target) calls p.2.2.2.1
  simp only [admissibleImage,Bool.and_eq_true,decide_eq_true_eq] at deployment
  exact ⟨d,src,p,deployment.1.2.2,bounds.1,bounds.2,create,calls,
         complete p calls,sessions,created create sessions⟩

def priceSafe (m : Image) :=
   admissibleImage m.target && decide (m.target.required < 2^64 ∧ m.reserve.gas < 2^64)

def analyzed (l : Layout) (m : Image) (fuel : Nat) : Option Tree := do
   guard (priceSafe m)
   let z ← analyze fuel l m.target.code
   guard (z.bound.gas ≤ m.reserve.gas ∧ z.bound.steps ≤ m.reserve.steps)
   return z.tree

end Language
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language

/-! REVERT(0,0) is also legal on a direct fall-through path. It does
    not need a preceding JUMPDEST. This proof covers the concrete
    instruction and stack shape, rather than declaring that every
    unrecognized instruction is a revert. -/
open Gate

def failed : Chart := ⟨.halt .refuse,⟨0,1⟩⟩

theorem zeroRevert {c} (k : Fees c) {o : Start} {p : Site} {s : Registers}
    (room : p.remaining.length + 2 ≤ 1024) (empty : p.output = []) :
    RunsAt c o (p.onOp 0xfd [.literal 0,.literal 0]) s failed := by
  intro j live n g hn _
  obtain _|n := n
  · contradiction
  have empty' : (p.mem o).memory = [] := by
     simp [Site.mem,empty,stamped,showAt,useStack,flatten]
  have step : instruction c j (o.point (p.onOp 0xfd [.literal 0,.literal 0]) g) =
      .ok (.done ⟨.reverted,[],j,g,0⟩) :=
    Gate.cancel k.toPrices j (p.mem o) p.pre p.suffix (p.stk o) g (by rw [p.fits];omega) empty'
  refine ⟨_,run_done n step,?_,live.survives,(Nat.le_refl _),(Nat.le_refl _),fun _ => (Nat.le_refl _),?_⟩
  · rfl
  intro h;contradiction

def aborting (m : Machine) : Option Chart := do
   let op::_ := m.atPC.post | none
   let .literal a::.literal b::rest := m.atPC.stk | none
   guard (op = 0xfd ∧ a = 0 ∧ b = 0 ∧ rest.length+2 ≤ 1024 ∧ m.output.isEmpty)
   return failed

theorem checkAbort {c} (k : Fees c) {o : Start} {s m z}
    (hit : aborting m = some z) : RunsAt c o m s z := by
   obtain ⟨⟨pre,_|⟨op,tail⟩,stk⟩,out⟩ := m
   · contradiction
   simp only [aborting,guard,Option.bind_eq_bind,Option.pure_def] at hit
   split at hit
   next a b rest =>
     split at hit
     next ok =>
       obtain ⟨rfl,rfl,rfl,cap,empty⟩ := ok
       cases hit
       exact zeroRevert k (p:=⟨pre,tail,rest,out⟩) cap (by simpa using empty)
     contradiction
   contradiction

/-- Refuse any unresolved jump or unmodeled path. Fuel is used to
    discover a finite certificate, not to bound the theorem's calls. -/
def searchBytes (l : Layout) : Nat → Scan
  | 0,s,m => (recognized m).map (returnAt l s)
  | n+1,s,m =>
    let go := searchBytes l n
    match recognized m with
    | some x => some (returnAt l s x)
    | none =>
      match one m with
      | some e => (go s e.next).map (Chart.next e.gas)
      | none =>
        match m.atPC.post.head? with
        | some 0x00 => ending l s m
        | some 0x54 => readNext l go s m false
        | some 0x5c => readNext l go s m true
        | some 0x55 => storeNext l go s m false
        | some 0x5d => storeNext l go s m true
        | some 0xfd => aborting m
        | _ => do splitCall (go s) m.output (← Locate.choice m.atPC)

theorem coversBytes {c} (k : Fees c) (o : Start) (n : Nat) :
    Does c o (searchBytes o.layout n) := by
  induction n with
  | zero =>
     intro s m z h
     obtain ⟨a,b,rfl⟩ := Option.map_eq_some_iff.mp h
     exact doneAt k.toSchedule o s b
  | succ n ih =>
    intro s m z found
    rw [searchBytes] at found
    split at found
    next x h =>
      cases found
      exact doneAt k.toSchedule o s h
    next =>
      split at found
      next edge hit =>
        obtain ⟨t,good,rfl⟩ := Option.map_eq_some_iff.mp found
        exact LedgerVM.advance (routed k.toSchedule o.frame hit o.pin) (ih good)
      next =>
        split at found
        · exact Decode.endOf k found
        · exact Decode.read k ih found
        · exact Decode.read k ih found
        · exact Decode.store k ih found
        · exact Decode.store k ih found
        · exact checkAbort k found
        obtain ⟨r,ok,h⟩ := Option.bind_eq_some_iff.mp found
        exact cond k.toSchedule ok _ (fun p => ih p) h

def scanBytes (n : Nat) (l : Layout) (code : Bytes) :=
   searchBytes l n (initial l) (Harvest.root code)

/-- All bytecode paths at adequate gas/work, arbitrary caller, value,
    calldata and arbitrary warm or cold starting journal. -/
theorem runsBytes {c} (k : Fees c) {l : Layout} (ok : l.Valid)
    {n code z} (checked : scanBytes n l code = some z)
    (w : Journal) (e : Env) (fuel g : Nat)
    (hn : z.bound.steps ≤ fuel) (hg : z.bound.gas ≤ g) :
    ∃ r, run fuel c w {environment:=e,code:=code,gas:=g} = .ok r ∧
      More z.bound g r l w e.address (z.tree.eval (atEntry l w e)) := by
  let o : Start := ⟨l,w,{environment:=e,code:=[],gas:=0}⟩
  exact coversBytes k o n (s:=initial l) (m:=Harvest.root code) checked w
    (entered ok e w) fuel g hn hg

end Language
end LedgerVM

end
