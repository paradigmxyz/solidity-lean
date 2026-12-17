import VerifiedCompiler.Validation.Target

set_option Elab.async false

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! A finite symbolic execution certificate. At an indeterminate branch
    BOTH subtrees must exist. Constant folding may discard only an
    impossible branch. Timing is computed along the path actually taken.
    The maximum covers all paths; exploration fuel is not a premise. -/
inductive Tree where
  | halt (x : Exit)
  | ask (guard : Signal) (yes no : Tree)

namespace Tree
def eval (a : Input) : Tree → Observation
  | .halt x => x.outcome a
  | .ask t l r => if t.eval a = 0 then r.eval a else l.eval a
end Tree

def Budget.next (fee : Nat) (b : Budget) : Budget := ⟨fee+b.gas,1+b.steps⟩
def Budget.max (a b : Budget) : Budget :=
  ⟨Nat.max a.gas b.gas,Nat.max a.steps b.steps⟩
def Budget.Fits (a b : Budget) := a.gas ≤ b.gas ∧ a.steps ≤ b.steps

structure Summary where
  tree : Tree
  atInput : Input → Budget
  bound : Budget

def Summary.one (x : Exit) : Summary := ⟨.halt x,fun _ => x.budget,x.budget⟩
def Summary.more (g : Nat) (x : Summary) : Summary :=
  ⟨x.tree,fun a => Budget.next g (x.atInput a),Budget.next g x.bound⟩
def Summary.either (t : Signal) (x y : Summary) : Summary :=
  ⟨.ask t x.tree y.tree,fun a => if t.eval a = 0 then y.atInput a else x.atInput a,
    Budget.max x.bound y.bound⟩

def Explains (c : Config) (f : Frame) (m : Machine) (x : Summary) : Prop :=
  let a := image f.environment
  (x.atInput a).Fits x.bound ∧ RunsTo c f m (x.atInput a) (x.tree.eval a)

namespace Walk
variable {c : Config} {f : Frame} {m : Machine} {step : Edge} {x y : Summary}
theorem followed (head : stepTo c f m step) (tail : Explains c f step.next x) :
    Explains c f m (x.more step.gas) := by
  obtain ⟨⟨h,i⟩,t⟩ := tail
  refine ⟨⟨Nat.add_le_add_left h _,Nat.add_le_add_left i _⟩,?_⟩
  intro j g fuel
  let a := image f.environment
  have path := (head j (g+(x.atInput a).gas)).continueRun
     (fuel+(x.atInput a).steps) (t j g fuel)
  simpa only [Summary.more,Budget.next,a,Nat.add_assoc,Nat.add_comm step.gas,
    Nat.add_comm 1] using path

theorem union (t : Signal)
    (yes : t.eval (image f.environment) ≠ 0 → Explains c f m x)
    (no : t.eval (image f.environment) = 0 → Explains c f m y) :
    Explains c f m (.either t x y) := by
  simp only [Explains,Summary.either,Tree.eval]
  split
  next eq =>
    obtain ⟨⟨h,i⟩,t⟩ := no eq
    exact ⟨⟨Nat.le_trans h (Nat.le_max_right _ _),Nat.le_trans i (Nat.le_max_right _ _)⟩,t⟩
  next ne =>
    obtain ⟨⟨h,i⟩,t⟩ := yes ne
    exact ⟨⟨Nat.le_trans h (Nat.le_max_left _ _),Nat.le_trans i (Nat.le_max_left _ _)⟩,t⟩
end Walk
def fixed : Signal → Option Bool
   | .literal x => some (decide (x ≠ 0))
   | _ => none

/-- A static guard allows one path only if it has a value on all inputs. -/
theorem decided {t b} (h : fixed t = some b) (a : Input) :
    decide (t.eval a ≠ 0) = b := by
  cases t <;> try contradiction
  exact Option.some.inj h

def onFork (walk : Machine → Option Summary) (s : Stack) (r : Fork) : Option Summary :=
  let f := fun j : Move => (walk ⟨j.point,s⟩).map (Summary.more j.cost)
  match fixed r.guard with
  | some true => f r.yes
  | some false => f r.no
  | none => do return .either r.guard (← f r.yes) (← f r.no)

def walk : Nat → Machine → Option Summary
  | 0,m => (recognized m).map Summary.one
  | n+1,m =>
    match recognized m with
    | some x => some (.one x)
    | none =>
      match march m with
      | some edge => (walk n edge.next).map (Summary.more edge.gas)
      | none => do onFork (walk n) m.output (← targets m.atPC)

namespace Trace
variable {c : Config} (k : Schedule c) (f : Frame)
include k

theorem branches {m : Machine} {r : Fork} (atFork : targets m.atPC = some r)
    (search : Machine → Option Summary)
    (ih : ∀ {q y}, search q = some y → Explains c f q y)
    {x} (hit : onFork search m.output r = some x) :
    Explains c f m x := by
  let a := image f.environment
  have both := Walk.divide k (m.memory f) atFork
  have step {t : Move} {y}
      (a1 : Takes c (m.memory f) m.atPC t)
      (a2 : (search ⟨t.point,m.output⟩).map (Summary.more t.cost) = some y) :
      Explains c f m y := by
    obtain ⟨s,ok,rfl⟩ := Option.map_eq_some_iff.mp a2
    exact Walk.followed (step:=liftEdge m.output t) a1 (ih ok)
  simp only [onFork] at hit
  cases h : fixed r.guard with
  | some b =>
    have const := decided h a
    cases b
    · rw [h] at hit
      exact step (both.2 (Classical.not_not.mp (of_decide_eq_false const))) hit
    · rw [h] at hit
      exact step (both.1 (of_decide_eq_true const)) hit
  | none =>
    rw [h] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨l,lh,rh,rr,rfl⟩ := hit
    exact Walk.union _ (fun ne => step (both.1 ne) lh) (fun eq => step (both.2 eq) rr)

theorem sound {m n x} (h : walk n m = some x) : Explains c f m x := by
  induction n generalizing m x with
  | zero =>
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨⟨(Nat.le_refl _),(Nat.le_refl _)⟩,Halt.halted k f he⟩
  | succ n ih =>
    rw [walk] at h
    cases e : recognized m with
    | some v =>
      rw [e] at h
      cases h
      exact ⟨⟨(Nat.le_refl _),(Nat.le_refl _)⟩,Halt.halted k f e⟩
    | none =>
      rw [e] at h
      cases a : march m with
      | some edge =>
        rw [a] at h
        obtain ⟨s,ok,rfl⟩ := Option.map_eq_some_iff.mp h
        exact Walk.followed (Walk.ordinary k f a) (ih ok)
      | none =>
        rw [a] at h
        obtain ⟨r,atFork,hit⟩ := Option.bind_eq_some_iff.mp h
        exact branches k f atFork _ (@ih) hit
end Trace

def root (code : Bytes) : Machine := ⟨⟨[],code,[]⟩,[]⟩
def infer (n : Nat) (code : Bytes) : Option Summary := walk n (root code)

namespace Summary
variable (x : Summary)
def outcome (e : Env) := x.tree.eval (image e)
def bill (e : Env) := x.atInput (image e)
def raw (w : Journal) (e : Env) (g : Nat) : Result :=
  let o := x.outcome e
  ⟨if o.ok then .success else .reverted,o.bytes,w,g-(x.bill e).gas,(x.bill e).steps⟩
def observed (w : Journal) (e : Env) (g : Nat) : Result :=
  {x.raw w e g with world := if (x.outcome e).ok then finalize w else w}

variable {c : Config} {x : Summary} {n : Nat} {code : Bytes}
  (k : Schedule c) (ok : infer n code = some x) (e : Env)
include k ok

theorem accounts : (x.bill e).Fits x.bound := by
  let f : Frame := {environment:=e,code:=[],gas:=0}
  exact (Trace.sound k f ok).1

theorem execute (w : Journal) (fuel g : Nat)
    (hf : x.bound.steps ≤ fuel) (hg : x.bound.gas ≤ g) :
    run fuel c w {environment:=e,code:=code,gas:=g} = .ok (x.raw w e g) := by
  let f : Frame := {environment:=e,code:=[],gas:=0}
  obtain ⟨⟨a,b⟩,ends⟩ := Trace.sound k f ok
  have step := ends w (g-(x.bill e).gas) (fuel-(x.bill e).steps)
  change run (fuel-(x.bill e).steps+(x.bill e).steps) c w
    {environment:=e,code:=code,gas:=g-(x.bill e).gas+(x.bill e).gas} = .ok (x.raw w e g) at step
  rw [Nat.sub_add_cancel (show (x.bill e).steps ≤ fuel from Nat.le_trans b hf),
    Nat.sub_add_cancel (show (x.bill e).gas ≤ g from Nat.le_trans a hg)] at step
  exact step

theorem fetch (w : Journal) (fuel g : Nat)
    (hf : x.bound.steps ≤ fuel) (hg : x.bound.gas ≤ g)
    (live : (account w e.address).code = code) :
    Persistent.invoke c fuel g w e = .ok (x.observed w e g) := by
  rw [Persistent.invoke,live,SolarTV.EVM.State.execute,execute k ok e w fuel g hf hg]
  cases h : (x.outcome e).ok <;> simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,
    observed,raw,h] <;> rfl

end Summary

end Harvest

end

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! A second lowering of the independent Solidity source, this time into
    short-circuiting decision trees. This has no dependency on the target
    traverser's search result or any compiler-generated intermediate. -/
namespace FromSource

def choose (c : Signal) (y n : Tree) : Tree :=
  match fixed c with
  | some true => y
  | some false => n
  | none => .ask c y n

def checked (x : Checked) (k : Signal → Tree) : Tree :=
   choose x.flag (.halt (.panic x.flag)) (k x.val)

def expr (s : Symbols) : WordVM.Term → (Signal → Tree) → Tree
  | .lit w,k => k (.literal w)
  | .var i,k => k (s i)
  | .single op v,k => expr s v (fun t => k (op.build t))
  | .pair wrap op x y,k =>
      expr s x (fun u => expr s y (fun v =>
        checked ⟨op.trap wrap u v,op.lower u v⟩ k))
  | .ternary op x y n,k =>
      expr s x (fun u => expr s y (fun v => expr s n (fun m =>
        checked ((Checked.pureVal u).modal (.pureVal v) (.pureVal m) op) k)))
  | .choose x y z,k => expr s x (fun u => choose u (expr s y k) (expr s z k))

variable (a : Input)

theorem branch (c : Signal) (y n : Tree) :
    (choose c y n).eval a = if c.eval a = 0 then n.eval a else y.eval a := by
  unfold choose
  cases h : fixed c with
  | none => rfl
  | some b =>
    have ok := decided h a
    cases b
    · exact (ite_eq_left (Classical.not_not.mp (of_decide_eq_false ok))).symm
    · exact (ite_eq_right (of_decide_eq_true ok)).symm

def applyVal (j : Word → Observation) : Scalar → Observation
  | .error e => ⟨false,report e⟩
  | .ok v => j v

def Rel (k : Signal → Tree) (j : Word → Observation) :=
  ∀ v, (k v).eval a = j (v.eval a)

theorem afterCheck (x : Checked) {k j} (next : Rel a k j) :
    (checked x k).eval a = applyVal j (x.atCall a) := by
  rw [checked,branch,next x.val,Checked.atCall,WordVM.decode]
  split <;> rfl

theorem afterPair (wrap : Bool) (op : UIntOp) (u v : Signal) :
    Checked.atCall a ⟨op.trap wrap u v,op.lower u v⟩ =
      op.apply wrap (u.eval a) (v.eval a) := by
  simp only [Checked.atCall,UIntOp.checked,UIntOp.lowered,UIntOp.apply]

theorem afterThree (op : Triple) (u v m : Signal) :
    Checked.atCall a ((Checked.pureVal u).modal (.pureVal v) (.pureVal m) op) =
      runMod op (u.eval a) (v.eval a) (m.eval a) := by
  rw [Checked.modLaw,Checked.pureLaw,Checked.pureLaw,Checked.pureLaw]
  rfl

theorem concat (x : Scalar) (g : Word → Scalar) (j : Word → Observation) :
    applyVal j (x >>= g) = applyVal (fun t => applyVal j (g t)) x := by
  cases x <;> rfl

theorem right (s : Symbols) (e : WordVM.Term) {k j} (next : Rel a k j) :
    (expr s e k).eval a = applyVal j (e.eval (instantiate a s)) := by
  induction e generalizing k j with
  | lit w => exact next _
  | var i => exact next _
  | single op e ih =>
    rw [expr,Term.eval,concat]
    apply ih
    intro x
    rw [next,Single.correct]
    rfl
  | pair wrap op x y ix iy =>
    rw [expr,Term.eval,concat]
    apply ix
    intro u
    dsimp only
    rw [concat]
    apply iy
    intro v
    rw [afterCheck a _ next,afterPair]
  | ternary op x y n ix iy iz =>
    rw [expr,Term.eval,concat]
    apply ix
    intro u
    dsimp only
    rw [concat]
    apply iy
    intro v
    dsimp only
    rw [concat]
    apply iz
    intro m
    rw [afterCheck a _ next,afterThree]
  | choose x y z ix iy iz =>
    rw [expr,Term.eval,concat]
    apply ix
    intro u
    dsimp only
    rw [branch,iy next,iz next]
    split <;> rfl

def fields (s : Symbols) : List WordVM.Term → (Stack → Tree) → Tree
  | [],k => k []
  | e::es,k => expr s e (fun x => fields s es (fun xs => k (x::xs)))

def results (j : List Word → Observation) : Reply → Observation
  | .error why => ⟨false,report why⟩
  | .ok xs => j xs

theorem cons (x : Scalar) (y : Reply) (j : List Word → Observation) :
    results j (pushAnswer x (fun _ => y)) =
      applyVal (fun w => results (fun ws => j (w::ws)) y) x := by
  cases x <;> cases y <;> rfl

theorem vector (s : Symbols) (es : List WordVM.Term) {k : Stack → Tree} {j : List Word → Observation}
    (next : ∀ xs, (k xs).eval a = j (xs.map (Signal.eval a))) :
    (fields s es k).eval a = results j (collect (instantiate a s) es) := by
  induction es generalizing k j with
  | nil => exact next []
  | cons e es ih =>
    rw [fields,collect,cons]
    apply right
    intro x
    dsimp only
    apply ih
    intro ys
    exact next _

def lower (s : Symbols) : Body → Tree
  | .give es => fields s es (fun xs => .halt (.give xs))
  | .write i v t => expr s v (fun w => lower (record s i w) t)
  | .check test t => expr s test (fun w => choose w (lower s t) (.halt (.panic (.literal 1))))
  | .branch test y n => expr s test (fun w => choose w (lower s y) (lower s n))

theorem after (x : Scalar) (f : Word → Reply) :
    response (x >>= f) = applyVal (fun w => response (f w)) x := by
  cases x <;> rfl

theorem body (s : Symbols) (b : Body) :
    (lower s b).eval a = response (b.eval (instantiate a s)) := by
  induction b generalizing s with
  | give es =>
    rw [lower, Body.eval]
    have theEnd : ∀ y, response y = results (fun vs => ⟨true,flatten vs⟩) y := by
      intro y;cases y <;> rfl
    rw [theEnd];exact vector _ _ _ (fun _ => rfl)
  | write i e t ih =>
    rw [lower,Body.eval,after]
    apply right
    intro v
    dsimp only
    rw [ih,insert]
  | check e t ih =>
    rw [lower,Body.eval,after]
    apply right
    intro v
    dsimp only
    rw [branch,ih]
    split <;> rfl
  | branch e y n iy inn =>
    rw [lower,Body.eval,after]
    apply right
    intro v
    dsimp only
    rw [branch,iy,inn]
    split <;> rfl
def rejectCall : Tree := .halt .refuse

def route (h : Handler) : Tree :=
  .ask (.binary .lt width (.literal (Series.w h.minBytes))) rejectCall
    (lower (initial h.takes) h.body)

def methods : Routes.Table → Tree
  | [] => rejectCall
  | h::hs => .ask (.binary .eq (.literal h.sel) headKey) (route h) (methods hs)

def contract (p : Program) : Tree := .ask coin rejectCall (methods p.table)
def accepts (p : Program) := p.table.all (fun h => decide (h.takes ≤ cap))

theorem widthTest (h : Handler) (e : Env) (bound : e.input.length < 2^256) (fit : h.takes ≤ cap) :
    (Signal.binary .lt width (.literal (Series.w h.minBytes))).eval (image e) =
      flagWord (e.input.length < h.minBytes) := by
  have small : h.minBytes < 2^256 := by unfold Handler.minBytes;unfold cap at fit;omega
  change Evm.lt (Series.w e.input.length) (Series.w h.minBytes) = _
  rw [ltTest,show (Series.w e.input.length).toNat = _ from Nat.mod_eq_of_lt bound,
      show (Series.w h.minBytes).toNat = _ from Nat.mod_eq_of_lt small]

theorem invoke (h : Handler) (e : Env) (bound : e.input.length < 2^256)
    (fit : h.takes ≤ cap) (free : e.value = 0) :
    (route h).eval (image e) = h.invoke e := by
  rw [route,Tree.eval,widthTest _ _ bound fit,body,envEq e _ fit,Handler.invoke]
  by_cases good : e.input.length < h.minBytes
  · rw [flagWord,ite_eq_left good,ite_eq_right (by decide),
      ite_eq_right (fun b => (Nat.not_le_of_lt good) b.2)]
    rfl
  · rw [flagWord,ite_eq_right good,ite_eq_left rfl,ite_eq_left ⟨free,Nat.le_of_not_lt good⟩]

theorem lookup (t : Routes.Table) (e : Env) (bound : e.input.length < 2^256)
    (fit : ∀ h ∈ t, h.takes ≤ cap) (free : e.value = 0) :
    (methods t).eval (image e) = Routes.observe e t := by
  induction t with
  | nil => rfl
  | cons h t ih =>
    have key : (Signal.binary .eq (.literal h.sel) headKey).eval (image e) =
        flagWord (h.sel = Gate.selector e.input) := eqTest _ _
    rw [methods,Tree.eval,key,invoke h e bound (fit _ (by simp)) free,
       ih (fun h hm => fit h (List.mem_cons_of_mem _ hm)),Routes.observe]
    by_cases eq : h.sel = Gate.selector e.input
    · rw [flagWord,ite_eq_left eq,ite_eq_right (by decide),ite_eq_left eq]
    · rw [flagWord,ite_eq_right eq,ite_eq_left rfl,ite_eq_right eq]

theorem paid (t : Routes.Table) (e : Env) (h : e.value ≠ 0) :
    Routes.observe e t = deny := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have no : ¬a.accepts e := fun z => h z.1
    rw [Routes.observe,Handler.invoke,ite_eq_right no,ih,ite_self]

theorem law (p : Program) (fit : accepts p = true) (e : Env) (bound : e.input.length < 2^256) :
    (contract p).eval (image e) = p.denote e := by
  rw [←Program.dispatch,contract,Tree.eval,show coin.eval (image e) = e.value from rfl]
  by_cases free : e.value = 0
  · rw [ite_eq_left free]
    exact lookup p.table e bound (fun h hh => of_decide_eq_true (List.all_eq_true.mp fit h hh)) free
  · rw [ite_eq_right free,paid _ _ free]
    rfl
end FromSource
end Harvest

end

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! Local, proof-producing simplification for comparing the independent
    decision trees. All laws hold for arbitrary 256-bit words, including
    overflow, division by zero and distances over 255. -/
deriving instance DecidableEq for WordVM.Signal

namespace Canon
open Signal (literal unary binary triple)

def rank : Signal → Nat
  | .literal _ => 0
  | .arg i => i.val+1
  | .unary k _ => 70000+k.code.toNat
  | .binary k .. => 71000+k.code.toNat
  | .triple k .. => 72000+k.code.toNat

def symmetric : Binary → Bool
  | .add | .mul | .eq | .band | .bor | .bxor => true
  | _ => false

theorem comm (k : Binary) (a b : Word) (h : symmetric k = true) :
    k.apply a b = k.apply b a := by
  cases k <;> try contradiction
  · exact BitVec.add_comm a b
  · exact BitVec.mul_comm a b
  · exact (eqTest a b).trans ((flagCongr eq_comm).trans (eqTest b a).symm)
  · exact BitVec.and_comm a b
  · exact BitVec.or_comm a b
  · exact BitVec.xor_comm a b

theorem both (k : Triple) (a b c : Word) :
    k.apply a b c = k.apply b a c := by
  cases k
  · simp only [Triple.apply,Evm.addmod,BitVec.add_comm]
  · simp only [Triple.apply,Evm.mulmod,BitVec.mul_comm]

def order (op : Binary) (x y : Signal) :=
  if symmetric op && rank y < rank x then bin op y x
  else bin op x y

def order3 (op : Triple) (x y z : Signal) :=
  if rank y < rank x then triple op y x z else triple op x y z

variable (a : Input)
theorem pair (op : Binary) (x y : Signal) :
    (order op x y).eval a = op.apply (x.eval a) (y.eval a) := by
  unfold order
  split
  next h => exact (binaryEq a _ _ _).trans (comm _ _ _ (Bool.and_eq_true _ _|>.mp h).1)
  exact binaryEq _ _ _ _

theorem three (op : Triple) (x y z : Signal) :
    (order3 op x y z).eval a = op.apply (x.eval a) (y.eval a) (z.eval a) := by
  unfold order3
  split
  · exact both _ _ _ _
  · rfl

/-! The following smart constructors do not require range hints. -/
def left0 (x : Signal) : Binary → Signal
  | .add | .bor | .bxor | .shl | .shr => x
  | .mul | .band | .div | .mod => .literal 0
  | .eq => un .isZero x
  | .lt => un .isZero (un .isZero x)
  | k => order k (.literal 0) x

theorem lt0 (w : Word) : Evm.lt 0 w = Evm.iszero (Evm.iszero w) := by
  rw [ltTest,zeroTest,zeroTest]
  apply flagCongr
  by_cases h : w = 0
  · rw [h];decide
  · have pos : 0 < w.toNat := by
      have ne : w.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
      omega
    rw [flagWord,ite_eq_right h]
    exact iff_of_true pos rfl

theorem test0 (w : Word) : Evm.eq 0 w = Evm.iszero w := by
  rw [eqTest,zeroTest];exact flagCongr eq_comm

theorem leftZero (x : Signal) (op : Binary) :
    (left0 x op).eval a = op.apply 0 (x.eval a) := by
  cases op <;> try exact pair a _ _ _
  all_goals simp only [left0,unaryEq,Binary.apply,Signal.eval]
  all_goals first
    | exact (lt0 _).symm
    | exact (test0 _).symm
    | simp [Evm.add,Evm.mul,Evm.or,Evm.xor,Evm.and,Evm.div,Evm.mod,Evm.shl,Evm.shr]

def left (k : Word) (y : Signal) (op : Binary) : Signal :=
  if k = 0 then left0 y op
  else if k = 1 ∧ op = .mul then y
  else if k = full ∧ op = .lt then literal 0
  else if k = full ∧ op = .sub then un .inv y
  else order op (.literal k) y

theorem minus (x : Word) : Evm.sub full x = Evm.not x := by
  change (-1 : Word) - x = ~~~x
  rw [BitVec.not_eq_neg_add,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_comm]
  rfl

theorem overMax (x : Word) : Evm.lt full x = 0 := by
  rw [ltTest,flagWord]
  have a := x.isLt
  have m := upper
  unfold limit at m
  exact ite_eq_right (by omega)

theorem leftEq (x : Word) (y : Signal) (op : Binary) :
    (left x y op).eval a = op.apply x (y.eval a) := by
  unfold left
  split
  next h => subst x; exact leftZero a _ _
  split
  next h => obtain ⟨rfl,rfl⟩ := h; simp [Binary.apply,Evm.mul]
  split
  next h => obtain ⟨rfl,rfl⟩ := h; exact (overMax _).symm
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    rw [unaryEq]
    exact (minus _).symm
  exact pair a _ _ _
def right0 (x : Signal) : Binary → Signal
  | .sub => x
  | .div | .mod | .lt | .shl | .shr => .literal 0
  | k => order k x (.literal 0)

theorem rightZero (x : Signal) (op : Binary) :
    (right0 x op).eval a = op.apply (x.eval a) 0 := by
  cases op <;> try exact pair a _ _ _
  all_goals simp [right0, Signal.eval,Binary.apply,Evm.sub,Evm.div,Evm.mod,Evm.lt,
    Evm.shl,Evm.shr,BitVec.ult_iff_toNat_lt]

def right (x : Signal) (y : Word) (k : Binary) :=
   if symmetric k then left y x k
   else if y = 0 then right0 x k
   else if k = .sub then left (-y) x .add
   else order k x (.literal y)

theorem rightEq (x : Signal) (y : Word) (k : Binary) :
    (right x y k).eval a = k.apply (x.eval a) y := by
  unfold right
  split
  next h => exact (leftEq a _ _ _).trans (comm _ _ _ h)
  split
  next h => subst y;exact rightZero _ _ _
  split
  next h =>
    subst k
    rw [leftEq]
    exact (BitVec.add_comm _ _).trans (BitVec.sub_eq_add_neg _ _).symm
  exact pair _ _ _ _

def repeated (x : Signal) : Binary → Signal
  | .sub | .lt | .mod | .bxor => .literal 0
  | .band | .bor => x
  | .eq => .literal 1
  | op => order op x x

theorem repeatedEq (x : Signal) (k : Binary) :
    (repeated x k).eval a = k.apply (x.eval a) (x.eval a) := by
  cases k <;> try exact pair a _ _ _
  all_goals simp [repeated, Signal.eval,Binary.apply,Evm.sub,Evm.mod,Evm.lt,
    Evm.and,Evm.or,Evm.eq,Evm.xor,BitVec.ult_iff_toNat_lt]

def raw (k : Binary) : Signal → Signal → Signal
  | .literal x, .literal y => .literal (k.apply x y)
  | .literal x, y => left x y k
  | x, .literal y => right x y k
  | x,y => if x=y then repeated x k else order k x y

theorem rawEq (k : Binary) (x y : Signal) :
    (raw k x y).eval a = k.apply (x.eval a) (y.eval a) := by
  unfold raw
  split
  · rfl
  · exact leftEq a _ _ _
  · exact rightEq a _ _ _
  · split
    next h => rw [h,repeatedEq]
    exact pair a _ _ _

def arrange (k : Binary) (x y : Signal) :=
  if k = .gt then raw .lt y x else raw k x y

theorem arrangeEq (k : Binary) (x y : Signal) :
    (arrange k x y).eval a = k.apply (x.eval a) (y.eval a) := by
  unfold arrange
  split
  next h =>
    subst k
    rw [rawEq]
    rfl
  exact rawEq _ _ _ _
end Canon
end Harvest

end
