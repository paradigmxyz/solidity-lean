import VerifiedCompiler.Effects.Prune

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace OpenABI

open Language Language.Packing
open EffectTree (Plan)
open WordVM.Reader (Text raw word)
open WordVM

/-! The choice of methods and first four bytes is determined by the
    source. In particular neither an absent dispatcher case nor an
    optimizer-chosen subset of selectors can define the call domain. -/
structure Method (β : Type) where
   name : Text
   types : List ScalarType
   paid : Bool
   body : β

variable {β : Type}
def Method.tag (d : Method β) : Twin.Tag :=
   Two.tag (raw d.name ++ [40] ++ List.intercalate [44]
       (d.types.map fun t => raw (word (abiName t))) ++ [41])

def keys (ds : List (Method β)) := ds.map (fun d => d.tag.key)
def eligible (ds : List (Method β)) :=
   !ds.isEmpty && decide (keys ds).Nodup &&
     ds.all fun d => decide (d.types.length ≤ bottom)

abbrev Meaning (β : Type) := β → Input → Bool → Store Word → Behavior

def call (g : Meaning β) (e : Env) (s : Store Word) (d : Method β) : Behavior :=
   if (e.value = 0 ∨ d.paid = true) ∧ 4+32*d.types.length ≤ e.input.length then
     if accepts (Tape.args e.input) 0 d.types then
        g d.body (Tape.args e.input) e.isStatic s
     else .failure []
   else .failure []

def seek (g : Meaning β) (e : Env) (s : Store Word) : List (Method β) → Behavior
  | [] => .failure []
  | d::ds =>
     if e.input.take 4 = d.tag.bytes then call g e s d
     else seek g e s ds

def eval (g : Meaning β) (ds : List (Method β)) (e : Env) (s : Store Word) : Behavior :=
   if e.input.length < 4 then .failure [] else seek g e s ds

def invoke (d : Method β) (ws : List Word) (e : Env) :=
   {e with input := wire d.tag ws, value := 0}

def Valid (d : Method β) (ws : List Word) :=
   ws.length = d.types.length ∧ accepts (values ws) 0 d.types = true

theorem reaches (g : Meaning β) (ds : List (Method β)) (ok : eligible ds = true)
    {d : Method β} (mem : d ∈ ds) (ws : List Word) (valid : Valid d ws) (e : Env) (s : Store Word) :
    eval g ds (invoke d ws e) s = g d.body (values ws) e.isStatic s := by
   let a := invoke d ws e
   have len : a.input.length = 4+32*d.types.length := by
     change (wire d.tag ws).length = _
     rw [emitSize,valid.1]
   have hit : a.input.take 4 = d.tag.bytes := exactBytes _ _
   have nodup : (keys ds).Nodup :=
     of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).2
   rw [eval,ite_eq_right (show ¬ a.input.length < 4 by omega)]
   clear ok
   induction ds with
   | nil => contradiction
   | cons h ds ih =>
     rw [seek]
     rw [keys,List.map_cons,List.nodup_cons] at nodup
     rcases List.mem_cons.mp mem with eq|later
     · subst h
       have allowed : (a.value = 0 ∨ d.paid = true) ∧ 4+32*d.types.length ≤ a.input.length :=
         ⟨Or.inl rfl,Nat.le_of_eq len.symm⟩
       have data : Tape.args a.input = values ws := wordsRead _ _
       rw [ite_eq_left hit,call,ite_eq_left allowed,data,ite_eq_left valid.2]
       rfl
     have miss : a.input.take 4 ≠ h.tag.bytes := by
       intro v
       have h1 := (alignedTag d.tag a (by omega)).mpr hit
       have h2 := (alignedTag h.tag a (by omega)).mpr v
       exact nodup.1 (List.mem_map.mpr ⟨d,later,h1.trans h2.symm⟩)
     rw [ite_eq_right miss]
     exact ih later nodup.2

theorem live (d : Method β) : ∃ ws, Valid d ws :=
   ⟨List.replicate d.types.length 0,List.length_replicate,acceptsZero _ _ _⟩
def stop : Plan := .finish .refuse
def screens (p : Plan) : Nat → List ScalarType → Plan
  | _,[] => p
  | i,t::ts => .branch (Language.test t (readIndex i)) (screens p (i+1) ts) stop

variable (e : Env) (a : Input) (s : Store Word)

theorem arg (i : Nat) (lo : i < bottom) :
    (readIndex i).eval (input a e) = Tape.args e.input i := by
  have low : i < cap := Nat.lt_trans lo (by decide)
  have out : ¬window i := fun h => (Nat.not_le_of_lt lo) h.1
  simp only [readIndex,dite_eq_left lo,Signal.eval,input,ite_eq_right out,image,ite_eq_left low]

theorem screen (p : Plan) (i : Nat) (ts : List ScalarType) (h : i+ts.length ≤ bottom) :
    ((screens p i ts).eval e a s).outcome =
    if accepts (Tape.args e.input) i ts then (p.eval e a s).outcome else .failure [] := by
  induction ts generalizing i with
  | nil => rfl
  | cons x xs go =>
     rw [List.length_cons] at h
     rw [screens,Plan.eval,Language.inspect,arg _ _ _ (by omega),accepts]
     by_cases pass : canonical x (Tape.args e.input i)
     · simp only [flagWord,pass,ite_true,
         decide_true,Bool.true_and]
       exact go _ (by omega)
     simp only [flagWord,pass,ite_false,decide_false,Bool.false_and,Bool.false_eq_true]
     rfl

def minimum (n : Nat) : Signal :=
  .binary .lt width (.literal (Series.w (4+32*n)))

theorem lowerSize (n : Nat) (bound : e.input.length < 2^256) (fit : n ≤ bottom) :
    (minimum n).eval (input a e) = flagWord (e.input.length < 4+32*n) := by
  have small : 4+32*n < 2^256 := by unfold bottom at fit;omega
  change Evm.lt (Series.w e.input.length) (Series.w (4+32*n)) = _
  rw [ltTest,show (Series.w e.input.length).toNat = _ from Nat.mod_eq_of_lt bound,
      show (Series.w (4+32*n)).toNat = _ from Nat.mod_eq_of_lt small]

structure Stage (β : Type) where
   source : Meaning β
   emit : β → Plan
   law : ∀ (body : β) (e : Env) (s : Store Word),
     (emit body).invoke e s = source body (Tape.args e.input) e.isStatic s

variable (k : Stage β)

def Stage.route (k : Stage β) (paid : Bool) (d : Method β) : Plan :=
   if paid && !d.paid then stop else
      .branch (minimum d.types.length) stop (screens (k.emit d.body) 0 d.types)

def Stage.table (k : Stage β) (paid : Bool) : List (Method β) → Plan
 | [] => stop
 | d::ds => .branch (.binary .eq (.literal d.tag.key) headKey)
     (k.route paid d) (k.table paid ds)

def Stage.build (k : Stage β) (ds : List (Method β)) :=
  Plan.branch coin (if ds.any Method.paid then k.table true ds else stop)
     (k.table false ds)

theorem routing (d : Method β) (capOK : d.types.length ≤ bottom)
    (bound : e.input.length < 2^256) :
    (k.route (decide (e.value ≠ 0)) d).invoke e s = call k.source e s d := by
   have permit : ((decide (e.value ≠ 0) && !d.paid) = true) ↔
      ¬(e.value = 0 ∨ d.paid = true) := by simp
   simp only [Stage.route,call,permit]
   split
   next fail => rw [ite_eq_right (fun h => fail h.1)]; rfl
   next active =>
     rw [Plan.invoke,Plan.eval,lowerSize _ _ _ bound capOK]
     by_cases short : e.input.length < 4+32*d.types.length
     · rw [flagWord,ite_eq_left short,ite_eq_left (show (1:Word) ≠ 0 by decide),
         ite_eq_right (fun h => Nat.not_le_of_lt short h.2)]
       rfl
     have admittedCall := Classical.not_not.mp active
     rw [flagWord,ite_eq_right short,ite_eq_right (show ¬ (0:Word) ≠ 0 by decide),
       ite_eq_left ⟨admittedCall,Nat.le_of_not_lt short⟩,screen _ _ _ _ _ _ (by omega)]
     split
     · exact k.law d.body e s
     rfl

theorem dispatch (ds : List (Method β)) (fit : ds.all (fun d => decide (d.types.length ≤ bottom)) = true)
    (bound : e.input.length < 2^256) :
    (k.table (decide (e.value ≠ 0)) ds).invoke e s = eval k.source ds e s := by
   induction ds with
   | nil => simp only [eval,seek,ite_self];rfl
   | cons d ds ih =>
      obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp fit
      have sel : (Signal.binary .eq (.literal d.tag.key) headKey).eval (input (fun _ => 0) e) =
          flagWord (d.tag.key = Gate.selector e.input) := eqTest _ (Gate.selector e.input)
      have outcome : ∀ x y : Plan,
          (Plan.branch (.binary .eq (.literal d.tag.key) headKey) x y).invoke e s =
          if d.tag.key = Gate.selector e.input then x.invoke e s else y.invoke e s := by
        intro x y
        rw [Plan.invoke,Plan.eval,sel,flagWord]
        split
        · rw [ite_eq_left (show (1:Word) ≠ 0 by decide)]
          rfl
        rw [ite_eq_right (show ¬ (0:Word) ≠ 0 by decide)]
        rfl
      rw [Stage.table,outcome,routing _ _ _ _ (of_decide_eq_true head) bound,ih rest,eval,eval,seek]
      by_cases short : e.input.length < 4
      · have no : call k.source e s d = .failure [] := by
          rw [call,ite_eq_right (fun h => Nat.not_le_of_lt short (by have := h.2;omega : 4 ≤ e.input.length))]
        rw [ite_eq_left short,ite_eq_left short,no,ite_self]
      simp only [ite_eq_right short,alignedTag d.tag e (by omega)]

theorem nothing (ds : List (Method β)) (cash : e.value ≠ 0)
    (free : ds.any Method.paid = false) : eval k.source ds e s = .failure [] := by
  unfold eval
  split
  · rfl
  induction ds with
  | nil => rfl
  | cons d ds ih =>
     simp only [List.any_cons,Bool.or_eq_false_iff] at free
     rw [seek]
     split
     · simp only [call,cash,free.1,false_or,Bool.false_eq_true,false_and,
          ite_false]
     exact ih free.2

def Stage.hints (ds : List (Method β)) :=
   ds.flatMap (fun d => d.types.zipIdx.map fun (t,i) => Shape.mk t (readIndex i))

theorem interface (ds : List (Method β)) (ok : eligible ds = true)
    (bound : e.input.length < 2^256) :
    (k.build ds).invoke e s = eval k.source ds e s := by
   have lower := dispatch e s k ds ((Bool.and_eq_true _ _).mp ok).2 bound
   have coinValue : coin.eval (input (fun _ => 0) e) = e.value := rfl
   rw [Stage.build,Plan.invoke,Plan.eval,coinValue]
   by_cases cash : e.value ≠ 0
   · rw [ite_eq_left cash]
     rw [decide_eq_true cash] at lower
     split
     · exact lower
     next unpaid =>
       rw [nothing _ _ _ _ cash (Bool.eq_false_iff.mpr unpaid)]
       rfl
   rw [ite_eq_right cash]
   rw [decide_eq_false cash] at lower
   exact lower

structure Surface (α β : Type) where
   parse : Bytes → Option α
   methods : α → List (Method β)
   stage : α → Stage β
   clean : ∀ s p, parse s = some p → eligible (methods p) = true

variable {α : Type} (l : Surface α β)

def Surface.front (l : Surface α β) : EffectTree.Front α :=
  ⟨l.parse,fun p => (l.stage p).build (l.methods p),
    fun p => eval (l.stage p).source (l.methods p),
    fun p => Stage.hints (l.methods p),
    fun _ _ h env before => interface env before _ _ (l.clean _ _ h)⟩

theorem allPorts {src p} (ps : l.parse src = some p)
    {d} (inside : d ∈ l.methods p) : (∃ w, Valid d w) ∧
    ∀ w, Valid d w → ∀ env before,
      l.front.meaning p (invoke d w env) before = (l.stage p).source d.body (values w) env.isStatic before :=
   ⟨live d,reaches _ _ (l.clean src p ps) inside⟩

end OpenABI
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Arrays

open EffectTree (Plan register)
open Language (readIndex)

/-! Dynamic storage arrays of full words. The meaning below works
    on Solidity words and storage locations, not a symbolic plan or
    opcode list. The length slot is persistent, not transient.
    First-class failures include generated getter rejection and
    the distinct panic payloads for access, pop and memory limits. -/

def item (k i : Word) : Loc :=
   (false,Keccak.hash (wordBytes k) + i)

def success (s : Store Word) (v : Word) := Behavior.normal s (wordBytes v)
def failed (v : Word) := Behavior.failure (report v)
def save (ro : Bool) (s : Store Word) : Behavior :=
   if ro then .violation else .normal s []

inductive Op where
   | count
   | get (getter : Bool)
   | assign
   | erase
   | push
   | pop
   | copy
   | inc (checked : Bool)
   | swap
   | tail
   | takeLast
   deriving Repr

def len (k : Word) (s : Store Word) := s (false,k)
def slot (k : Word) (s : Store Word) (i : Word) := s (item k i)
def valid (k : Word) (s : Store Word) (i : Word) := i.toNat < (len k s).toNat
instance (k : Word) (s : Store Word) (i : Word) : Decidable (valid k s i) :=
   inferInstanceAs (Decidable (_ < _))

def meaning (k : Word) (op : Op) (a : Input) (ro : Bool) (s : Store Word) : Behavior :=
   let n := len k s
   let i := a 0
   let j := a 1
   let x := slot k s i
   let y := slot k s j
   let write := fun v => save ro (put s (item k i) v)
   match op with
   | .count => success s n
   | .get getter =>
     if valid k s i then success s x else if getter then .failure [] else failed 50
   | .assign => if valid k s i then write j else failed 50
   | .erase => if valid k s i then write 0 else failed 50
   | .push =>
     if n.toNat < 2^64 then
        save ro (put (put s (item k n) i) (false,k) (n+1))
     else failed 65
   | .pop | .takeLast =>
     if n = 0 then failed (if op matches .pop then 49 else 17) else
     if ro then .violation else
     .normal (put (put s (false,k) (n-1)) (item k (n-1)) 0)
       (if op matches .takeLast then wordBytes (slot k s (n-1)) else [])
   | .copy =>
     if valid k s j ∧ valid k s i then write y else failed 50
   | .inc checked =>
     if valid k s i then
       if checked = true ∧ x.toNat + 1 ≥ 2^256 then failed 17
       else write (x+1)
     else failed 50
   | .swap =>
     if valid k s j ∧ valid k s i then
       save ro (put (put s (item k j) x) (item k i) y)
     else failed 50
   | .tail =>
     if n = 0 then failed 17 else success s (slot k s (n-1))

def l : Signal := .arg (register 0)
def first : Signal := .arg (register 1)
def ix : Signal := readIndex 0
def jx : Signal := readIndex 1
def rx : Signal := .arg (register 2)
def ry : Signal := .arg (register 3)
def atIx (v : Signal) := Signal.binary .add first v
def err (v : Word) := Plan.finish (.panic (.literal v))
def doneP := Plan.finish (.give [])
def returned (v : Signal) := Plan.finish (.give [v])
def inside (x : Signal) (cont : Plan) (failure : Plan := err 50) :=
   Plan.branch (.binary .lt x l) cont failure
def bindBase (k : Word) (next : Plan) :=
   Plan.digest [.literal k] (register 1) next

theorem itemValue (k i : Word) :
    item k i = (false,Keccak.hash (flatten [k]) + i) := by
  simp [item,flatten]

def minus := Signal.binary .sub l (.literal 1)
def add1 (x : Signal) := Signal.binary .add x (.literal 1)
def whenZero (v : Signal) (y n : Plan) :=
   Plan.branch (.unary .isZero v) y n

def tailError : Op → Word
   | .pop => 49
   | _ => 17

def tailBlock (k : Word) (mode : Op) : Plan :=
   let resize := fun next => Plan.write false (.literal k) minus
                        (.write false (atIx minus) (.literal 0) next)
   whenZero l (err (tailError mode))
       (bindBase k (match mode with
         | .tail => Plan.read false (atIx minus) (register 2) (returned rx)
         | .takeLast => Plan.read false (atIx minus) (register 2) (resize (returned rx))
         | _ => resize doneP))

def perform (k : Word) : Op → Plan
   | .count => returned l
   | .get getter =>
     inside ix (bindBase k (.read false (atIx ix) (register 2) (returned rx)))
       (if getter then OpenABI.stop else err 50)
   | .assign => inside ix (bindBase k (.write false (atIx ix) jx doneP))
   | .erase => inside ix (bindBase k (.write false (atIx ix) (.literal 0) doneP))
   | .push =>
     .branch (.binary .gt l (.literal 0xffffffffffffffff)) (err 65)
       (bindBase k (.write false (atIx l) ix
             (.write false (.literal k) (add1 l) doneP)))
   | .pop => tailBlock k .pop
   | .copy =>
     inside jx (bindBase k (.read false (atIx jx) (register 2)
       (inside ix (.write false (atIx ix) rx doneP))))
   | .inc checked =>
     let store := Plan.write false (atIx ix) (add1 rx) doneP
     inside ix (bindBase k (.read false (atIx ix) (register 2)
        (if checked then .branch (.binary .lt (add1 rx) rx) (err 17) store else store)))
   | .swap =>
     inside jx (bindBase k (.read false (atIx jx) (register 2)
       (inside ix (.read false (atIx ix) (register 3)
          (.write false (atIx jx) ry (.write false (atIx ix) rx doneP)))) ))
   | .tail => tailBlock k .tail
   | .takeLast => tailBlock k .takeLast

def compile (k : Word) (op : Op) := Plan.read false (.literal k) (register 0) (perform k op)

def go (e : Env) (a : Input) (s : Store Word) (p : Plan) := (p.eval e a s).outcome

variable (e : Env) (a : Input) (s : Store Word)

theorem gives (v : Signal) : go e a s (returned v) = success s (v.eval (input a e)) := by
    change Behavior.normal _ (flatten [v.eval (input a e)]) = _
    simp [success,flatten]

theorem read (k : Signal) (r : EffectTree.Name) (p : Plan) :
    go e a s (.read false k r p) = go e (EffectTree.bind a r (s (false,k.eval (input a e)))) s p := rfl
theorem write (k v : Signal) (p : Plan) : go e a s (.write false k v p) =
   if e.isStatic then .violation else go e a (put s (false,k.eval (input a e)) (v.eval (input a e))) p := rfl
theorem digest (k : Word) (p : Plan) : go e a s (bindBase k p) =
    go e (EffectTree.bind a (register 1) (Keccak.hash (wordBytes k))) s p := by
  change go e (EffectTree.bind a (register 1) (Keccak.hash (flatten [k]))) s p = _
  simp only [flatten,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem done : go e a s doneP = .normal s [] := rfl
theorem fault (v : Word) : go e a s (err v) = failed v := rfl

theorem choose {x : Signal} {t : Prop} [Decidable t] (yes no : Plan)
    (b : x.eval (input a e) = flagWord t) :
    go e a s (.branch x yes no) = if t then go e a s yes else go e a s no := by
  unfold go
  rw [Plan.eval,b,flagWord]
  split
  · rw [ite_eq_left (by decide)]
  rw [ite_eq_right (by decide)]

theorem ltBranch (x y : Signal) (yes no : Plan) :
    go e a s (.branch (.binary .lt x y) yes no) =
    if (x.eval (input a e)).toNat < (y.eval (input a e)).toNat
       then go e a s yes else go e a s no :=
    choose _ _ _ _ _ (ltTest _ _)

theorem gtBranch (x y : Signal) (yes no : Plan) :
    go e a s (.branch (.binary .gt x y) yes no) =
    if (y.eval (input a e)).toNat < (x.eval (input a e)).toNat
       then go e a s yes else go e a s no :=
    choose _ _ _ _ _ (gtTest _ _)

theorem zeroBranch (x : Signal) (yes no : Plan) :
    go e a s (whenZero x yes no) =
    if x.eval (input a e) = 0 then go e a s yes else go e a s no :=
    choose _ _ _ _ _ (zeroTest _)

theorem checked (x : Signal) (yes no : Plan) :
    go e a s (inside x yes no) =
    if (x.eval (input a e)).toNat < (l.eval (input a e)).toNat
      then go e a s yes else go e a s no := ltBranch _ _ _ _ _ _ _

theorem argI : ix.eval (input a e) = Tape.args e.input 0 := rfl
theorem argJ : jx.eval (input a e) = Tape.args e.input 1 := rfl
theorem lengthEq : l.eval (input a e) = a bottom := rfl
theorem readX : rx.eval (input a e) = a (bottom+2) := rfl
theorem readY : ry.eval (input a e) = a (bottom+3) := rfl
theorem lit (v : Word) : (Signal.literal v).eval a = v := rfl
theorem atEq (v : Signal) :
    (atIx v).eval (input a e) = a (bottom+1) + v.eval (input a e) := rfl
theorem minusEq : minus.eval (input a e) = a bottom - 1 := rfl
theorem plusEq (v : Signal) : (add1 v).eval a = v.eval a + 1 := rfl

theorem addCarry (x : Word) : (x+1).toNat < x.toNat ↔ x.toNat+1 ≥ 2^256 := by
   have := x.isLt
   simp only [BitVec.toNat_add,show (1:Word).toNat = 1 by rfl]
   omega

theorem startOp (k : Word) (op : Op) :
    (compile k op).invoke e s =
     go e (EffectTree.bind (fun _ => 0) (register 0) (len k s)) s (perform k op) := rfl

theorem b00 (x : Word) : EffectTree.bind a (register 0) x bottom = x := rfl
theorem b10 (x : Word) : EffectTree.bind a (register 1) x bottom = a bottom := rfl
theorem b11 (x : Word) : EffectTree.bind a (register 1) x (bottom+1) = x := rfl
theorem b20 (x : Word) : EffectTree.bind a (register 2) x bottom = a bottom := rfl
theorem b21 (x : Word) : EffectTree.bind a (register 2) x (bottom+1) = a (bottom+1) := rfl
theorem b22 (x : Word) : EffectTree.bind a (register 2) x (bottom+2) = x := rfl
theorem b30 (x : Word) : EffectTree.bind a (register 3) x bottom = a bottom := rfl
theorem b31 (x : Word) : EffectTree.bind a (register 3) x (bottom+1) = a (bottom+1) := rfl
theorem b32 (x : Word) : EffectTree.bind a (register 3) x (bottom+2) = a (bottom+2) := rfl
theorem b33 (x : Word) : EffectTree.bind a (register 3) x (bottom+3) = x := rfl

theorem popOK {x : Word} : 18446744073709551615 < x.toNat ↔ ¬ x.toNat < 2^64 := by omega

private theorem pairChoice {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x y : α) :
    (if p ∧ q then x else y) = (if p then (if q then x else y) else y) := by
  by_cases hp : p <;> simp [hp]

theorem law (k : Word) (op : Op) :
   (compile k op).invoke e s = meaning k op (Tape.args e.input) e.isStatic s := by
   cases op <;> (try rename_i b; cases b) <;> simp only [startOp,perform,tailBlock,meaning,valid,slot,inside,ltBranch,gtBranch,
       zeroBranch,digest,read,write,gives,done,fault,lit,atEq,argI,argJ,plusEq,minusEq,
       lengthEq,readX,readY,b00,b10,b11,b20,b21,b22,b31,b32,b33,save,item,
       ite_true,ite_false,tailError,show (0xffffffffffffffff:Word).toNat = 18446744073709551615 by rfl,false_and,
       Bool.false_eq_true,true_and,addCarry,popOK,ite_not]
   all_goals try rfl
   all_goals by_cases ro : e.isStatic = true <;>
     simp only [ro, ite_true, Bool.false_eq_true, ite_false, pairChoice]
   rfl

def stage (k : Word) : OpenABI.Stage Op :=
   ⟨meaning k,compile k,fun op env σ => law env σ k op⟩

theorem atBody (op : Op) (k : Word) :
   ((stage k).emit op).invoke e s =
     (stage k).source op (Tape.args e.input) e.isStatic s :=
   (stage k).law op e s
end Arrays
end LedgerVM

end
