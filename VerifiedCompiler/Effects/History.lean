import VerifiedCompiler.Effects.Choice

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace ArrayFaith

open Arrays (Op item len slot)

abbrev capacity : Nat := 2^64

/-- The language-level data structure. No word arithmetic, slot
    numbers or hash function appear in its indexing operations. -/
structure ArrayData where
  size : Nat
  elem : Nat → Word

def ArrayData.set (v : ArrayData) (i : Nat) (x : Word) : ArrayData :=
   {v with elem := fun j => if j = i then x else v.elem j}

def ArrayData.push (v : ArrayData) (x : Word) : ArrayData :=
   {v.set v.size x with size := v.size+1}

def ArrayData.pop (v : ArrayData) : ArrayData :=
   {v.set (v.size-1) 0 with size := v.size-1}

def blank : ArrayData := ⟨0,fun _ => 0⟩
def ArrayData.Sound (v : ArrayData) :=
   v.size ≤ capacity ∧ ∀ i, v.size ≤ i → v.elem i = 0

theorem initially : blank.Sound := ⟨Nat.zero_le _,fun _ _ => rfl⟩

theorem ArrayData.edit {v : ArrayData} (ok : v.Sound) (i : Nat) (x : Word)
    (hit : i < v.size) : (v.set i x).Sound :=
  ⟨ok.1,fun j later => (ite_eq_right (show j ≠ i from Nat.ne_of_gt (Nat.lt_of_lt_of_le hit later))).trans
    (ok.2 j later)⟩

theorem ArrayData.grow {v : ArrayData} (ok : v.Sound)
    (space : v.size < capacity) (x : Word) : (v.push x).Sound := by
   refine ⟨space,?_⟩
   intro i late
   change v.size+1 ≤ i at late
   exact (ite_eq_right (show i ≠ v.size by omega)).trans (ok.2 i (by omega))

theorem ArrayData.shrink {v : ArrayData} (ok : v.Sound)
    (_ive : v.size ≠ 0) : v.pop.Sound := by
   refine ⟨Nat.le_trans (Nat.sub_le _ _) ok.1,?_⟩
   intro i late
   change v.size-1 ≤ i at late
   change (if i = v.size-1 then 0 else v.elem i) = 0
   split
   · rfl
   exact ok.2 i (by omega)

/-- A finite single-word layout test, not a quantified cryptographic
    assumption. The subtraction is modular and includes wraparound. -/
def separate (k : Word) := capacity ≤ (k - Keccak.hash (wordBytes k)).toNat
instance (k : Word) : Decidable (separate k) := inferInstanceAs (Decidable (_ ≤ _))

def snapshot (k : Word) (s : Store Word) : ArrayData :=
  ⟨(len k s).toNat,fun i => if i < capacity then slot k s (Series.w i) else 0⟩

theorem starts (k : Word) : snapshot k (fun _ => 0) = blank := by
   unfold snapshot blank
   simp only [slot,ite_self]
   rfl

theorem small {i : Nat} (hi : i ≤ capacity) : (Series.w i).toNat = i :=
   Nat.mod_eq_of_lt (by unfold capacity at hi;omega)

theorem recovered (x : Word) : Series.w x.toNat = x := by
   rw [←BitVec.toNat_inj]
   exact Nat.mod_eq_of_lt x.isLt

theorem addresses (k : Word) (i j : Nat) (hi : i < capacity) (hj : j < capacity) :
   item k (Series.w i) = item k (Series.w j) ↔ i = j := by
   constructor
   · intro eq
     have key := congrArg Prod.snd eq
     change Keccak.hash (wordBytes k) + Series.w i =
       Keccak.hash (wordBytes k) + Series.w j at key
     have words := congrArg (fun w => w - Keccak.hash (wordBytes k)) key
     simp only [BitVec.add_comm (Keccak.hash (wordBytes k)),BitVec.add_sub_cancel] at words
     rw [← BitVec.toNat_inj,small (Nat.le_of_lt hi),small (Nat.le_of_lt hj)] at words
     exact words
   intro eq
   cases eq
   rfl

variable {k : Word} {s : Store Word}

theorem away (ok : separate k) {i : Nat} (hi : i < capacity) :
   item k (Series.w i) ≠ (false,k) := by
   intro eq
   have key := congrArg Prod.snd eq
   change Keccak.hash (wordBytes k) + Series.w i = k at key
   have diff := congrArg (fun w => w - Keccak.hash (wordBytes k)) key
   simp only [BitVec.add_comm _ (Series.w i), BitVec.add_sub_cancel] at diff
   unfold separate at ok
   rw [← diff,small (Nat.le_of_lt hi)] at ok
   exact (Nat.not_le_of_lt hi) ok

theorem inject {v w : ArrayData} (n : v.size = w.size)
    (h : ∀ i, v.elem i = w.elem i) : v = w := by
   obtain ⟨a,b⟩ := v
   obtain ⟨c,d⟩ := w
   rw [show a = c from n, show b = d from funext h]

theorem peek {i : Word} (hi : i.toNat < capacity) :
    (snapshot k s).elem i.toNat = slot k s i := by
   rw [snapshot]
   simp only [ite_eq_left hi,recovered]

theorem header (free : separate k) (s : Store Word) (x : Word) :
    snapshot k (put s (false,k) x) = {snapshot k s with size := x.toNat} := by
   refine inject ?_ ?_
   · simp [snapshot,len,put]
   intro i
   by_cases hit : i < capacity
   · simp only [snapshot,ite_eq_left hit,slot,put,ite_eq_right (away free hit)]
   simp only [snapshot,ite_eq_right hit]

theorem edit (free : separate k) {i : Word} (hi : i.toNat < capacity)
    (s : Store Word) (v : Word) :
    snapshot k (put s (item k i) v) = (snapshot k s).set i.toNat v := by
   refine inject ?_ ?_
   · have neq := Ne.symm (away free hi)
     rw [recovered] at neq
     simp only [snapshot,ArrayData.set,len,put,ite_eq_right neq]
   intro j
   by_cases ok : j < capacity
   · have eq := addresses k j i.toNat ok hi
     rw [recovered] at eq
     simp only [snapshot,ArrayData.set,ite_eq_left ok,slot,put,eq]
   have ne : j ≠ i.toNat := by omega
   simp only [snapshot,ArrayData.set,ite_eq_right ne,ite_eq_right ok]

theorem increment (x : Word) (hi : x.toNat < capacity) : (x+1).toNat = x.toNat+1 := by
   rw [BitVec.toNat_add,show (1:Word).toNat = 1 by rfl]
   exact Nat.mod_eq_of_lt (by unfold capacity at hi;omega)

theorem nonzero (x : Word) : x = 0 ↔ x.toNat = 0 := by rw [←BitVec.toNat_inj];rfl

theorem decrement (x : Word) (nz : x ≠ 0) : (x-1).toNat = x.toNat-1 := by
   have h := x.isLt
   rw [Ne,nonzero] at nz
   rw [BitVec.toNat_sub,show (1:Word).toNat = 1 by rfl]
   omega

theorem append (free : separate k) (s : Store Word) (x : Word)
    (space : (len k s).toNat < capacity) :
    snapshot k (put (put s (item k (len k s)) x) (false,k) (len k s+1)) =
       (snapshot k s).push x := by
   rw [header free,edit free space,increment _ space]
   rfl

theorem back (s : Store Word) (known : (snapshot k s).Sound) (nz : len k s ≠ 0) :
   (len k s-1).toNat < capacity := by
   have hi : (len k s).toNat ≤ capacity := known.1
   rw [decrement _ nz]
   rw [Ne,nonzero] at nz
   omega

theorem shorten (free : separate k) (s : Store Word)
    (known : (snapshot k s).Sound) (nz : len k s ≠ 0) :
    snapshot k (put (put s (false,k) (len k s-1)) (item k (len k s-1)) 0) =
       (snapshot k s).pop := by
   rw [edit free (back s known nz),header free,decrement _ nz]
   rfl

theorem last (s : Store Word) (known : (snapshot k s).Sound) (nz : len k s ≠ 0) :
    (snapshot k s).elem ((snapshot k s).size-1) = slot k s (len k s-1) := by
   have matchAt := peek (s:=s) (k:=k) (back _ known nz)
   rw [decrement _ nz] at matchAt
   exact matchAt

theorem soundKey {i : Word} (ok : (snapshot k s).Sound) (hi : Arrays.valid k s i) :
    i.toNat < capacity := Nat.lt_of_lt_of_le hi ok.1

theorem tx (σ : Store Word) (k : Word) : snapshot k (Language.Timeline.reset σ) = snapshot k σ := rfl

/-- The finite arithmetic condition can be checked without
    enumerating the address space. No fresh-key oracle is used. -/
def check (k : Word) := decide (separate k)
theorem unchanged (free : separate k) (s : Store Word)
    (ready : (snapshot k s).Sound) (nz : len k s ≠ 0) :
    (snapshot k (put (put s (false,k) (len k s-1)) (item k (len k s-1)) 0)).Sound := by
   rw [shorten free s ready nz]
   exact ArrayData.shrink ready (fun h => nz ((nonzero _).mpr h))

/-- Observable reference semantics. `perform` uses only the decoded
    arguments and the length and contents of an abstract vector. -/
inductive Response where
   | ok (v : ArrayData) (payload : Bytes)
   | revert (payload : Bytes)
   | staticFault

def observe (k : Word) : Behavior → Response
  | .normal s data => .ok (snapshot k s) data
  | .failure data => .revert data
  | .violation => .staticFault

def Response.valid : Response → Prop
  | .ok v _ => v.Sound
  | .revert _ | .staticFault => True

def panicCode (n : Word) := Response.revert (report n)
def change (ro : Bool) (xs : ArrayData) (out : Bytes := []) :=
    if ro then Response.staticFault else Response.ok xs out

def perform (xs : ArrayData) (ro : Bool) (a : Input) : Op → Response
   | .count => .ok xs (wordBytes (Series.w xs.size))
   | .get getter =>
      let i := (a 0).toNat
      if i < xs.size then .ok xs (wordBytes (xs.elem i))
      else if getter then .revert [] else panicCode 50
   | .assign =>
      let i := (a 0).toNat
      if i < xs.size then change ro (xs.set i (a 1)) else panicCode 50
   | .erase =>
      let i := (a 0).toNat
      if i < xs.size then change ro (xs.set i 0) else panicCode 50
   | .push =>
      if xs.size < capacity then change ro (xs.push (a 0))
      else panicCode 65
   | .pop =>
      if xs.size = 0 then panicCode 49 else change ro xs.pop
   | .copy =>
      let i := (a 0).toNat
      let j := (a 1).toNat
      if j < xs.size ∧ i < xs.size then change ro (xs.set i (xs.elem j))
      else panicCode 50
   | .inc checked =>
      let i := (a 0).toNat
      if i < xs.size then
         if checked = true ∧ (xs.elem i).toNat + 1 ≥ 2^256 then panicCode 17
         else change ro (xs.set i (xs.elem i+1))
      else panicCode 50
   | .swap =>
      let i := (a 0).toNat
      let j := (a 1).toNat
      if j < xs.size ∧ i < xs.size then
         change ro ((xs.set j (xs.elem i)).set i (xs.elem j))
      else panicCode 50
   | .tail =>
      if xs.size = 0 then panicCode 17 else .ok xs (wordBytes (xs.elem (xs.size-1)))
   | .takeLast =>
      if xs.size = 0 then panicCode 17 else change ro xs.pop (wordBytes (xs.elem (xs.size-1)))

theorem reads (a : Input) (ro : Bool) (ok : (snapshot k s).Sound) (x : Bool) :
    observe k (Arrays.meaning k (.get x) a ro s) = perform (snapshot k s) ro a (.get x) := by
   rw [Arrays.meaning,perform]
   by_cases h : Arrays.valid k s (a 0)
   · have hit : (a 0).toNat < (snapshot k s).size := h
     simp only [ite_eq_left h,ite_eq_left hit,peek (soundKey ok h)]
     rfl
   have miss : ¬ (a 0).toNat < (snapshot k s).size := h
   simp only [ite_eq_right h,ite_eq_right miss]
   cases x <;> rfl

theorem saved (k : Word) (ro : Bool) (s : Store Word) :
    observe k (Arrays.save ro s) = change ro (snapshot k s) := by cases ro <;> rfl

theorem sizeObserved (s : Store Word) (k : Word) : (snapshot k s).size = (len k s).toNat := rfl
theorem branch {x : Prop} [Decidable x] (k : Word) (y n : Behavior) :
    observe k (if x then y else n) = if x then observe k y else observe k n := by split <;> rfl

theorem two (i j : Word) (ro : Bool) (free : separate k) (ok : (snapshot k s).Sound)
    (ri : Arrays.valid k s i) (rj : Arrays.valid k s j) :
    observe k (Arrays.save ro (put (put s (item k j) (slot k s i)) (item k i) (slot k s j))) =
       change ro (((snapshot k s).set j.toNat ((snapshot k s).elem i.toNat)).set i.toNat
              ((snapshot k s).elem j.toNat)) := by
   have a := soundKey ok ri
   have b := soundKey ok rj
   rw [saved,edit free a,edit free b,peek a,peek b]

theorem casesOn (k : Word) (p : Prop) [Decidable p] {x y : Behavior} {w z : Response}
    (yes : p → observe k x = w) (no : ¬ p → observe k y = z) :
    observe k (if p then x else y) = (if p then w else z) := by
   split
   next h => exact yes h
   next h => exact no h

theorem contents (a : Input) (ro : Bool) (free : separate k) (ok : (snapshot k s).Sound)
    (op : Op) : observe k (Arrays.meaning k op a ro s) = perform (snapshot k s) ro a op := by
   cases op with
   | count =>
      rw [Arrays.meaning,perform,sizeObserved,recovered]
      rfl
   | get b => exact reads a ro ok b
   | assign | erase =>
      simp only [Arrays.meaning,perform]
      refine casesOn k (Arrays.valid k s (a 0)) ?_ (fun _ => rfl)
      intro h
      rw [saved,edit free (soundKey ok h)]
   | push =>
      simp only [Arrays.meaning,perform]
      refine casesOn k ((len k s).toNat < capacity) ?_ (fun _ => rfl)
      intro h
      rw [saved,append free _ _ h]
   | copy | swap =>
      simp only [Arrays.meaning,perform]
      refine casesOn k (Arrays.valid k s (a 1) ∧ Arrays.valid k s (a 0)) ?_ (fun _ => rfl)
      intro h
      first | exact two _ _ ro free ok h.2 h.1
            | rw [saved,edit free (soundKey ok h.2),peek (soundKey ok h.1)]
   | inc checked =>
      simp only [Arrays.meaning,perform]
      refine casesOn k (Arrays.valid k s (a 0)) ?_ (fun _ => rfl)
      intro h
      rw [peek (soundKey ok h)]
      refine casesOn k _ (fun _ => rfl) ?_
      intro _
      rw [saved,edit free (soundKey ok h)]
   | pop | takeLast | tail =>
      simp only [Arrays.meaning,perform,nonzero]
      refine casesOn k ((len k s).toNat = 0) (fun _ => rfl) ?_
      intro h
      have nz : len k s ≠ 0 := mt (nonzero _).mp h
      have atEnd := last _ ok nz
      cases ro <;> simp only [Bool.false_eq_true, ite_true, ite_false,observe,change,shorten free s ok nz,atEnd]
        <;> rfl

theorem good {v : ArrayData} (ok : v.Sound) (ro : Bool) (data : Bytes) :
    (change ro v data).valid := by cases ro <;> first | exact ok | trivial

theorem validResponse (v : ArrayData) (ok : v.Sound) (ro : Bool) (a : Input) (op : Op) :
    (perform v ro a op).valid := by
   cases op with
   | count => exact ok
   | get getter =>
      rw [perform]
      split
      · exact ok
      cases getter <;> trivial
   | assign | erase =>
      simp only [perform]
      split
      next h => exact good (ArrayData.edit ok _ _ h) _ _
      trivial
   | push =>
      rw [perform]
      split
      next h => exact good (ArrayData.grow ok h _) _ _
      trivial
   | pop | takeLast =>
      rw [perform]
      split
      · trivial
      next h => exact good (ArrayData.shrink ok h) _ _
   | copy =>
      simp only [perform]
      split
      next h => exact good (ArrayData.edit ok _ _ h.2) _ _
      trivial
   | inc checked =>
      simp only [perform]
      split
      next h =>
        split
        · trivial
        exact good (ArrayData.edit ok _ _ h) _ _
      trivial
   | swap =>
      simp only [perform]
      split
      next h => exact good (ArrayData.edit (ArrayData.edit ok _ _ h.1) _ _ h.2) _ _
      trivial
   | tail =>
      rw [perform]
      split
      · trivial
      exact ok

theorem advances {r : Behavior} (ok : (snapshot k s).Sound) (next : (observe k r).valid) :
    (snapshot k (r.next s)).Sound := by
   cases r <;> first | exact ok | exact next

theorem invariant (a : Input) (ro : Bool) (free : separate k) (ok : (snapshot k s).Sound)
    (op : Op) : (snapshot k ((Arrays.meaning k op a ro s).next s)).Sound := by
   refine advances ok ?_
   rw [contents a ro free ok op]
   exact validResponse _ ok _ _ _

end ArrayFaith
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace ArrayFaith

open Arrays (Op)
open ArrayReader (front parse)
open OpenABI (Method)
open Language.Timeline
open Persistent (ready invoke atHome)
open WordVM.Routes (Call)

/-- The logical machine uses the complete ABI; there is no premise
    that a successful selector or index has already been chosen. -/
def returnAt (v : ArrayData) (e : Env) (d : Method Op) :=
    if (e.value = 0 ∨ d.paid = true) ∧ 4+32*d.types.length ≤ e.input.length then
       if Language.accepts (Tape.args e.input) 0 d.types then
         perform v e.isStatic (Tape.args e.input) d.body
       else Response.revert []
    else .revert []

def find (v : ArrayData) (e : Env) : List (Method Op) → Response
   | [] => .revert []
   | d::ds => if e.input.take 4 = d.tag.bytes then returnAt v e d else find v e ds

def execute (p : ArrayReader.Unit) (v : ArrayData) (e : Env) :=
   if e.input.length < 4 then Response.revert [] else find v e p.entries

def Response.next (before : ArrayData) : Response → ArrayData
   | .ok after _ => after
   | _ => before

variable {k : Word} {s : Store Word} {p : ArrayReader.Unit}

theorem matchesBody (e : Env) (d : Method Op)
    (free : separate k) (ok : (snapshot k s).Sound) :
    observe k (OpenABI.call (Arrays.meaning k) e s d) = returnAt (snapshot k s) e d := by
   unfold OpenABI.call returnAt
   split
   · split
     · exact contents _ _ free ok _
     rfl
   rfl

theorem simulated (e : Env) (free : separate p.field.base)
    (ok : (snapshot p.field.base s).Sound) :
    observe p.field.base (front.meaning p e s) = execute p (snapshot p.field.base s) e := by
   change observe _ (OpenABI.eval (Arrays.meaning p.field.base) p.entries e s) = _
   rw [OpenABI.eval,execute]
   split
   · rfl
   generalize p.entries = ds
   induction ds with
   | nil => rfl
   | cons d ds ih =>
     rw [OpenABI.seek,find]
     split
     · exact matchesBody _ _ free ok
     exact ih

theorem reestablished (e : Env) {v} (ok : ArrayData.Sound v) (p : ArrayReader.Unit) :
    (execute p v e).valid := by
   rw [execute]
   split
   · trivial
   induction p.entries with
   | nil => trivial
   | cons d ds ih =>
      rw [find]
      split
      · rw [returnAt]
        split
        · split
          · exact validResponse _ ok _ _ _
          trivial
        trivial
      exact ih

/-- The machine and the abstract array carry identical observable
    state across calls. Aborts (including static violations) commit
    nothing. A transaction split does not drop the array. -/
inductive History (m : Image) (p : ArrayReader.Unit) (a : Address) (c : Config) :
    ArrayData → Journal → List Event → Prop where
  | done {v w} (live : ready w a m.target.code) (ok : v.Sound)
       (contents : snapshot p.field.base (field w a) = v) : History m p a c v w []
  | split {v w es} (live : ready w a m.target.code) (ok : v.Sound)
       (contents : snapshot p.field.base (field w a) = v)
       (remaining : History m p a c v (restart w) es) :
       History m p a c v w (.newTransaction::es)
  | call {v w es r} {q : Call} {out : Behavior} (live : ready w a m.target.code)
       (ok : v.Sound) (contents : snapshot p.field.base (field w a) = v)
       (actual : invoke c q.fuel q.budget w (atHome q.env a) = .ok r)
       (committed : EffectTree.ResultOK w a m.target.code q.budget m.reserve out r)
       (same : observe p.field.base out = execute p v (atHome q.env a))
       (remaining : History m p a c
          ((execute p v (atHome q.env a)).next v) r.world es) :
       History m p a c v w (.call q::es)

theorem nextStep (k : Word) (out : Behavior) (s : Store Word) :
    (observe k out).next (snapshot k s) = snapshot k (out.next s) := by
   cases out <;> rfl

theorem paths {m : Image} {a c w es} (free : separate p.field.base)
    (h : EffectTree.Chain m (front.meaning p) a c s w es)
    (ok : (snapshot p.field.base s).Sound) :
    History m p a c (snapshot p.field.base s) w es := by
  induction h with
  | done live eq => exact .done live ok (congrArg _ eq)
  | split live eq _ ih => exact .split live ok (congrArg _ eq) (ih ok)
  | @call w0 j tail q r live eq hit good _ ih =>
     have same := simulated (atHome q.env a) free ok
     refine .call live ok (congrArg _ eq) hit good same ?_
     rw [←same,nextStep]
     exact ih (advances ok (same.symm ▸ reestablished _ ok p))

def Exact (m : Image) (p : ArrayReader.Unit) :=
  EffectTree.Correct m (front.meaning p) ∧
    ∀ c, Keyed.Tariff c → ∀ checkpoint a g (es : List Event),
     (∀ q ∈ es, Allowed m.reserve q) →
       History m p a c blank (m.target.deposit c checkpoint a g).world es

theorem correspondence {m : Image} (free : separate p.field.base)
    (h : EffectTree.Correct m (front.meaning p)) : Exact m p := by
  refine ⟨h,?_⟩
  intro c tariff cp a g es enough
  have trace := (h.2.2.2 c tariff).2.2.1 cp a g es enough
  have h := paths free trace (by rw [starts];exact initially)
  rwa [starts] at h

def layoutSafe (s : Bytes) : Bool :=
   match parse s with
   | some p => check p.field.base
   | none => false

def Model (m : Image) := ∃ p, parse m.source = some p ∧ separate p.field.base ∧ Exact m p

theorem consistent {m : Image} (ok : layoutSafe m.source = true)
    (legal : EffectTree.Preserves front m) : Model m := by
   obtain ⟨u,h,law⟩ := legal
   change parse m.source = some u at h
   rw [layoutSafe,h] at ok
   have free := of_decide_eq_true ok
   exact ⟨u,h,free,correspondence free law⟩

def Statement : Prop :=
  CheckedChoice.Complete front ∧
  (∀ s n alternatives, EffectTree.Domain front s → layoutSafe s = true →
    ∃ m, CheckedChoice.build front s n alternatives = some m ∧ Model m) ∧
  (∀ s n alternatives m,
    CheckedChoice.build front s n alternatives = some m → layoutSafe s = true →
    m.source = s ∧ Model m)

theorem complete : Statement := by
   have entire := CheckedChoice.every front
   refine ⟨entire,?_,?_⟩
   · intro s n alternatives dom good
     obtain ⟨m,run⟩ := (entire.1 _ n alternatives).mp dom
     obtain ⟨_,same,ok⟩ := CheckedChoice.emits front run
     exact ⟨m,run,consistent (by rwa [same]) ok⟩
   intro s n alternatives m run good
   obtain ⟨_,same,ok⟩ := CheckedChoice.emits front run
   exact ⟨same,consistent (by rwa [same]) ok⟩

def Whole (bs : List EffectTree.Collection) :=
    CheckedChoice.Included front bs ∧ ∀ b ∈ bs, layoutSafe b.file = true

theorem holdsForAll {bs} (all : Whole bs) :
   ∀ b ∈ bs, EffectTree.Domain front b.file ∧
    ∀ x ∈ b.generated :: b.offers, Model (x.claim b.file) := by
   intro b mem
   obtain ⟨h,law⟩ := CheckedChoice.allOutputs front all.1 b mem
   exact ⟨h,fun x present => consistent (all.2 _ mem) (law x present)⟩

/-- Check separation once per distinct base. Prove which base
    belongs to each source, not which one a producer claims. -/
def slotOf (s : Bytes) := (ArrayReader.declarations s).map (fun u => u.field.base)

theorem eligible {b : EffectTree.Collection} {k : Word}
    (belongs : slotOf b.file = some k) (free : separate k)
    (law : CheckedChoice.Images front b) : layoutSafe b.file = true := by
  obtain ⟨p,h,_⟩ := law.1.1
  change parse b.file = some p at h
  rw [layoutSafe,h]
  obtain ⟨u,ps,a⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp a
  cases eq
  rw [slotOf,ps,Option.map_some] at belongs
  cases belongs
  exact decide_eq_true free

end ArrayFaith
end LedgerVM

end
