import VerifiedCompiler.State.Compiler

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language

/-! Independent ABI domains. Signed extension, zero extension and right
    padding of fixed-length byte strings have different obligations.
    In particular a non-canonical word is rejected, not cleaned. -/

inductive ScalarType where
  | uint (width : Fin 32)
  | sint (width : Fin 32)
  | bytes (width : Fin 32)
  | addr
  | bit
  deriving Repr, DecidableEq, BEq

def bits (n : Fin 32) := 8 * (n.val + 1)
def half (n : Fin 32) : Nat := 2^(bits n-1)
def signed (n : Fin 32) (v : Word) :=
   v.toNat < half n ∨ limit-half n ≤ v.toNat

def canonical : ScalarType → Word → Prop
  | .uint n, v => v.toNat < 2^bits n
  | .sint n, v => signed n v
  | .bytes n, v => v.toNat % (2^(256-bits n)) = 0
  | .addr, v => v.toNat < 2^160
  | .bit, v => v.toNat < 2

instance (t : ScalarType) (v : Word) : Decidable (canonical t v) := by
   cases t <;> simp only [canonical,signed] <;> infer_instance

private theorem zeroNat : (0 : Word).toNat = 0 := rfl

instance (n : Fin 32) (w : Word) : Decidable (signed n w) := by
  unfold signed
  infer_instance

theorem zero (t : ScalarType) : canonical t 0 := by
  cases t <;> simp only [canonical,signed,zeroNat,Nat.zero_mod,half]
  all_goals first | left; exact Nat.two_pow_pos _ | exact Nat.two_pow_pos _ | decide

def test (t : ScalarType) (v : Signal) : Signal :=
   match t with
   | .uint n =>
     if bits n = 256 then .literal 1 else
     .binary .lt v (.literal (Series.w (2^bits n)))
   | .sint n => .binary .bor (.binary .lt v (.literal (Series.w (half n))))
      (.unary .isZero (.binary .lt v (.literal (Series.w (limit-half n)))))
   | .bytes n => .unary .isZero (.binary .mod v (.literal (Series.w (2^(256-bits n)))))
   | .addr => .binary .lt v (.literal (Series.w (2^160)))
   | .bit => .binary .lt v (.literal 2)

theorem natWord (n : Nat) (h : n < 2^256) : (Series.w n).toNat = n :=
   Nat.mod_eq_of_lt h

theorem shortPower (n : Nat) (h : n < 256) : 2^n < (2^256:Nat) :=
   Nat.pow_lt_pow_right (by decide) h

theorem rightPad (n : Fin 32) (w : Word) :
    Evm.mod w (Series.w (2^(256-bits n))) = 0 ↔
       w.toNat % 2^(256-bits n) = 0 := by
   have eq := natWord _ (shortPower (256-bits n) (by unfold bits;omega))
   have ne : Series.w (2^(256-bits n)) ≠ 0 := by
      intro h
      rw [h,zeroNat] at eq
      exact Nat.ne_of_gt (Nat.two_pow_pos _) eq.symm
   rw [← BitVec.toNat_inj,modExact _ _ ne,eq,zeroNat]

theorem rangeSigned (n : Fin 32) (w : Word) :
    Evm.or (Evm.lt w (Series.w (half n)))
     (Evm.iszero (Evm.lt w (Series.w (limit-half n)))) = flagWord (signed n w) := by
   have hi := shortPower (bits n-1) (by unfold bits;omega)
   have lo : 0 < half n := Nat.two_pow_pos _
   have upper := natWord (limit-half n) (by unfold limit;omega)
   have lower := natWord (half n) hi
   simp only [ltTest,upper,lower,zeroTest,signed,flagWord]
   split <;> split <;> simp_all [Evm.or]
   omega

theorem inspect (t : ScalarType) (v : Signal) (a : Input) :
   (test t v).eval a = flagWord (canonical t (v.eval a)) := by
   cases t with
   | uint n =>
      change (test (.uint n) v).eval a = flagWord ((v.eval a).toNat < 2^bits n)
      rw [test]
      split
      next h =>
        have yes : (v.eval a).toNat < 2^bits n := h.symm ▸ (v.eval a).isLt
        rw [flagWord,ite_eq_left yes];rfl
      next h =>
        change Evm.lt (v.eval a) (Series.w (2^bits n)) = _
        rw [ltTest]
        apply flagCongr
        rw [natWord _ (shortPower _ (by unfold bits at *;omega))]
   | sint n => exact rangeSigned n _
   | bytes n =>
      change Evm.iszero (Evm.mod _ _) = _
      rw [zeroTest]
      exact flagCongr (rightPad n _)
   | addr => exact ltTest (v.eval a) (Series.w (2^160))
   | bit => exact ltTest _ 2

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

/-! Fixed-width ABI decoder and its all-input proof. A slot
    admission is checked before entering the function; zero-padding
    outside the frame cannot substitute for an omitted argument. -/

def abiName : ScalarType → String
 | .uint n => "uint" ++ toString (bits n)
 | .sint n => "int" ++ toString (bits n)
 | .bytes n => "bytes" ++ toString (n.val+1)
 | .bit => "bool"
 | .addr => "address"

def accepts (a : Input) : Nat → List ScalarType → Bool
  | _,[] => true
  | j,t::ts => decide (canonical t (a j)) && accepts a (j+1) ts

theorem acceptsZero (arity : Nat) (i : Nat) (ts : List ScalarType) :
    accepts (values (List.replicate arity 0)) i ts = true := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts go =>
     have same : values (List.replicate arity 0) i = 0 := by
       simp only [values,List.getElem?_replicate]
       split <;> rfl
     simp only [accepts,same,zero t,decide_true,go,Bool.and_true]

def readIndex (i : Nat) : Signal :=
   if fit : i < bottom then .arg ⟨i,by unfold bottom at fit;omega⟩ else .literal 0

def gates (ok : Tree) : Nat → List ScalarType → Tree
  | _,[] => ok
  | i,t::ts => .ask (test t (readIndex i)) (gates ok (i+1) ts) FromSource.rejectCall

theorem readIndexValue (l : Layout) (w : Journal) (e : Env) (i : Nat) (ok : i < bottom) :
    (readIndex i).eval (atEntry l w e) = Tape.args e.input i := by
  have low : i < cap := Nat.lt_trans ok (by decide)
  have out : ¬window i := fun h => (Nat.not_le_of_lt ok) h.1
  simp only [readIndex,dite_eq_left ok,Signal.eval,atEntry,input,ite_eq_right out,image,ite_eq_left low]

theorem screened (l : Layout) (w : Journal) (e : Env) (t : Tree)
    (i : Nat) (ts : List ScalarType) (h : i+ts.length ≤ bottom) :
   (gates t i ts).eval (atEntry l w e) =
     if accepts (Tape.args e.input) i ts then t.eval (atEntry l w e) else deny := by
  induction ts generalizing i with
  | nil => rfl
  | cons x xs go =>
     rw [List.length_cons] at h
     rw [gates,Tree.eval,inspect,readIndexValue _ _ _ _ (by omega),accepts,go _ (by omega)]
     by_cases pass : canonical x (Tape.args e.input i)
     · simp only [flagWord,pass,ite_true,ite_eq_right (show (1:Word) ≠ 0 by decide),
         decide_true,Bool.true_and]
     simp only [flagWord,pass,ite_false,ite_true,decide_false,Bool.false_and,Bool.false_eq_true]
     rfl

structure Entry where
  decl : WordVM.Reader.Decl
  types : List ScalarType
  payable : Bool := false

def Entry.signature (d : Entry) : Bytes :=
    WordVM.Reader.raw d.decl.name ++ [40] ++
     List.intercalate [44] (d.types.map (fun x => WordVM.Reader.raw (WordVM.Reader.word (abiName x)))) ++ [41]

def Entry.tag (d : Entry) := Two.tag d.signature
def Entry.sized (d : Entry) :=
   decide (d.types.length = d.decl.inputs ∧ d.decl.inputs ≤ bottom)

def Entry.port (l : Layout) (d : Entry) : Port :=
   ⟨d.tag,fun xs => xs.length = d.decl.inputs ∧ accepts (values xs) 0 d.types = true,
      Source.method l d.decl⟩

theorem portInhabited (l : Layout) (d : Entry) :
    ∃ xs, (d.port l).use xs :=
   ⟨List.replicate d.decl.inputs 0,List.length_replicate,acceptsZero _ _ _⟩

theorem emitSize (key : Twin.Tag) (xs : List Word) :
    (wire key xs).length = 4+32*xs.length := by
  rw [wire,List.length_append,Tape.sizeWords];rfl

theorem exactBytes (key : Twin.Tag) (xs : List Word) :
   (wire key xs).take 4 = key.bytes := by
  rw [wire,show 4 = key.bytes.length by rfl,List.take_left]

theorem alignedTag (key : Twin.Tag) (e : Env) (width : 4 ≤ e.input.length) :
    key.key = Gate.selector e.input ↔ e.input.take 4 = key.bytes := by
  rw [Gate.firstFour,eq_comm];exact Twin.tagMatch _ _ width

theorem wordsRead (key : Twin.Tag) (xs : List Word) :
    Tape.args (wire key xs) = values xs := by
  funext i
  exact Tape.readOne xs key.bytes i

def interact (l : Layout) (p : Entry) (e : Env) (s : Store Word) : Behavior :=
  if (e.value = 0 ∨ p.payable = true) ∧ 4+32*p.decl.inputs ≤ e.input.length then
    if accepts (Tape.args e.input) 0 p.types then
       Source.method l p.decl e.isStatic (Tape.args e.input) s
    else .failure []
  else .failure []

def look (l : Layout) (e : Env) (s : Store Word) : List Entry → Behavior
  | [] => .failure []
  | p::ps =>
    if e.input.take 4 = p.tag.bytes then interact l p e s
    else look l e s ps

def mean (l : Layout) (ds : List Entry) (e : Env) (s : Store Word) :=
   if e.input.length < 4 then Behavior.failure [] else look l e s ds

def describe (l : Layout) (ds : List Entry) : Model :=
   ⟨l,ds.map (Entry.port l),mean l ds⟩

theorem footprint (l : Layout) (ds : List Entry) : Local l (mean l ds) := by
  intro e s k outside
  unfold mean
  split
  · rfl
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [look]
    split
    · unfold interact
      split
      · split
        · rw [Source.methodCircuit];exact Source.safe _ _ _ _ k outside
        rfl
      rfl
    exact ih

def keys (ds : List Entry) := ds.map (·.tag.key)

theorem receives (l : Layout) (ds : List Entry) {d : Entry}
    (index : (keys ds).Nodup) (mem : d ∈ ds)
    (xs : List Word) (good : (d.port l).use xs) (e : Env) (s : Store Word) :
    mean l ds (portCall (d.port l) xs e) s =
       Source.method l d.decl e.isStatic (values xs) s := by
  let ce := portCall (d.port l) xs e
  obtain ⟨arity,parts⟩ := good
  have len : ce.input.length = 4 + 32*d.decl.inputs := by
    change (wire d.tag xs).length = _
    rw [emitSize,arity]
  have hit : ce.input.take 4 = d.tag.bytes := exactBytes _ _
  rw [mean,ite_eq_right (show ¬ ce.input.length < 4 by omega)]
  change look l ce s ds = _
  induction ds with
  | nil => contradiction
  | cons first ds ih =>
    rw [look]
    rw [keys,List.map_cons,List.nodup_cons] at index
    rcases List.mem_cons.mp mem with same|later
    · subst first
      have allowed :
         (ce.value = 0 ∨ d.payable = true) ∧ 4+32*d.decl.inputs ≤ ce.input.length :=
           ⟨Or.inl rfl,Nat.le_of_eq len.symm⟩
      have data : Tape.args ce.input = values xs := wordsRead _ _
      rw [ite_eq_left hit,interact,ite_eq_left allowed,data,ite_eq_left parts]
      rfl
    have miss : ce.input.take 4 ≠ first.tag.bytes := by
      intro v
      have h1 := (alignedTag d.tag ce (by omega)).mpr hit
      have h2 := (alignedTag first.tag ce (by omega)).mpr v
      exact index.1 (List.mem_map.mpr ⟨d,later,h1.trans h2.symm⟩)
    rw [ite_eq_right miss]
    exact ih index.2 later

def eligible (l : Layout) (ds : List Entry) :=
  decide l.Valid && !ds.isEmpty && decide (keys ds).Nodup && ds.all Entry.sized

theorem interface {l : Layout} {ds : List Entry} (good : eligible l ds = true) :
    (describe l ds).Protocol := by
   simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at good
   obtain ⟨⟨⟨valid,somePort⟩,distinct⟩,typed⟩ := good
   refine ⟨valid,?_,?_,footprint l ds,?_⟩
   · simpa [describe] using somePort
   · simpa only [keys,describe,List.map_map,Function.comp_def,Entry.port] using distinct
   intro p mem
   obtain ⟨d,inside,rfl⟩ := List.mem_map.mp mem
   have ar : d.decl.inputs ≤ bottom :=
      (of_decide_eq_true (List.all_eq_true.mp typed d inside)).2
   refine ⟨portInhabited _ _,?_⟩
   intro xs ok
   have len : xs.length = d.decl.inputs := ok.1
   refine ⟨?_,receives l ds distinct inside xs ok⟩
   rw [emitSize,len]
   unfold bottom at ar
   omega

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

/-! One proof of dispatch for accepted raw files, including malformed
    calldata and value-bearing calls. Padded selector reads cannot turn
    a one-, two-, or three-byte string into a valid invocation. -/
open FromSource (rejectCall)

def route (l : Layout) (paid : Bool) (d : Entry) : Tree :=
  if paid && !d.payable then rejectCall else
    .ask (.binary .lt width (.literal (Series.w d.decl.lower.handler.minBytes)))
      rejectCall (gates (Symbolic.method l d.decl) 0 d.types)

def table (l : Layout) (paid : Bool) : List Entry → Tree
  | [] => rejectCall
  | d::ds =>
       .ask (.binary .eq (.literal d.tag.key) headKey)
          (route l paid d) (table l paid ds)

def program (l : Layout) (ds : List Entry) : Tree :=
  .ask coin (if ds.any Entry.payable then table l true ds else rejectCall)
      (table l false ds)

theorem routing {l : Layout} (ok : l.Valid) (w : Journal) (e : Env)
   (bound : e.input.length < 2^256) (d : Entry) (valid : d.sized = true) :
   (route l (decide (e.value ≠ 0)) d).eval (atEntry l w e) =
     encode l (interact l d e (field w e.address)) := by
  obtain ⟨ty,arity⟩ := of_decide_eq_true valid
  have permit : ((decide (e.value ≠ 0) && !d.payable) = true) ↔
      ¬(e.value = 0 ∨ d.payable = true) := by simp
  simp only [route,interact,permit]
  split
  next fail => rw [ite_eq_right (fun h => fail h.1)];rfl
  next active =>
    rw [Tree.eval,Symbolic.sizeKey _ w e d.decl bound arity]
    by_cases short : e.input.length < 4+32*d.decl.inputs
    · rw [flagWord,ite_eq_left short,ite_eq_right (show (1:Word) ≠ 0 by decide),
        ite_eq_right (fun h => Nat.not_le_of_lt short h.2)]
      rfl
    have admittedCall := Classical.not_not.mp active
    rw [flagWord,ite_eq_right short,ite_eq_left rfl,
      ite_eq_left ⟨admittedCall,Nat.le_of_not_lt short⟩,screened _ _ _ _ _ _ (by omega)]
    split
    · exact Symbolic.body ok _ arity _ _
    rfl

theorem raw {l : Layout} (ok : l.Valid) (w : Journal) (e : Env)
    (bound : e.input.length < 2^256) (ds : List Entry) (valid : ds.all Entry.sized = true) :
    (table l (decide (e.value ≠ 0)) ds).eval (atEntry l w e) =
       encode l (mean l ds e (field w e.address)) := by
   induction ds with
   | nil => simp only [mean,look,ite_self];rfl
   | cons d ds ih =>
      obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp valid
      have sel : (Signal.binary .eq (.literal d.tag.key) headKey).eval (atEntry l w e) =
         flagWord (d.tag.key = Gate.selector e.input) := eqTest _ (Gate.selector e.input)
      rw [table,Tree.eval,sel,routing ok _ _ bound _ head,ih rest,mean,mean,look]
      by_cases short : e.input.length < 4
      · have no : interact l d e (field w e.address) = .failure [] := by
          rw [interact,ite_eq_right (fun h => Nat.not_le_of_lt short (by have := h.2;omega : 4 ≤ e.input.length))]
        rw [ite_eq_left short,ite_eq_left short,no,ite_self]
      simp only [ite_eq_right short,flagWord,alignedTag d.tag e (by omega)]
      by_cases hit : e.input.take 4 = d.tag.bytes
      · rw [ite_eq_left hit,ite_eq_left hit,ite_eq_right (by decide)]
      rw [ite_eq_right hit,ite_eq_right hit,ite_eq_left rfl]

theorem allFree (l : Layout) (e : Env) (s : Store Word)
    (paid : e.value ≠ 0) (ds : List Entry) (none : ds.any Entry.payable = false) :
    mean l ds e s = .failure [] := by
  rw [mean]
  split
  · rfl
  induction ds with
  | nil => rfl
  | cons p ds ih =>
     simp only [List.any_cons,Bool.or_eq_false_iff] at none
     simp only [look,interact,paid,none.1,Bool.false_eq_true,or_self,false_and,
       ite_false,ih none.2,ite_self]

theorem programLaw {l : Layout} {ds} (ok : eligible l ds = true)
    (e : Env) (w : Journal) (bound : e.input.length < 2^256) :
    (program l ds).eval (atEntry l w e) = encode l (mean l ds e (field w e.address)) := by
   have well := (interface ok).1
   have valid := ((Bool.and_eq_true _ _).mp ok).2
   have whole := raw (l:=l) well w e bound ds valid
   rw [program,Tree.eval,show coin.eval (atEntry l w e) = e.value from rfl]
   split
   next free => simpa only [free,ne_eq,not_true_eq_false,decide_false] using whole
   next paid =>
     rw [decide_eq_true paid] at whole
     cases no : ds.any Entry.payable with
     | true => exact whole
     | false => rw [allFree _ _ _ paid ds no];rfl

structure File where
   layout : Layout
   entries : List Entry

def language (read : Bytes → Option File) : Front File :=
  ⟨read,fun file => describe file.layout file.entries⟩

def generator (read : Bytes → Option File) : Circuit (language read) where
  admissible file := eligible file.layout file.entries
  tree file := program file.layout file.entries
  proof _ ok := ⟨interface ok,programLaw ok⟩

theorem certified (read : Bytes → Option File) : Guarantee (generator read) :=
  every _

end Language
end LedgerVM

end
