import VerifiedCompiler.Layout.Guards

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
open WordVM Width
namespace Packing

/-! A sign extension can cancel the difference between SAR and SHR
only when none of the shifted-in bits lie in the extension's input. -/
theorem signedShift (n : Size) (k x : Word) (room : bits n+k.toNat ≤ 256) :
     Evm.signextend (Series.w n.val) (Evm.sar k x) =
       Evm.signextend (Series.w n.val) (Evm.shr k x) := by
    have a : k.ult 256 = true :=
      BitVec.ult_iff_toNat_lt.mpr (show k.toNat < 256 by have := bitsFit n;omega)
    rw [sextWidth,sextWidth,Evm.sar,Evm.shr,a,Bool.cond_true,Bool.cond_true]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have fit : i < 256 := by omega
    have stay : k.toNat+i < 256 := by omega
    change ((x.sshiftRight' k).setWidth (bits n)).getLsbD i =
       ((x >>> k.toNat).setWidth (bits n)).getLsbD i
    simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_sshiftRight',
         BitVec.getLsbD_ushiftRight,decide_eq_false (Nat.not_le.mpr fit),
         Bool.not_false,Bool.true_and,stay,ite_eq_left]

theorem signedIf (p k x : Word) (fit : p.toNat < 32)
    (ok : 8*(p.toNat+1)+k.toNat ≤ 256) :
    Evm.signextend p (Evm.sar k x) = Evm.signextend p (Evm.shr k x) := by
    have eq : Series.w p.toNat = p := by simp only [Series.w,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    have h := signedShift ⟨p.toNat,fit⟩ k x ok
    simp only [eq] at h
    exact h

theorem cancelled (m a n b : Word) (h : m &&& n = 0) :
   Evm.and m (Evm.or a (Evm.and n b)) = Evm.and m a := by
   rw [Evm.or,Evm.and,Evm.and,Evm.and,BitVec.and_or_distrib_left,
       ←BitVec.and_assoc,h]
   exact (congrArg (fun w : Word => m &&& a ||| w) (show (0:Word) &&& b = 0 from BitVec.zero_and)).trans BitVec.or_zero

def grab (op : Binary) (x y : Signal) : Signal :=
   match op,x,y with
   | .signextend,.literal p,.binary .sar (.literal k) a =>
      if p.toNat < 32 ∧ 8*(p.toNat+1)+k.toNat ≤ 256 then
          .binary .signextend x (.binary .shr (.literal k) a)
      else .binary op x y
   | .band,.literal m,.binary .bor a (.binary .band (.literal n) _) =>
      if m &&& n = 0 then .binary .band x a else .binary op x y
   | _,_,_ => .binary op x y

theorem grabLaw (op : Binary) (x y : Signal) (a : Input) :
    (grab op x y).eval a = op.apply (x.eval a) (y.eval a) := by
   unfold grab
   split
   next p k v =>
      split
      next h => exact (signedIf p k (v.eval a) h.1 h.2).symm
      rfl
   next m v n b =>
      split
      next h => exact (cancelled m (v.eval a) n (b.eval a) h).symm
      rfl
   rfl

def harvest := Path.RewriteBinary.lift ⟨grab,grabLaw⟩

def installPass (hints : List Shape) := (tidy hints).thenDo harvest
def lastPass (hints : List Shape) := Path.polished.thenDo (release hints)

def maskedView (fs : Fields) (hints : List Shape) (t : Tree) : Tree :=
  let f := installPass hints
  let u := completePrefix (f.transform t)
  (lastPass hints).transform (dropHigh fs (table fs) u)

theorem viewLaw {p : Contract} {w : Journal} {e : Env} (size : p.logical.layout.Valid)
    (pad : Clear p.fields (field w e.address)) (bounds : e.input.length < 2^256)
    (hints : List Shape) (t : Tree) :
    (maskedView p.fields hints t).eval (atEntry p.logical.layout w e) =
      t.eval (atEntry p.logical.layout w e) := by
   change _ = t.eval (atEntry (table p.fields) w e)
   simp only [Contract.logical,maskedView]
   rw [Rewrite.law,cleans size pad _ (List.Subset.refl _),prefixLaw bounds,Rewrite.law]

def verifyCall (op : Path.Selection) (left right : Rewrite) (m : Image)
    (n j : Nat) (check : Fields → Tree → Tree) : Bool :=
   match read m.source with
   | some p =>
      let h := optimize op
      h.admissible (.packed p) &&
       match nativeTree m p.logical.layout n with
       | some y => agrees j (check p.fields (left.transform (h.tree (.packed p))))
                      (check p.fields (right.transform y))
       | none => false
   | none => false

def postProcess (hs : List Shape) (fs : Fields) (t : Tree) : Tree :=
    (lastPass hs).transform (dropHigh fs (table fs) (completePrefix t))

def verifyHistory (hs : List Shape) (m : Image) (n j : Nat) :=
   verifyCall (Path.allWidths false) (installPass hs) (installPass hs)
      m n j (postProcess hs)

theorem afterCheck {hs m n j} (h : verifyHistory hs m n j = true) :
    ExactAfterCreate m := by
    unfold verifyHistory verifyCall at h
    split at h
    next p parsed =>
       obtain ⟨good,ok⟩ := (Bool.and_eq_true _ _).mp h
       split at ok
       next y target =>
          refine unpack parsed good target ?_
          intro e w len fresh
          have eq := compared ok (atEntry p.logical.layout w e)
          have size := ((optimize (Path.allWidths false)).proof _ good).1.1
          have lift := fun t => viewLaw (p:=p) (w:=w) (e:=e) size fresh len hs t
          exact (lift _).symm.trans (eq.trans (lift _))
       contradiction
    contradiction

theorem pinHistory {hs m k n j}
    (sealed : Sealed.identical k m = true)
    (yes : verifyHistory hs m n j = true) :
    k = m ∧ ExactAfterCreate k := by
  cases Sealed.exactBytes.mp sealed
  exact ⟨rfl,afterCheck yes⟩

theorem standalone {m : Image} (literal : (read m.source).isSome = true)
    (strong : Preserves source.read m) : ExactAfterCreate m := by
   obtain ⟨p,ok⟩ := Option.isSome_iff_exists.mp literal
   have src : source.read m.source = some p.logical := by
      simp [Front.read,source,ingest,ok,Item.meaning]
   obtain ⟨d,g,pd,s,n,k,_⟩ := strong (profile 55555) (realized _)
   cases Option.some.inj (src.symm.trans g)
   refine ⟨p,ok,src,(checkedLayout ok).1,pd,s,n,k,?_⟩
   intro c fees
   obtain ⟨q,h,_,_,_,_,create,behavior,_,traces,boot⟩ := strong c fees
   cases Option.some.inj (src.symm.trans h)
   have complete : Tracks p m c := fun w e n g live enough _ =>
        behavior w e n g live enough
   exact ⟨create,complete,trackedPorts complete pd,traces,boot⟩

end Packing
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
open WordVM Width
namespace Packing

/-! A serialized batch tags the strength of each raw-byte verdict.
Both modes include actual deployment, complete dispatch histories,
per-selector witness and resource obligations. Universal mode
additionally covers arbitrary dirty padding. -/

open Width.Path (Payload)

structure Candidate where
   arbitrary : Bool
   output : Payload

structure Row where
   src : Bytes
   slots : Layout
   hints : List Shape
   steps : Nat
   depth : Nat
   direct : Payload
   plain : Candidate
   gas : Candidate
   size : Candidate

namespace Row

def check (q : Row) (t : Candidate) : Bool :=
   let m := t.output.image q.src
   if t.arbitrary then
      let f := installPass q.hints
      trial (Path.allWidths false) f f m q.slots q.steps q.depth
   else verifyHistory q.hints m q.steps q.depth

def verifies (q : Row) : Bool :=
   layoutChecked (q.direct.image q.src) &&
      q.check q.plain && q.check q.gas && q.check q.size

def Covers (q : Row) (t : Candidate) :=
   let m := t.output.image q.src
   ExactAfterCreate m ∧ (t.arbitrary = true → Preserves source.read m)

theorem sound {q : Row} (literal : (read q.src).isSome = true)
    {t} (ok : q.check t = true) : q.Covers t := by
    unfold check at ok
    dsimp only at ok
    split at ok
    · have proof := resolved ok
      exact ⟨standalone literal proof,fun _ => proof⟩
    next no =>
      exact ⟨afterCheck ok,fun h => (no h).elim⟩

def Claim (q : Row) :=
    Issued (q.direct.image q.src) ∧
    q.Covers q.plain ∧ q.Covers q.gas ∧ q.Covers q.size ∧
    ∃ p, read q.src = some p ∧ p.logical.Protocol ∧
       ∀ m ∈ [q.direct, q.plain.output, q.gas.output, q.size.output],
         ∀ c, Fees c →
            Booted p.logical.layout (m.image q.src).reserve (m.image q.src).target c p.logical.meaning

end Row

theorem common {s : Bytes} {p m} (parsed : read s = some p)
    (same : s = m.source) (yes : ExactAfterCreate m) :
    ∀ c, Fees c → Booted p.logical.layout m.reserve m.target c p.logical.meaning := by
   obtain ⟨v,r,_,_,_,_,_,_,holds⟩ := yes
   rw [same] at parsed
   cases Option.some.inj (parsed.symm.trans r)
   exact fun c fees => (holds c fees).2.2.2.1

theorem Row.accept {q : Row} (h : q.verifies = true) : q.Claim := by
   simp only [Row.verifies,Bool.and_eq_true] at h
   obtain ⟨⟨⟨ok,a⟩,b⟩,c⟩ := h
   have made := producer ok
   obtain ⟨p,parsed,_,_,_⟩ := made.1
   have literal : (read q.src).isSome = true := Option.isSome_iff_exists.mpr ⟨p,parsed⟩
   have x := Row.sound literal a
   have y := Row.sound literal b
   have z := Row.sound literal c
   have direct := standalone literal made.2.2.2
   obtain ⟨d,r,_,_,valid,_⟩ := direct
   cases Option.some.inj (parsed.symm.trans r)
   refine ⟨made,x,y,z,p,parsed,valid,?_⟩
   intro out mem
   simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
   rcases mem with rfl|rfl|rfl|rfl
   · exact common parsed rfl (standalone literal made.2.2.2)
   · exact common parsed rfl x.1
   · exact common parsed rfl y.1
   exact common parsed rfl z.1

def Certified (rs : List Row) := ∀ r ∈ rs, r.Claim
theorem certify {rs : List Row} (ok : rs.all Row.verifies = true) : Certified rs :=
   fun _ h => Row.accept (List.all_eq_true.mp ok _ h)

theorem both {a b : List Row} (left : Certified a) (right : Certified b) : Certified (a++b) := by
    intro r hr
    rcases List.mem_append.mp hr with yes|yes
    · exact left _ yes
    exact right _ yes

/-! Weakening the pre-state from arbitrary raw cells to deployment histories
cannot turn any concrete post-creation discrepancy into a proof. -/
theorem noRecovery {m e x y} (bad : Loss source.read m e x y)
    {other : Image} (matchSource : m.source = other.source) (good : ExactAfterCreate other) :
    m.target.code ≠ other.target.code := by
   intro identicalCode
   let c := profile 55555
   obtain ⟨_,addr,scope,_,live,clear,p,src,_,pred,runs⟩ := (bad.2 c (realized _)).1
   obtain ⟨q,_,front,_,_,_,_,_,holds⟩ := good
   have model := (holds c (realized _)).2.1
   rw [←matchSource] at front
   cases Option.some.inj (src.symm.trans front)
   let b := other.reserve
   let n := max m.reserve.steps b.steps
   let g := max m.reserve.gas b.gas
   have ready : Persistent.ready (Sealed.entry c m).world e.address other.target.code := by
      rw [addr,←identicalCode];exact live
   obtain ⟨r,ran,res,_⟩ := runs n g (Nat.le_max_left _ _) (Nat.le_max_left _ _)
   obtain ⟨t,same,done⟩ :=
      model _ e n g ready ⟨scope,Nat.le_max_right _ _,Nat.le_max_right _ _⟩ (by rw [addr,clear];exact clearEmpty _)
   cases (show r = t from by rw [ran] at same;cases same;rfl)
   have inspectRaw := visible done.viewOK
   rw [addr,clear,pred] at inspectRaw
   exact bad.1 (Option.some.inj (inspectRaw.symm.trans res))

end Packing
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
open WordVM Width
namespace Packing

/-! Transparent cuts. A proposal may materialize a source circuit
and a native trace. Check the complete trees and layout for equality;
only then normalize. This avoids repeatedly traversing the producer
inside the comparison, without trusting the proposed intermediates. -/

deriving instance DecidableEq for Span
deriving instance DecidableEq for Field

def frontOf (q : Row) : Option (Fields × Tree) := do
   let p ← read q.src
   let h := optimize (Path.allWidths false)
   guard (h.admissible (.packed p))
   guard (p.logical.layout = q.slots)
   return (p.fields,h.tree (.packed p))

def backOf (q : Row) (t : Candidate) :=
   nativeTree (t.output.image q.src) q.slots q.steps

def discharged (q : Row) (t : Candidate) (fs : Fields) (x y : Tree) :=
   let f := (installPass q.hints).transform
   if t.arbitrary then agrees q.depth (f x) (f y)
   else agrees q.depth (postProcess q.hints fs (f x)) (postProcess q.hints fs (f y))

theorem folded {q : Row} {t : Candidate} {fs x y}
    (seen : frontOf q = some (fs,x))
    (walked : backOf q t = some y)
    (yes : discharged q t fs x y = true) : q.check t = true := by
   simp only [frontOf,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at seen
   obtain ⟨p,parsed,_,ok,_,layout,tail⟩ := seen
   have good : (optimize (Path.allWidths false)).admissible (.packed p) = true := by
      split at ok <;> first | assumption | contradiction
   have same : p.logical.layout = q.slots := by
      split at layout <;> first | assumption | contradiction
   cases tail
   unfold backOf at walked
   have cert : sourceTree (optimize (Path.allWidths false)) q.src q.slots =
       some ((optimize (Path.allWidths false)).tree (.packed p)) := by
      have ing : source.parse q.src = some (.packed p) := by
         simp [source,ingest,parsed]
      simp only [sourceTree,ing,Option.bind_eq_bind,Option.bind_some,guard,good,
         ite_true,Option.pure_def]
      change (if p.logical.layout = q.slots then some () else failure).bind _ = _
      rw [ite_eq_left same];rfl
   simp only [Row.check,discharged] at *
   split
   next all =>
      rw [ite_eq_left all] at yes
      unfold trial
      rw [walked]
      simp only [Path.Payload.image,cert]
      exact yes
   next someStates =>
      rw [ite_eq_right someStates] at yes
      have take : read (t.output.image q.src).source = some p := parsed
      simp only [verifyHistory,verifyCall,take,good,Bool.true_and,same,walked]
      exact yes

theorem collected {q : Row} (made : layoutChecked (q.direct.image q.src) = true)
   (standard : q.check q.plain = true) (gas : q.check q.gas = true)
   (size : q.check q.size = true) : q.Claim :=
   Row.accept ((Bool.and_eq_true _ _).mpr
     ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨made,standard⟩,gas⟩,size⟩)

theorem singleton {r} (h : Row.Claim r) : Certified [r] := by
    intro x yes
    cases List.mem_singleton.mp yes
    exact h

end Packing
end Language
end LedgerVM

end
