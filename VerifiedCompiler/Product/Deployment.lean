import VerifiedCompiler.Product.Reader

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Timeline
open WordVM Width Packing SolarTV.Execution
open LedgerVM.Source (Proceed use reply)

/-! A sequence of calls may describe one transaction, multiple
transactions, or both. Between transactions, EIP-1153 storage is
empty for every account; persistent storage remains byte-exact.
Never assume a transient reset between two calls of one transaction. -/
def nextAccount (a : Account) : Account :=
   {a with transient:=[],created:=false}

def restart (w : Journal) : Journal :=
   let xs := w.accounts.map nextAccount
   {accounts:=xs,original:=xs,warmAddresses:=[],warmSlots:=[],logs:=[],refund:=0}

theorem accountLaw (w : Journal) (a : Address) :
    account (restart w) a = nextAccount (account w a) := by
   unfold account restart
   dsimp only
   induction w.accounts with
   | nil => rfl
   | cons h rest ih =>
       by_cases eq : h.address = a
       · simp [nextAccount,eq]
       simp only [List.map_cons,List.find?_cons]
       have step : (nextAccount h).address = h.address := rfl
       simp only [step,show (h.address == a) = false from by simp [eq]]
       exact ih

def reset (s : Store Word) : Store Word := fun k =>
    if k.1 then 0 else s k

theorem storage (w : Journal) (a : Address) :
   field (restart w) a = reset (field w a) := by
   funext i
   rcases i with ⟨_|_,j⟩ <;>
     simp [reset,field,Gate.readSlot,accountLaw,nextAccount,slotsRead]

theorem unchanged {w a code} (ready : Persistent.ready w a code) :
    Persistent.ready (restart w) a code := by
    simpa only [Persistent.ready,accountLaw,nextAccount] using ready

theorem padded {fs s} (ok : Clear fs s) : Clear fs (reset s) := by
   intro k i bound above
   unfold reset
   split
   · simp
   exact ok k i bound above

open Persistent (invoke ready atHome)
open WordVM.Routes (Call)

inductive Event where
  | call (q : Call)
  | newTransaction

def Allowed (budget : Budget) : Event → Prop
   | .call q => Adequate budget q.env q.fuel q.budget
   | .newTransaction => True

inductive Chain (m : Image) (d : Model) (a : Address) (c : Config) :
    Store Word → Journal → List Event → Prop where
  | done {s w} (live : ready w a m.target.code) (endState : field w a = s) :
       Chain m d a c s w []
  | split {s w tail} (live : ready w a m.target.code) (state : field w a = s)
      (remaining : Chain m d a c (reset s) (restart w) tail) :
       Chain m d a c s w (.newTransaction::tail)
  | call {s w tail} {q : Call} {r} (live : ready w a m.target.code) (state : field w a = s)
      (actual : invoke c q.fuel q.budget w (atHome q.env a) = .ok r)
      (matchCall : Done d.layout w a m.target.code q.budget m.reserve
         (d.meaning (atHome q.env a) s) r)
      (remaining : Chain m d a c ((d.meaning (atHome q.env a) s).next s) r.world tail) :
       Chain m d a c s w (.call q::tail)

/-- Keep the invariant on source words separate from the relation
between the two worlds. Both must be re-established after a reset. -/
structure Stepwise (inv : Store Word → Prop) (m : Image) (d : Model) (c : Config) : Prop where
   valid : d.Protocol
   empty : inv (fun _ => 0)
   resettable : ∀ s, inv s → inv (reset s)
   closed : ∀ e s, inv s → inv ((d.meaning e s).next s)
   one : ∀ w (e : Env) n g, ready w e.address m.target.code →
       Adequate m.reserve e n g → inv (field w e.address) →
       ∃ r, invoke c n g w e = .ok r ∧
       Done d.layout w e.address m.target.code g m.reserve
         (d.meaning e (field w e.address)) r

theorem traces {inv m d c} (h : Stepwise inv m d c)
    {a : Address} (ev : List Event)
    (enough : ∀ q ∈ ev, Allowed m.reserve q)
    (s : Store Word) (w : Journal) (live : ready w a m.target.code)
    (eq : field w a = s) (invariant : inv s) :
    Chain m d a c s w ev := by
    induction ev generalizing s w with
    | nil => exact .done live eq
    | cons e es ih =>
        cases eq
        have budget := enough e List.mem_cons_self
        specialize ih (fun i mem => enough i (List.mem_cons_of_mem _ mem))
        cases e with
        | newTransaction =>
           exact .split live rfl (ih _ _ (unchanged live) (storage w a)
              (h.resettable _ invariant))
        | call q =>
           obtain ⟨r,hit,obs⟩ := h.one w (atHome q.env a) q.fuel q.budget live budget invariant
           exact .call live rfl hit obs (ih _ _ obs.retained
              (obs.commitment live (h.valid.2.2.2.1 _ _)) (h.closed _ _ invariant))

def Replay (m : Image) (d : Model) (c : Config) :=
    ∀ checkpoint a g (ev : List Event), (∀ q ∈ ev, Allowed m.reserve q) →
      let w := (m.target.deposit c checkpoint a g).world
      Chain m d a c (fun _ => 0) w ev

theorem deploys {inv m d c} (h : Stepwise inv m d c) : Replay m d c := by
   intro checkpoint a g ev enough
   obtain ⟨live,p,t⟩ := m.target.installed c checkpoint a g
   refine traces h ev enough _ _ live ?_ h.empty
   funext i
   simp [field,Gate.readSlot,p,t,slotsRead]

def Across (f : Read) (m : Image) :=
   ∃ d, f m.source = some d ∧ d.Protocol ∧
      ∀ c, Fees c → m.target.Creates c ∧ Replay m d c

theorem unlimited {f m} (yes : Preserves f m) : Across f m := by
   obtain ⟨d,front,ok,_⟩ := yes _ (realized 55555)
   refine ⟨d,front,ok,?_⟩
   intro c fees
   obtain ⟨q,r,_,_,_,_,create,behavior,_⟩ := yes c fees
   cases Option.some.inj (front.symm.trans r)
   exact ⟨create,deploys (inv:=fun _ => True)
      ⟨ok,trivial,fun _ _ => trivial,fun _ _ _ => trivial,
       fun _ _ _ _ live enough _ => behavior _ _ _ _ live enough⟩⟩

theorem stored {m} (yes : ExactAfterCreate m) :
    Across Packing.source.read m := by
   obtain ⟨p,_,front,_,valid,_,_,_,all⟩ := yes
   refine ⟨_,front,valid,?_⟩
   intro c fees
   obtain ⟨deploy,step,_⟩ := all c fees
   exact ⟨deploy,deploys (inv:=Clear p.fields)
      ⟨valid,clearEmpty _,fun _ => padded,fun e _ => Packing.invariant p e,step⟩⟩

def Evidence (qs : List Row) : Prop :=
   ∀ q ∈ qs, ∀ b ∈ [q.direct,q.plain.output,q.gas.output,q.size.output],
      Across Packing.source.read (b.image q.src)

theorem boundaries {qs : List Row} (all : Packing.Certified qs) : Evidence qs := by
   intro q inside b mem
   obtain ⟨own,plain,gas,size,_⟩ := all q inside
   simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
   rcases mem with rfl|rfl|rfl|rfl
   · exact unlimited own.2.2.2
   · exact stored plain.1
   · exact stored gas.1
   exact stored size.1

end Timeline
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
namespace Product
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

open Persistent (ready invoke)

/-! A successful native translation may need an invariant of the
declared layout. It must then be established by deployment and
preserved by every call, rollback and transaction boundary. -/
def AdequateImage (m : Image) : Prop :=
   ∃ p, read m.source = some p ∧ Clean p.fields ∧
      source.read m.source = some (Flow.model p) ∧
      m.target.code.length ≤ 24576 ∧ m.target.required < 2^64 ∧ m.reserve.gas < 2^64 ∧
      ∀ c, Fees c →
         m.target.Creates c ∧
         Timeline.Stepwise (Clear p.fields) m (Flow.model p) c ∧
         Timeline.Replay m (Flow.model p) c

theorem layoutReplay {m} (yes : AdequateImage m) : Timeline.Across source.read m := by
  obtain ⟨p,_,_,front,_,_,_,good⟩ := yes
  exact ⟨_,front,(good _ (realized 55555)).2.1.valid,
      fun c k => ⟨(good c k).1,(good c k).2.2⟩⟩

theorem verifiedOne {m : Image} {p : Flow.Contract}
   (orig : read m.source = some p) (law : Preserves source.read m) :
   AdequateImage m := by
   have front : source.read m.source = some (Flow.model p) := by
      simp only [source,Flow.language,Front.read,orig,Option.map_some]
   obtain ⟨d,did,form,count,init,gas,_⟩ := law _ (realized 55555)
   cases Option.some.inj (front.symm.trans did)
   refine ⟨p,orig,(layoutFor orig).1,front,count,init,gas,?_⟩
   intro c fees
   obtain ⟨q,before,_,_,_,_,creates,run,_⟩ := law c fees
   cases Option.some.inj (front.symm.trans before)
   have h : Timeline.Stepwise (Clear p.fields) m (Flow.model p) c :=
      ⟨form,clearEmpty _,fun _ => Timeline.padded,
       fun e _ => Flow.preservedRaw p.fields p.methods e,
       fun _ _ _ _ live enough _ => run _ _ _ _ live enough⟩
   exact ⟨creates,h,Timeline.deploys h⟩

def front (bytes : Bytes) (l : Layout) : Option (Fields × Tree) := do
   let p ← read bytes
   guard (compiler.admissible p)
   guard ((Flow.model p).layout = l)
   return (p.fields,compiler.tree p)

def SameWhenValid (l : Layout) (fs : Fields) (x y : Tree) :=
    ∀ (e : Env) w, e.input.length < 2^256 → Clear fs (field w e.address) →
       x.eval (atEntry l w e) = y.eval (atEntry l w e)

theorem restricted {m : Image} {l fs x y n}
    (src : front m.source l = some (fs,x))
    (dst : nativeTree m l n = some y)
    (equal : SameWhenValid l fs x y) : AdequateImage m := by
   simp only [front,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at src
   obtain ⟨p,parsed,_,ready0,_,order,both⟩ := src
   have ok : compiler.admissible p = true := by
      split at ready0 <;> first | assumption | contradiction
   have layout : (Flow.model p).layout = l := by
      split at order <;> first | assumption | contradiction
   cases both
   subst l
   have readModel : source.read m.source = some (Flow.model p) := by
      simp only [source,Flow.language,Front.read,parsed,Option.map_some]
   obtain ⟨valid,correct⟩ := compiler.proof p ok
   change (Flow.model p).Protocol at valid
   simp only [nativeTree,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at dst
   obtain ⟨_,init,z,path,_,cost,ty⟩ := dst
   cases ty
   have opening : priceSafe m = true := by split at init <;> first | assumption | contradiction
   have enough : z.bound.Fits m.reserve := by
     split at cost
     next budget => exact budget
     contradiction
   simp only [priceSafe,Bool.and_eq_true,decide_eq_true_eq] at opening
   have deploy := opening.1
   simp only [admissibleImage,Bool.and_eq_true,decide_eq_true_eq] at deploy
   refine ⟨p,parsed,(layoutFor parsed).1,readModel,deploy.1.2.2,opening.2.1,opening.2.2,?_⟩
   intro c k
   suffices step : Timeline.Stepwise (Clear p.fields) m (Flow.model p) c from
      ⟨installs k.toSchedule opening.1,step,Timeline.deploys step⟩
   refine ⟨valid,clearEmpty _,fun _ => Timeline.padded,fun e _ => Flow.preservedRaw _ _ e,?_⟩
   intro w e fuel gas has args good
   obtain ⟨len,n0,g0⟩ := args
   obtain ⟨r,h,view,saved,cost⟩ := runsBytes k valid.1 path w e fuel gas
       (Nat.le_trans enough.2 n0) (Nat.le_trans enough.1 g0)
   refine ⟨settled w r,?_,settles has ⟨?_,saved,cost.grow enough⟩⟩
   · rw [invoke,has.1,SolarTV.EVM.State.execute,h]; rfl
   have eq := correct e w len
   dsimp only [Flow.language] at eq
   rw [equal e w len good] at eq
   rw [eq] at view
   exact view

/-! A packed update can be lowered to XOR of a selected difference
rather than clear-plus-insert. The identity holds on dirty words too. -/
theorem blend (m x y : Word) :
   Evm.xor x (Evm.and m (Evm.xor x y)) =
       Evm.or (Evm.and m y) (Evm.and (~~~m) x) := by
   change x ^^^ (m &&& (x ^^^ y)) = (m &&& y) ||| ((~~~m) &&& x)
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   rw [BitVec.getLsbD_or,BitVec.getLsbD_xor,BitVec.getLsbD_and,
       BitVec.getLsbD_and,BitVec.getLsbD_and,BitVec.getLsbD_xor,
       BitVec.getLsbD_not]
   change i < 256 at hi
   simp only [decide_eq_true hi,Bool.true_and]
   cases m.getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem omitByteClean (m k x : Word) (bound : k.toNat < 32)
   (mask : m = lowMask (8*(k.toNat+1))) :
   Evm.and m (Evm.signextend k x) = Evm.and m x := by
   let n : Size := ⟨k.toNat,bound⟩
   have e : Series.w n.val = k := by
      simp only [Series.w,n,BitVec.ofNat_toNat,BitVec.setWidth_eq]
   have form : m = lowMask (bits n) := mask
   rw [← e,sextWidth,form,Evm.and,Evm.and]
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   rw [BitVec.getLsbD_and,BitVec.getLsbD_and,keepMask _ (bitsFit n).1,
       BitVec.getLsbD_signExtend,BitVec.getLsbD_setWidth]
   change i < 256 at hi
   by_cases ok : i < bits n <;> simp [hi,ok]

theorem maskBool (m x : Word) (keep : m &&& 1 = 1) :
   Evm.and m (Evm.iszero x) = Evm.iszero x := by
   rw [zeroTest,flagWord,Evm.and]
   split
   · exact keep
   exact BitVec.and_zero

def remask (op : Binary) (x y : Signal) : Signal :=
   match op,x,y with
   | .band,.literal m,.binary .signextend (.literal k) u =>
       if k.toNat < 32 ∧ m = lowMask (8*(k.toNat+1)) then
         .binary .band x u else .binary op x y
   | .band,.literal m,.unary .isZero _ =>
       if m &&& 1 = 1 then y else .binary op x y
   | .bxor,_,.binary .band (.literal m) (.binary .bxor v u) =>
       if x = v then .binary .bor (.binary .band (.literal m) u)
          (.binary .band (.literal (~~~m)) x)
       else .binary op x y
   | .bor,.binary .band (.literal _) _,.binary .shr .. =>
        .binary .bor y x
   | .bor,.binary .shl ..,.binary .shr .. =>
        .binary .bor y x
   | _,_,_ => .binary op x y

theorem remaskLaw (op : Binary) (x y : Signal) (a : Input) :
   (remask op x y).eval a = op.apply (x.eval a) (y.eval a) := by
  unfold remask
  split
  next m k v =>
     split
     next h => exact (omitByteClean _ _ (v.eval a) h.1 h.2).symm
     rfl
  next m u =>
     split
     next h => exact (maskBool m (u.eval a) h).symm
     rfl
  next m v u =>
     split
     next h => subst v;exact (blend m (x.eval a) (u.eval a)).symm
     rfl
  · exact BitVec.or_comm _ _
  · exact BitVec.or_comm _ _
  rfl

def masked := Path.RewriteBinary.lift ⟨remask,remaskLaw⟩

def reassemble : Rewrite :=
   (((Flow.compacted.thenDo masked).thenDo harvest).thenDo padFree).thenDo
        (Flow.compacted.thenDo masked)

theorem reassembleLaw (a : Input) (t : Tree) : (reassemble.transform t).eval a = t.eval a :=
   reassemble.law _ _

def observed (hs : List Shape) (fs : Fields) (clear : Bool) (t : Tree) :=
    let u := if clear then maskedView fs hs t else (Flow.optimized hs false).change t
    reassemble.transform u

def compare (hs : List Shape) (fs : Fields) (clear : Bool) (x y : Tree) :=
   agrees 240 (observed hs fs clear x) (observed hs fs clear y)

theorem observedLaw {fs : Fields} {e : Env} {w : Journal}
    (size : (Packing.table fs).Valid) (pad : Clear fs (field w e.address))
    (small : e.input.length < 2^256) (hs : List Shape) (clear : Bool) (x : Tree) :
    (observed hs fs clear x).eval (atEntry (Packing.table fs) w e) =
       x.eval (atEntry (Packing.table fs) w e) := by
   rw [observed,reassembleLaw]
   cases clear
   · exact (Flow.optimized hs false).valid _ _ _ small _
   simp only [ite_true,maskedView]
   rw [Rewrite.law,cleans size pad _ (List.Subset.refl _),prefixLaw small,Rewrite.law]

theorem derive {m : Image} {l fs x y n hs clear}
    (src : front m.source l = some (fs,x))
    (dst : nativeTree m l n = some y)
    (yes : compare hs fs clear x y = true) : AdequateImage m := by
   refine restricted src dst ?_
   simp only [front,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at src
   obtain ⟨p,_,_,ready0,_,order,both⟩ := src
   have ok : compiler.admissible p = true := by
      split at ready0 <;> first | assumption | contradiction
   have layout : Packing.table p.fields = l := by
      split at order <;> first | assumption | contradiction
   cases both
   subst l
   have size : (Packing.table p.fields).Valid := (compiler.proof _ ok).1.1
   intro e w small pad
   have eq := compared yes (atEntry (Packing.table p.fields) w e)
   rw [observedLaw size pad small,observedLaw size pad small] at eq
   exact eq

end Product
end Language
end LedgerVM

end
