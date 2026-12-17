import VerifiedCompiler.Scalar.Validation

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language

/-! A negative is an executed creation and a concrete conflict for
    every sufficiently funded call of the particular witness. An
    inconclusive search (or any out-of-gas path) supplies no evidence. -/

def Witness.frame (data : Bytes) (ro : Bool) (value : Word) : Env :=
   {Fault.frame data with isStatic:=ro,value}

def Exposed (read : Read) (m : Image) (e : Env) (want got : Observation) (c : Config) :=
    let a := Found.sampleAddress
    let w := (Sealed.entry c m).world
    a ≠ 0 ∧ e.address = a ∧ e.input.length < 2^256 ∧
    executeCreation (run 10 c) c Found.initial Found.root none 0
      m.target.init m.target.required = .ok (Sealed.entry c m) ∧
    Persistent.ready w a m.target.code ∧ field w a = Fault.state0 ∧
    ∃ d, read m.source = some d ∧ d.Protocol ∧
     encode d.layout (d.meaning e Fault.state0) = want ∧
     (∀ n g, m.reserve.steps ≤ n → m.reserve.gas ≤ g →
       ∃ r, Persistent.invoke c n g w e = .ok r ∧ LedgerVM.inspect d.layout a r = some got ∧
          Trim m.reserve g r ∧ Persistent.ready r.world a m.target.code)

def Loss (read : Read) (m : Image) (e : Env) (want got : Observation) :=
  want ≠ got ∧ ∀ c, Fees c → Exposed read m e want got c ∧
    ∀ b, ¬ Sound read c {m with reserve:=b}

theorem visible {l a r b} (h : Describes l a r b) :
    LedgerVM.inspect l a r = some (encode l b) := by
   cases b with
   | failure bs =>
     obtain ⟨s,v⟩ := h
     simp [LedgerVM.inspect,s,v]
   | violation =>
     obtain ⟨s,v⟩ := h
     simp [LedgerVM.inspect,s,v]
   | normal post bytes =>
     obtain ⟨s,v,w⟩ := h
     have eq : l.map (field r.world a) = l.map post := List.map_inj_left.mpr w
     simp [LedgerVM.inspect,s,v,encode,eq]

theorem excluded {read m e x y c} (conflict : x ≠ y) (h : Exposed read m e x y c)
    (b : Budget) : ¬Sound read c {m with reserve:=b} := by
   obtain ⟨_,addr,scope,_,live,clear,p,src,_,pred,runs⟩ := h
   rintro ⟨q,front,_,_,_,_,_,model,_⟩
   change read m.source = some q at front
   cases Option.some.inj (src.symm.trans front)
   let n := max m.reserve.steps b.steps
   let g := max m.reserve.gas b.gas
   have ready : Persistent.ready (Sealed.entry c m).world e.address m.target.code := addr.symm ▸ live
   obtain ⟨r,ran,res,_⟩ := runs n g (Nat.le_max_left _ _) (Nat.le_max_left _ _)
   obtain ⟨t,same,done⟩ :=
      model _ e n g ready ⟨scope,Nat.le_max_right _ _,Nat.le_max_right _ _⟩
   cases (show r = t from by rw [ran] at same;cases same;rfl)
   have inspectRaw := visible done.viewOK
   rw [addr,clear,pred] at inspectRaw
   exact conflict (Option.some.inj (inspectRaw.symm.trans res))

open Persistent (ready invoke)
theorem invariantView {l : Layout} {a : Address} {r : Result} {w : Journal}
   (running : (account r.world a).destroyed = false) :
    LedgerVM.inspect l a (settled w r) = LedgerVM.inspect l a r := by
  have unchanged : field (finalize r.world) a = field r.world a := by
    funext i
    simp only [field,Gate.readSlot,home running]
  cases k : r.stop <;>
    simp only [LedgerVM.inspect,settled,k,reduceCtorEq,ite_false,ite_true,
      unchanged]

theorem fact {c : Config} (fees : Fees c) {read : Read} {d : Model} {m : Image}
    {e : Env} {x y : Observation}
    (addr : e.address = Found.sampleAddress)
    (small : e.input.length < 2^256)
    (dep : admissibleImage m.target = true)
    (src : read m.source = some d) (ok : d.Protocol)
    (before : encode d.layout (d.meaning e Fault.state0) = x)
    {n z} (tr : scanBytes n d.layout m.target.code = some z)
    (bound : z.bound.Fits m.reserve)
    (after : z.tree.eval (atEntry d.layout Found.initial e) = y) :
    Exposed read m e x y c := by
  have create := installs fees.toSchedule dep
  obtain ⟨free,loc,nz,valid⟩ := Found.ready []
  have whereAt : Found.named (Found.creator Found.initial Found.root) none m.target.init =
      Found.sampleAddress := loc
  rw [loc] at nz valid
  have issued := create Found.initial Found.root none 0 m.target.required 10 (Nat.le_refl _) (Nat.le_refl _)
  simp only [Pair.prediction,free,whereAt,valid,Bool.false_eq_true,ite_false,ite_true] at issued
  let w := (Sealed.entry c m).world
  obtain ⟨live,st,tmp⟩ := m.target.installed c Sealed.checkpoint Found.sampleAddress m.target.required
  have clear : field w Found.sampleAddress = Fault.state0 := by
    funext q
    change Gate.readSlot _ Found.sampleAddress q.1 q.2 = 0
    simp only [w,Sealed.entry,Gate.readSlot,st,tmp,ite_self,slotsRead]
    rfl
  refine ⟨nz,addr,small,issued,live,clear,d,src,ok,before,?_⟩
  intro fuel gas nf ng
  obtain ⟨r,hit,seen,saved,b⟩ := runsBytes fees ok.1 tr w e fuel gas
     (Nat.le_trans bound.2 nf) (Nat.le_trans bound.1 ng)
  have same : atEntry d.layout w e = atEntry d.layout Found.initial e :=
     Fault.clearInput (addr.symm ▸ clear)
  rw [same,after,addr] at seen
  rw [addr] at saved
  have active := saved.carried live
  refine ⟨settled w r,?_,(invariantView active.2).trans seen,?_,?_⟩
  · have current : (account w e.address).code = m.target.code := by rw [addr];exact live.1
    change invoke c fuel gas w e = _
    rw [invoke,current,SolarTV.EVM.State.execute,hit];rfl
  · have noGas : r.stop ≠ .outOfGas := by
      intro bad
      simp [LedgerVM.inspect,bad] at seen
    have cost := b.grow bound
    have sameGas : (settled w r).gas = r.gas := by
      unfold settled
      split
      · rfl
      dsimp only
      split
      next cond =>
         simp only [Bool.or_eq_true,decide_eq_true_eq,noGas,or_false] at cond
         exact (cost.fault cond).symm
      rfl
    have stp : (settled w r).stop = r.stop := by unfold settled; split <;> rfl
    have work : (settled w r).work = r.work := by unfold settled; split <;> rfl
    constructor
    · rw [work];exact cost.time
    · rw [sameGas];exact cost.limit
    · rw [stp,sameGas];exact cost.normal
    · rw [stp,sameGas];exact cost.fault
  · unfold settled
    split
    · exact Persistent.finalize active
    exact live

def compareReply (a b : Observation) := a.ok == b.ok && a.bytes == b.bytes

theorem sameReply {a b} : compareReply a b = true ↔ a = b := by
   cases a;cases b
   simp [compareReply]

def conflict (read : Bytes → Option File) (m : Image) (e : Env) (want got : Observation)
    (limit : Nat) : Bool :=
   !compareReply want got && admissibleImage m.target &&
   decide (e.address = Found.sampleAddress ∧ e.input.length < 2^256) &&
   match read m.source with
   | none => false
   | some p =>
      eligible p.layout p.entries &&
      compareReply (encode p.layout (mean p.layout p.entries e Fault.state0)) want &&
      match scanBytes limit p.layout m.target.code with
      | none => false
      | some z => decide (z.bound.gas ≤ m.reserve.gas ∧ z.bound.steps ≤ m.reserve.steps) &&
        compareReply (z.tree.eval (atEntry p.layout Found.initial e)) got

theorem refuted {read m e want got limit}
   (witness : conflict read m e want got limit = true) :
   Loss (language read).read m e want got := by
  unfold conflict at witness
  simp only [Bool.and_eq_true,decide_eq_true_eq] at witness
  obtain ⟨⟨⟨no,dep⟩,addr,size⟩,rest⟩ := witness
  have diff : want ≠ got := by
    intro eq
    rw [sameReply.mpr eq] at no
    contradiction
  refine ⟨diff,?_⟩
  intro c fees
  suffices out : Exposed (language read).read m e want got c from
     ⟨out,excluded diff out⟩
  split at rest
  · contradiction
  next p src =>
     simp only [Bool.and_eq_true,sameReply] at rest
     obtain ⟨⟨valid,left⟩,testRight⟩ := rest
     split at testRight
     · contradiction
     next z trace =>
        simp only [Bool.and_eq_true,decide_eq_true_eq,sameReply] at testRight
        have parsed : (language read).read m.source = some (describe p.layout p.entries) := by
           rw [Front.read];change (read m.source).map _ = _;rw [src];rfl
        exact fact fees addr size dep parsed (interface valid) left trace testRight.1 testRight.2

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

/-! A comparison at the byte boundary. The expected source, both
    complete byte streams and both reserve numbers are external inputs.
    Neither an alternate initializer nor a larger gas number can turn a
    refuted runtime into an accepted translation of that same file. -/

def verifyPinned (parse : Bytes → Option File) (expected sent : Image)
    (fuel steps : Nat) :=
   Sealed.identical expected sent && assess parse sent fuel steps

theorem exactOutput {parse expected sent fuel steps}
    (checked : verifyPinned parse expected sent fuel steps = true) :
    expected = sent ∧ Preserves (language parse).read expected := by
   obtain ⟨same,ok⟩ := (Bool.and_eq_true _ _).mp checked
   cases Sealed.exactBytes.mp same
   exact ⟨rfl,correctOffer ok⟩

theorem disjoint {read m e x y} (bad : Loss read m e x y)
    {other : Image} (source : m.source = other.source) (good : Preserves read other) :
    m.target.code ≠ other.target.code := by
   intro identicalCode
   let c := profile 55555
   obtain ⟨_,addr,scope,_,live,clear,p,src,_,pred,runs⟩ := (bad.2 c (realized _)).1
   obtain ⟨q,front,_,_,_,_,_,model,_⟩ := good c (realized _)
   rw [←source] at front
   cases Option.some.inj (src.symm.trans front)
   let b := other.reserve
   let n := max m.reserve.steps b.steps
   let g := max m.reserve.gas b.gas
   have ready : Persistent.ready (Sealed.entry c m).world e.address other.target.code := by
      rw [addr,←identicalCode];exact live
   obtain ⟨r,ran,res,_⟩ := runs n g (Nat.le_max_left _ _) (Nat.le_max_left _ _)
   obtain ⟨t,same,done⟩ :=
      model _ e n g ready ⟨scope,Nat.le_max_right _ _,Nat.le_max_right _ _⟩
   cases (show r = t from by rw [ran] at same;cases same;rfl)
   have inspectRaw := visible done.viewOK
   rw [addr,clear,pred] at inspectRaw
   exact bad.1 (Option.some.inj (inspectRaw.symm.trans res))

theorem rejectAll {parse m e x y} (bad : Loss (language parse).read m e x y)
    (newInit : Bytes) (budget : Budget) (fuel steps : Nat) :
    assess parse ⟨m.source,⟨newInit,m.target.code⟩,budget⟩ fuel steps = false := by
  cases hit : assess parse ⟨m.source,⟨newInit,m.target.code⟩,budget⟩ fuel steps with
   | false => rfl
   | true => exact False.elim (disjoint bad (other:=⟨m.source,⟨newInit,m.target.code⟩,budget⟩)
         rfl (correctOffer hit) rfl)

def Mitigation (parse : Bytes → Option File) (original repair : Image)
    (e : Env) (before after : Observation) :=
    Loss (language parse).read original e before after ∧
    original.source = repair.source ∧
    original.target.code ≠ repair.target.code ∧
    Preserves (language parse).read repair ∧
    ∀ init bound n j, assess parse ⟨original.source,⟨init,original.target.code⟩,bound⟩ n j = false

theorem resolved {parse m e x y fix} (bad : Loss (language parse).read m e x y)
    (pin : m.source = Image.source fix) (good : Preserves (language parse).read fix) :
    Mitigation parse m fix e x y :=
  ⟨bad,pin,disjoint bad pin good,good,rejectAll bad⟩

theorem coversAll (ty : ScalarType) : ty ∈ shapes := by
   cases ty with
   | addr | bit => simp [shapes]
   | uint n | sint n | bytes n =>
     apply List.mem_append_right
     apply List.mem_flatMap.mpr
     exact ⟨n,by simp,by simp⟩

def firstLabel (m : Image) : Option ScalarType := do
   let p ← fixedWidth m.source
   let [entry] := p.entries | none
   let [ty] := entry.types | none
   return ty

structure Builds where
   plain : Image
   gas : Image
   size : Image

def Agrees (triple : Builds) : Prop :=
   let spec := (language fixedWidth).read
   triple.plain.source = triple.gas.source ∧ triple.plain.source = triple.size.source ∧
   Preserves spec triple.plain ∧ Preserves spec triple.gas ∧ Preserves spec triple.size

def Across (samples : List Builds) :=
   ∀ ty, ∃ triple ∈ samples, firstLabel triple.plain = some ty ∧ Agrees triple

theorem allThree {samples : List Builds}
    (types : samples.map (fun row => firstLabel row.plain) = shapes.map some)
    (ok : ∀ row ∈ samples, Agrees row) :
    Across samples := by
   intro ty
   have hit : some ty ∈ samples.map (fun row => firstLabel row.plain) := by
     rw [types]
     exact List.mem_map.mpr ⟨_,coversAll ty,rfl⟩
   obtain ⟨row,member,label⟩ := List.mem_map.mp hit
   exact ⟨row,member,label,ok row member⟩

end Language
end LedgerVM

end
