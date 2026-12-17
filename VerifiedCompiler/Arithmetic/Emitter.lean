import VerifiedCompiler.Arithmetic.Parse

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Width
open WordVM
open Signal

/-! First-class width operations for the verified emitter. Apply casts
    to pure register payloads and preserve a distinct error channel. -/

def cleaned (t : ScalarType) (x : Signal) : Signal :=
  match t with
  | .uint n => .binary .band (.literal (lowMask (bits n))) x
  | .bytes n => .binary .band x (.literal (upper n))
  | .sint n => .binary .signextend (.literal (Series.w n.val)) x
  | .addr => .binary .band (.literal (lowMask 160)) x
  | .bit => x

theorem narrowedSignal (a : Input) (t : ScalarType) (x : Signal) :
    (cleaned t x).eval a = tidy t (x.eval a) := by
   cases t with
   | uint n => exact clipEval n _
   | addr => exact clipEval 19 _
   | _ => rfl

theorem sarValue (a b : Word) :
    Evm.sar b a = Shift.arith.run a b := by
   rw [Evm.sar,Shift.run]
   cases h : b.ult (256 : Word)
   · have far : ¬ b.toNat < 256 := by
        intro l
        have yes : b.ult 256 = true := BitVec.ult_iff_toNat_lt.mpr l
        rw [h] at yes; contradiction
     rw [ite_eq_right far];cases a.msb <;> rfl
   have lo : b.toNat < 256 := BitVec.ult_iff_toNat_lt.mp h
   rw [ite_eq_left lo,Bool.cond_true,BitVec.sshiftRight_eq']

def compactOne (v : Signal) : One → Signal
  | .cast t => cleaned t v
  | .inv t => cleaned t (.unary .inv v)
  | .boolNot => .unary .isZero v
  | .pack n => .binary .shl (.literal (padding n)) v
  | .unpack n => .binary .shr (.literal (padding n)) v

theorem oneSimple (a : Input) (f : One) (x : Signal) :
   (compactOne x f).eval a = f.run (x.eval a) := by
   cases f with
   | cast => exact narrowedSignal _ _ _
   | inv => exact narrowedSignal _ _ _
   | boolNot => exact Signal.negative a _
   | pack n =>
      change Evm.shl _ _ = _
      rw [One.run,leftBytes,padValue,padding]
      exact shlEquation _ _ (by have := bitsFit n;omega)
   | unpack n =>
      have : (padding n).ult 256 = true := by
          rw [BitVec.ult_iff_toNat_lt,padValue]
          change 256-bits n < 256
          have := bitsFit n;omega
      change Evm.shr (padding n) (x.eval a) = _
      rw [Evm.shr,this,Bool.cond_true,BitVec.ushiftRight_eq'];rfl

def twoInputs (x y : Signal) : Symbols := fun i => if i=0 then x else y

/-- A primitive's input expressions can be bound to two scratch
    registers. No expression-specific branch splitting is required. -/
def primitive (op : TwoOp) (x y : Signal) :=
   (op.expand (.var 0) (.var 1)).lower (twoInputs x y)

theorem primitiveLaw (a : Input) (op : TwoOp) (x y : Signal) :
    (primitive op x y).atCall a = op.run (x.eval a) (y.eval a) := by
    rw [primitive,Term.correct,cleanTwo,Term.eval,Term.eval]
    rfl

def compactShift (u v : Signal) : Shift → Signal
  | .left => .binary .shl v u
  | .logical => .binary .shr v u
  | .arith => .binary .sar v u

theorem shiftedSignal (a : Input) (u v : Signal) (s : Shift) :
    (compactShift u v s).eval a = s.run (u.eval a) (v.eval a) := by
   cases s with
   | left => exact UIntOp.lowered a .shl u v
   | logical => exact UIntOp.lowered a .shr u v
   | arith => exact sarValue _ _

theorem ltInt (u v : Word) : Evm.slt u v = flagWord (u.toInt < v.toInt) := by
   simp only [Evm.slt,flagWord,←BitVec.slt_iff_toInt_lt]
   cases u.slt v <;> rfl

def compactOrder (u v : Signal) (eq : Bool) :=
   if eq then no (.binary .slt v u) else Signal.binary .slt u v

theorem orderedSignal (a : Input) (x y : Signal) (eq : Bool) :
    (compactOrder x y eq).eval a =
      flagWord (if eq then (x.eval a).toInt ≤ (y.eval a).toInt else
                          (x.eval a).toInt < (y.eval a).toInt) := by
  cases eq
  · exact ltInt _ _
  rw [compactOrder,ite_eq_left rfl,negative]
  change flagWord (Evm.slt _ _ = 0) = _
  rw [ltInt]
  apply flagCongr
  simp only [ite_true,flagWord]
  split
  · exact iff_of_false (by decide) (by omega)
  exact iff_of_true rfl (by omega)

structure Kit where
   step : TwoOp → Signal → Signal → Checked
   exactStep : ∀ (a : Input) (op : TwoOp) (x y : Signal),
      (step op x y).atCall a = op.run (x.eval a) (y.eval a)

def simpleStep (op : TwoOp) (x y : Signal) : Checked :=
   match op with
   | .shift t k => Checked.pureVal (cleaned t (compactShift x y k))
   | .ordered eq => Checked.pureVal (compactOrder x y eq)
   | _ => primitive op x y

theorem simpleOK (a : Input) (op : TwoOp) (x y : Signal) :
    (simpleStep op x y).atCall a = op.run (x.eval a) (y.eval a) := by
   cases op <;> try exact primitiveLaw a _ _ _
   · rw [simpleStep,Checked.pureLaw,narrowedSignal,shiftedSignal];rfl
   · rw [simpleStep,Checked.pureLaw,orderedSignal];rfl

def simpleKit : Kit := ⟨simpleStep,simpleOK⟩
end Width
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
namespace Width
open WordVM FromSource

/-! Keep an arithmetic primitive together, not as one decision-tree
    fork per sign or validity subtest. Only actual branches in the
    expression language duplicate the caller's continuation. -/

def emitExpr (kit : Kit) (s : Symbols) : Expr → (Signal → Tree) → Tree
   | .ref k,done => done (s k)
   | .lit v,done => done (.literal v)
   | .unary f e,done => emitExpr kit s e fun v => done (compactOne v f)
   | .binary f l r,done => emitExpr kit s l fun x =>
       emitExpr kit s r fun y => FromSource.checked (kit.step f x y) done
   | .test c y n,done => emitExpr kit s c fun x =>
       choose x (emitExpr kit s y done) (emitExpr kit s n done)

theorem mapUse (w : Scalar) (f : Word → Word) (j : Word → Observation) :
   applyVal j (w.map f) = applyVal (fun z => j (f z)) w := by cases w <;> rfl

theorem emitExprLaw (kit : Kit) (a : Input) (s : Symbols) (e : Expr) {k j}
    (ok : Rel a k j) :
    (emitExpr kit s e k).eval a = applyVal j (e.run (instantiate a s)) := by
   induction e generalizing k j with
   | ref => exact ok _
   | lit => exact ok _
   | unary f x ih =>
      rw [emitExpr,Expr.run,mapUse]
      apply ih; intro v
      rw [ok,oneSimple]
   | binary f x y ix iy =>
      rw [emitExpr,Expr.run,lift2,concat]
      apply ix;intro u;dsimp only
      rw [concat]
      apply iy;intro v
      rw [afterCheck _ _ ok,kit.exactStep]
   | test c y n ic iy ie =>
      rw [emitExpr,Expr.run,concat]
      apply ic; intro v; dsimp only
      rw [branch,iy ok,ie ok];split <;> rfl

def emitVector (kit : Kit) (s : Symbols) : List Expr → (Stack → Tree) → Tree
   | [],k => k []
   | e::es,k => emitExpr kit s e (fun v => emitVector kit s es (fun vs => k (v::vs)))

theorem emitVectorLaw (kit : Kit) (a : Input) (s : Symbols) (es : List Expr)
   {k : Stack → Tree} {j : List Word → Observation}
   (ok : ∀ xs, (k xs).eval a = j (xs.map (Signal.eval a))) :
    (emitVector kit s es k).eval a = results j (columns (instantiate a s) es) := by
   induction es generalizing k j with
   | nil => exact ok []
   | cons e es ih =>
      rw [emitVector,columns,cons]
      apply emitExprLaw
      intro x; dsimp only
      apply ih;intro xs;exact ok _

abbrev Handler := Symbols → Registers → Tree

def give (kit : Kit) (l : Layout) (es : List Expr) : Handler := fun s p =>
    emitVector kit s es (fun vs => .halt (onExit l p (.give vs)))

def Respects (a : Input) (l : Layout) (k : Handler) (j : LedgerVM.Source.Proceed) :=
   ∀ s p w, (∀ i ∈ l, view a p i = w i) →
     (k s p).eval a = encode l (j (instantiate a s) w)

theorem output (kit : Kit) (a : Input) (l : Layout) (es : List Expr) :
    Respects a l (give kit l es) (fun s w => LedgerVM.Source.reply w (columns s es)) := by
   intro s p w chk
   have all (r : Reply) : encode l (LedgerVM.Source.reply w r) =
      results (fun xs => encode l (.normal (view a p) (flatten xs))) r := by
      cases r <;> simp only [LedgerVM.Source.reply,encode,List.map_inj_left.mpr chk,results]
   rw [give,all]
   apply emitVectorLaw
   intro xs; exact packExit l p (.give xs) a
def emitBlock (kit : Kit) (l : Layout) (n : Nat) : Block → Handler → Handler
  | .skip,k => k
  | .give es,_ => give kit l es
  | .seq x y,k => emitBlock kit l n x (emitBlock kit l n y k)
  | .put i e,k => fun s p =>
      emitExpr kit s e fun v =>
      match LedgerVM.Source.locate l n i with
      | none => k (record s i v) p
      | some key => .ask frozen fault (k (record s i v) (put p key v))
  | .check e,k => fun s p =>
      emitExpr kit s e fun b => choose b (k s p) (.halt (.panic (.literal 1)))
  | .branch c t f,k => fun s p =>
      emitExpr kit s c fun b => choose b (emitBlock kit l n t k s p) (emitBlock kit l n f k s p)

theorem emitLaw (kit : Kit) (a : Input) (l : Layout) (n : Nat) (ro : Bool)
    (stat : frozen.eval a = if ro then 1 else 0)
    (body : Block) {k j} (ok : Respects a l k j) :
    Respects a l (emitBlock kit l n body k) (body.run ⟨l,n,ro⟩ j) := by
   induction body generalizing k j with
   | skip => exact ok
   | give es => exact output kit a l es
   | seq x y ix iy => exact ix (iy ok)
   | check e =>
      intro s p w agree
      rw [emitBlock,Block.run,Symbolic.takeValue]
      apply emitExprLaw
      intro v;dsimp only
      rw [branch,ok s p w agree]
      split <;> rfl
   | branch c t f it ie =>
      intro s p w agree
      rw [emitBlock,Block.run,Symbolic.takeValue]
      apply emitExprLaw
      intro v;dsimp only
      rw [branch,it ok s p w agree,ie ok s p w agree]
      split <;> rfl
   | put i e =>
      intro s p w agree
      rw [emitBlock,Block.run,Symbolic.takeValue]
      apply emitExprLaw
      intro v; simp only [LedgerVM.Source.assign]
      cases loc : LedgerVM.Source.locate l n i with
      | none => simp only [ok _ _ _ agree,insert]
      | some key =>
         have new : ∀ i ∈ l, view a (put p key v) i = put w key (v.eval a) i := by
            rw [saving];intro u h;unfold put;split
            · rfl
            exact agree _ h
         simp only [Tree.eval,stat,ok _ _ _ new,insert]
         cases ro <;> rfl

def entry (kit : Kit) (l : Layout) (p : Method) :=
    emitBlock kit l p.args.length p.body (give kit l (p.returns.map Expr.ref))
        (Symbolic.seed l p.args.length) (LedgerVM.initial l)

theorem executed {l : Layout} (ok : l.Valid) (kit : Kit) (p : Method)
    (fit : p.args.length ≤ bottom) (w : Journal) (e : Env) :
    (entry kit l p).eval (atEntry l w e) =
      encode l (p.action l e.isStatic (Tape.args e.input) (field w e.address)) := by
   rw [entry,emitLaw kit _ _ _ _ (frameMode l w e) p.body (output kit _ _ _)
         _ _ (field w e.address) (fun _ h => first ok h _ _),Symbolic.seeded ok p.args.length fit]
   rfl
end Width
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
namespace Width
open WordVM FromSource

def route (kit : Kit) (l : Layout) (paid : Bool) (p : Method) : Tree :=
   if paid && !p.payable then rejectCall else
     let t := gates (entry kit l p) 0 p.args
     if p.args.length == 0 && Select.low p.label.key != 0 then t
     else .ask (.binary .lt width (.literal (Series.w p.core.decl.lower.handler.minBytes))) rejectCall t

def branchTable (kit : Kit) (l : Layout) (paid : Bool) : List Method → Tree
  | [] => rejectCall
  | p::ps =>
    .ask (.binary .eq (.literal p.label.key) headKey) (route kit l paid p)
         (branchTable kit l paid ps)

def router (kit : Kit) (c : Contract) :=
   contractTests (.ask coin
      (if c.methods.any Method.payable then branchTable kit c.layout true c.methods else rejectCall)
      (branchTable kit c.layout false c.methods))

theorem sameRoute (kit : Kit) {l : Layout} (ok : l.Valid) (paid : Bool) (p : Method)
    (sized : p.core.sized = true) (w : Journal) (e : Env) :
    (route kit l paid p).eval (atEntry l w e) =
      (compactRoute l paid p.core).eval (atEntry l w e) := by
   have fit : p.args.length ≤ bottom := (of_decide_eq_true sized).2
   have em : (entry kit l p).eval (atEntry l w e) =
       (Symbolic.method l p.core.decl).eval (atEntry l w e) := by
      rw [executed ok kit _ fit,Symbolic.body ok p.core.decl fit]
      have rel : LedgerVM.Source.method l p.core.decl = p.action l := congrArg Port.body (ports l p)
      rw [rel]
   have gate : (gates (entry kit l p) 0 p.args).eval (atEntry l w e) =
        (gates (Symbolic.method l p.core.decl) 0 p.args).eval (atEntry l w e) := by
        rw [screened _ _ _ _ _ _ (by omega),screened _ _ _ _ _ _ (by omega),em]
   unfold route compactRoute
   change (if paid && !p.payable then rejectCall else
       if p.args.length == 0 && Select.low p.label.key != 0 then gates (entry kit l p) 0 p.args
       else Tree.ask (.binary .lt width (.literal (Series.w p.core.decl.lower.handler.minBytes))) rejectCall
         (gates (entry kit l p) 0 p.args)).eval _ =
       (if paid && !p.payable then rejectCall else
       if p.args.length == 0 && Select.low p.label.key != 0 then gates (Symbolic.method l p.core.decl) 0 p.args
       else Tree.ask (.binary .lt width (.literal (Series.w p.core.decl.lower.handler.minBytes))) rejectCall
         (gates (Symbolic.method l p.core.decl) 0 p.args)).eval _
   cases h : paid && !p.payable
   · simp only [Bool.false_eq_true,ite_false]
     split
     · exact gate
     rw [Tree.eval,Tree.eval,gate]
   rfl

theorem sameTable (kit : Kit) {l : Layout} (ok : l.Valid) (paid : Bool) (ps : List Method)
    (sized : (ps.map Method.core).all Entry.sized = true) (w : Journal) (e : Env) :
    (branchTable kit l paid ps).eval (atEntry l w e) =
       (compactTable l paid (ps.map Method.core)).eval (atEntry l w e) := by
   induction ps with
   | nil => rfl
   | cons p ps ih =>
      obtain ⟨valid,tail⟩ := (Bool.and_eq_true _ _).mp sized
      rw [branchTable,List.map_cons,compactTable,Tree.eval,Tree.eval,sameRoute kit ok paid p valid,ih tail]
      rfl

theorem routed (kit : Kit) (p : Contract)
    (good : eligible p.layout (p.methods.map Method.core) = true)
    (w : Journal) (e : Env) :
   (router kit p).eval (atEntry p.layout w e) =
      (plan p.core).eval (atEntry p.layout w e) := by
   have valid : p.layout.Valid := (interface good).1
   have all : (p.methods.map Method.core).all Entry.sized = true :=
     ((Bool.and_eq_true _ _).mp good).2
   rw [router,plan,reduced,reduced,Contract.core,compactDispatch,Tree.eval,Tree.eval]
   simp only [List.any_map,Function.comp_def,show (fun p : Method => p.core.payable) = Method.payable from rfl]
   split
   · exact sameTable kit valid _ _ all w e
   split
   · exact sameTable kit valid _ _ all w e
   rfl

def foldProgram (kit : Kit) : Program → Tree
   | .typed c => router kit c
   | .base p => plan p

def fused (kit : Kit) (parse : Parser) : Circuit (source parse) where
   tree := foldProgram kit
   admissible p := eligible p.core.layout p.core.entries
   proof p ok := by
      obtain ⟨prot,sem⟩ := (build parse).proof p ok
      refine ⟨prot,?_⟩
      intro e w size
      have old := sem e w size
      simp only [build,source] at old ⊢
      cases p with
      | base => exact old
      | typed c =>
          rw [foldProgram]
          change (router kit c).eval (atEntry c.layout w e) = _
          rw [routed kit c ok]
          exact old

def direct := fused simpleKit file
def assembled := Language.compile direct

theorem optimizes (kit : Kit) (parse : Parser) : Guarantee (fused kit parse) :=
    every _

theorem hasCompiler : Guarantee direct := optimizes simpleKit file
end Width
end Language
end LedgerVM

end
