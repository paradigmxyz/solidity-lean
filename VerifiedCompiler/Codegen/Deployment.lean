import VerifiedCompiler.Codegen.Dispatch

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Exact constructor code for zero through EIP-170-sized runtimes.
    A 2-byte count allows crossing 255 bytes. The quadratic term in the
    memory expansion cost is material above the old one-byte boundary. -/
namespace Deploy
open Boot (asWord words base copied huge enough complete)
def start : List Byte := [0x34,0x60,0x0e,0x57]
def alloc (n : Nat) : List Byte := (address n).bytes ++ [0x80,0x60,0x12,0x5f]
def wrap (n : Nat) : List Byte := start ++ alloc n ++ [0x39,0x5f,0xf3]
def image (code : List Byte) := wrap code.length ++ Gate.fail ++ code

theorem required (n : Nat) : requiredWords [] 0 n = words n := by
  simp [requiredWords,memoryWords,words];omega

theorem blank (n : Nat) (hi : n ≤ 24576) : expand [] 0 n = .ok (base n) := by
  rw [expand,required,ite_eq_right (by unfold words;omega)]
  simp [base]

theorem price (n : Nat) : memoryCharge [] 0 n = memoryCost (words n) := by
  rw [memoryCharge,required,show memoryCost (memoryWords [])=0 by rfl,Nat.sub_zero]

theorem width (n : Nat) : (wrap n).length = 14 := by
  simp [wrap,alloc,start]

theorem addressable (n : Nat) : Align.Aligned (wrap n) := by
  have prefixOk : Align.Aligned start := (Align.byte 0x34 (by decide)).join
    ((Align.one 0x60 [0x0e] (by decide)).join (Align.byte 0x57 (by decide)))
  have a : Align.Aligned (alloc n) := Align.Aligned.join (goodAddress n)
     ((Align.byte 0x80 (by decide)).join
       ((Align.one 0x60 [0x12] (by decide)).join (Align.byte 0x5f (by decide))))
  exact (prefixOk.join a).join ((Align.byte 0x39 (by decide)).join
     ((Align.byte 0x5f (by decide)).join (Align.byte 0xf3 (by decide))))

theorem paid (code : List Byte) : validJump (image code) 14 = true := by
  rw [image,List.append_assoc]
  exact Align.target _ (0x5f::0x5f::0xfd::code) _ (addressable _) (width _).symm

def copyPrice : Opcode := ⟨true,3,3,3,0⟩

variable {cfg : Config} (p : Gate.Prices cfg) (w : Journal) (f : Frame)
    (pre post : List Byte) (g : Nat)
include p

theorem atCopy (n : Word) :
    let fr := place f pre (0x39::post) [0,18,n,n] g
    instruction cfg w fr = decodeHead cfg w fr 0x39 copyPrice := by
  have loc : (pre++(0x39::post))[pre.length]? = some 0x39 := by simp
  have within : ¬pre.length ≥ (pre++(0x39::post)).length := by simp
  have now : cfg.fork.atLeast .amsterdam = false := by rw [p.fork];rfl
  have opcode : available cfg (0x39:Byte).toNat = copyPrice := p.copy
  dsimp only
  rw [onByte]
  simp only [place,within,↓reduceIte,loc,Option.getD_some,opcode]
  rw [splitDecoder]
  simp only [copyPrice,Bool.not_true,Bool.false_eq_true,↓reduceIte,now,Bool.false_and,
    ]
  rfl

def charge (n : Nat) := 3+3*words n+memoryCost (words n)

theorem move (code : List Byte) (enough : code.length ≤ 24576) (fresh : f.memory = [])
    (at18 : readBytes (pre++0x39::post) 18 code.length = code) :
    let n := asWord code.length
    instruction cfg w (place f pre (0x39::post) [0,18,n,n] (g+charge code.length)) =
      .ok (.next w (place {f with memory:=copied code} (pre++[0x39]) post [n] g)) := by
  let n := asWord code.length
  let r := place f pre (0x39::post) [0,18,n,n] (g+charge code.length)
  dsimp only
  rw [atCopy p w f pre post _ n]
  change (withMemory w r (3+3*((n.toNat+31)/32)) 0 n.toNat fun y =>
    next w {y with memory:=writeBytes y.memory 0 (readBytes y.code 18 n.toNat)} [n]) = _
  have val : n.toNat = code.length := Nat.mod_eq_of_lt (by omega)
  rw [val]
  have mc : 3+3*((code.length+31)/32)+memoryCharge r.memory 0 code.length =
      charge code.length := by
    rw [show r.memory=[] from fresh,price]
    rfl
  have ok : expand r.memory 0 code.length = .ok (base code.length) := by
    rw [show r.memory=[] from fresh]; exact blank _ enough
  have gasOk : ¬ r.gas < charge code.length := Nat.not_lt.mpr (Nat.le_add_left _ _)
  simp only [withMemory,mc,gasOk,↓reduceIte,ok,Bind.bind,Except.bind]
  simp only [next,r,place,at18,Nat.add_sub_cancel,List.append_assoc,List.cons_append,List.nil_append,
    List.length_append,List.length_cons,List.length_nil]
  rfl

end Deploy
end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

namespace Deploy
open Boot (asWord words base copied huge enough complete)

section
variable {cfg : Config} (p : Schedule cfg) (w : Journal) (f : Frame)
    (a b : List Byte) (g : Nat)
include p

theorem accept (h : f.environment.value = 0) :
    Path cfg w 3 (place f [] (start++b) [] (g+15)) (place f start b [] g) := by
  have m := Gate.paymentTest p.toPrices w f [] (0x57::b) (g+10) 14 (by decide)
  rw [h, show Gate.front 14 = [0x34,0x60,0x0e] by decide] at m
  have j := Gate.noJump p.toPrices w f [0x34,0x60,0x0e] b g [] 14 (by decide)
  exact m.chain (Path.cons j .nil)

theorem reject (code : List Byte) (h : f.environment.value ≠ 0) :
    Path cfg w 3 (place f [] (image code) [] (g+15))
      (place f (wrap code.length) (Gate.fail++code) [] g) := by
  let rest := alloc code.length++[0x39,0x5f,0xf3]++Gate.fail++code
  have m := Gate.paymentTest p.toPrices w f [] (0x57::rest) (g+10) 14 (by decide)
  rw [show Gate.front 14 = [0x34,0x60,0x0e] by decide] at m
  have valid := paid code
  rw [image,List.append_assoc] at valid
  have v := Gate.takeJump p.toPrices w f [0x34,0x60,0x0e] rest g [] 14 f.environment.value (by decide)
    (wrap code.length) (Gate.fail++code) h rfl rfl valid
  exact m.chain (Path.cons v .nil)

theorem arguments (n : Nat) (hi : n ≤ 24576) :
    Path cfg w 4 (place f a (alloc n ++ b) [] (g+11))
      (place f (a++alloc n) b [0,18,asWord n,asWord n] g) := by
  have one := addressActs p n [] (by omega) (by decide)
  have two := duplicate p.toPlus (asWord n) [] (by decide)
  have three := literalAct p.toBook [asWord n,asWord n] 18 (by simp)
  have four := literalAct p.toBook [18,asWord n,asWord n] 0 (by simp)
  have seq := splitAct (splitAct (splitAct one two) three) four
  rw [show Compact.emit 18 = [0x60,0x12] by decide,
      show Compact.emit 0 = [0x5f] by decide,show pushedPrice 18 = 3 by decide,
      show pushedPrice 0 = 2 by decide] at seq
  simp only [List.append_assoc] at seq
  exact seq w f a b g

end

variable {cfg : Config} (p : Schedule cfg) (w : Journal) (f : Frame)
    (g fuel : Nat)
include p

theorem returnPayload (pre suffix : List Byte) (m : List Byte) (n : Nat)
    (hi : n ≤ 24576) (len : m.length = 32*words n) :
    instruction cfg w (place {f with memory:=m} pre (0xf3::suffix) [0,asWord n] g) =
    .ok (.done ⟨.success,readBytes m 0 n,w,g,0⟩) := by
  exact Gate.giveBack p.toPrices w {f with memory:=m} pre suffix [] g n
    (by dsimp; rw [len]; exact enough n)
    (by dsimp; rw [len];simp)
    (by dsimp; rw [len];unfold words;omega) (by decide) (by omega)

/-- Actual CODECOPY followed by RETURN, with exact input memory and fee. -/
theorem payload (code : List Byte) (hi : code.length ≤ 24576) (empty : f.memory = []) :
    let n := code.length
    run (fuel+3) cfg w
      (place f (start++alloc n) (0x39::0x5f::0xf3::(Gate.fail++code))
        [0,18,asWord n,asWord n] (g+2+charge n)) =
      .ok ⟨.success,code,w,g,3⟩ := by
  let n := code.length
  let addr := start++alloc n
  let r := Gate.fail++code
  have read := inside (wrap n ++ Gate.fail) code []
  rw [show (wrap n ++ Gate.fail).length = 18 by simp [Gate.fail,width],
    List.append_nil] at read
  have moveIt := move p.toPrices w f addr (0x5f::0xf3::r) (g+2) code hi empty read
  have z := zeroStep p.toBook w {f with memory:=copied code} (addr++[0x39])
    (0xf3::r) [asWord n] g (by simp)
  have stop := returnPayload p w f g (addr++[0x39]++[0x5f]) r
    (copied code) n hi (huge code)
  rw [Boot.complete code] at stop
  have walk := Path.cons moveIt (Path.cons z .nil)
  exact walk.continueRun (fuel+1) (run_done fuel stop)

def bill (n : Nat) := 28 + charge n

theorem installed (code : List Byte)
    (hi : code.length ≤ 24576) (empty : f.memory = []) (free : f.environment.value = 0) :
    run (fuel+10) cfg w (place f [] (image code) [] (g+bill code.length)) =
      .ok ⟨.success,code,w,g,10⟩ := by
  let n := code.length
  let r := 0x39::0x5f::0xf3::(Gate.fail++code)
  let c := g+2+charge n
  have entry := accept p w f (alloc n++r) (c+11) free
  have loaded := arguments p w f start r c n hi
  have ran := (entry.chain loaded).continueRun (fuel+3) (payload p w f g fuel code hi empty)
  rw [show c+11+15=g+bill n by unfold c bill charge;omega] at ran
  exact ran

def result (code : List Byte) (w : Journal) (env : World.Environment) (gas : Nat) :=
  if env.value = 0 then Result.mk .success code w (gas-bill code.length) 10
  else Result.mk .reverted [] w (gas-20) 7

theorem runImage (code : List Byte)
    (hi : code.length ≤ 24576) (empty : f.memory = []) (ok : bill code.length ≤ g) (long : 10 ≤ fuel) :
    run fuel cfg w (place f [] (image code) [] g) = .ok (result code w f.environment g) := by
  by_cases e : f.environment.value = 0
  · have safe := ok
    have done := installed p w f (g-bill code.length) (fuel-10) code hi empty e
    rw [Nat.sub_add_cancel safe,Nat.sub_add_cancel long] at done
    rw [result,ite_eq_left e]
    exact done
  · have required : 20 ≤ g := by unfold bill at ok;omega
    have a := reject p w f (g-20+5) code e
    have b := Gate.fails p.toPrices w f (wrap code.length) code (g-20) (fuel-7) [] (by simp) empty
    have ran := a.continueRun (fuel-7+4) b
    rw [show fuel-7+4+3=fuel by omega,show g-20+5+15=g by omega] at ran
    rw [result,ite_eq_right e]
    exact ran

end Deploy
end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! CREATE and CREATE2 return the account named by these actual
    init bytes, with code deposit charged separately from execution. -/
namespace Deploy
open Found
def deposited (cfg : Config) (ck : Journal) (a : Address) (code : List Byte)
    (supplied : Nat) : MessageOutcome :=
  ⟨a.setWidth 256,[],Found.insert (before cfg ck a) a code,supplied-bill code.length-200*code.length,10⟩

def finish (cfg : Config) (ck : Journal) (a : Address) (code : List Byte)
    (v : Word) (supplied : Nat) : MessageOutcome :=
  if v = 0 then deposited cfg ck a code supplied else ⟨0,[],ck,supplied-20,7⟩

def expected (cfg : Config) (w : Journal) (parent : World.Environment)
    (salt : Option Word) (v : Word) (code : List Byte) (supplied : Nat) : MessageOutcome :=
  let cr := creator w parent
  let a := named cr salt (image code)
  let ck := mark w cr a
  if Found.limit cr parent v then ⟨0,[],w,supplied,0⟩ else
    if collision ck a then ⟨0,[],ck,0,0⟩ else finish cfg ck a code v supplied

def fee (n : Nat) := bill n + 200*n

variable {cfg : Config} (p : Schedule cfg)
    (code : List Byte) (hi : code.length ≤ 24576)
    (valid : validDeployedCode cfg.fork code = true) (fuel gas : Nat)
    (long : 10 ≤ fuel) (ok : fee code.length ≤ gas)

include valid ok in
theorem settle (ck : Journal) (a sender : Address)
    (parent : World.Environment) (v : Word) :
    released cfg ck a (result code (entered cfg ck sender a v) (env parent sender a v) gas) =
      finish cfg ck a code v gas := by
  have paid : 200 * code.length ≤ gas-bill code.length := by
    unfold fee at ok
    omega
  by_cases h : v = 0
  · subst v
    rw [noPay,result,ite_eq_left (show (env parent sender a 0).value=0 by rfl)]
    change released cfg ck a ⟨.success,code,before cfg ck a,gas-bill code.length,10⟩ =
      finish _ _ _ code _ _
    simp only [released,valid,paid,decide_true,finish,↓reduceIte]
    rfl
  · rw [result,ite_eq_right (show (env parent sender a v).value≠0 from h),finish,ite_eq_right h]
    rfl

include p hi valid long ok
theorem inside (ck : Journal) (a : Address) (parent : World.Environment)
    (cr : Account) (v : Word) :
    produce (run fuel cfg) cfg parent cr v a (image code) ck gas =
      .ok (finish cfg ck a code v gas) := by
  let src := entered cfg ck cr.address a v
  let child : Frame := {environment:=env parent cr.address a v,code:=[],gas:=0}
  have eval := runImage p src child gas fuel code hi rfl (by unfold fee at ok;omega) long
  change (do
    let r ← run fuel cfg src (Compact.place child [] (image code) [] gas)
    pure (released cfg ck a r)) = _
  rw [eval]
  exact congrArg Except.ok (settle code valid gas ok ck a cr.address parent v)

theorem all (w : Journal) (parent : World.Environment) (salt : Option Word) (v : Word) :
    executeCreation (run fuel cfg) cfg w parent salt v (image code) gas =
      .ok (expected cfg w parent salt v code gas) := by
  rw [factor,expected]
  dsimp only
  split
  · rfl
  split
  · rfl
  exact inside p code hi valid fuel gas long ok _ _ _ _ _

omit p hi valid long ok in
theorem acceptable (t : Routes.Table) (fork : Fork)
    (space : (Routes.runtime t).length ≤ 24576) :
    validDeployedCode fork (Routes.runtime t) = true := by
  have head : (Routes.runtime t)[0]?.getD 0 = 0x5f := rfl
  rw [validDeployedCode,head]
  simp [space]

omit p hi valid long ok in
theorem codePresent (cfg : Config) (ck : Journal) (a : Address) (code : List Byte) (g : Nat) :
    let w := (deposited cfg ck a code g).world
    Persistent.ready w a code ∧ (account w a).storage = [] ∧ (account w a).transient = [] :=
  Persistent.deposit cfg ck a code g

end Deploy
end WordVM

end
