import VerifiedCompiler.EVM.Creation

set_option Elab.async false

section

namespace Boot
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 15000
set_option maxHeartbeats 1700000

variable {cfg : Config} (p : Gate.Prices cfg) (w : Journal) (f : Frame)
    (a b : List Byte) (g : Nat)
include p

theorem accept (h : f.environment.value = 0) :
    Path cfg w 3 (place f [] (start++b) [] (g+15)) (place f start b [] g) := by
  have m := Gate.paymentTest p w f [] (0x57::b) (g+10) 13 (by decide)
  rw [h, show Gate.front 13 = [0x34,0x60,0x0d] by decide] at m
  have j := Gate.noJump p w f [0x34,0x60,0x0d] b g [] 13 (by decide)
  exact m.chain (Path.cons j .nil)

theorem reject (code : List Byte) (h : f.environment.value ≠ 0) :
    Path cfg w 3 (place f [] (image code) [] (g+15))
      (place f (wrap code.length) (Gate.fail++code) [] g) := by
  let rest := alloc code.length++[0x39,0x5f,0xf3]++Gate.fail++code
  have m := Gate.paymentTest p w f [] (0x57::rest) (g+10) 13 (by decide)
  rw [show Gate.front 13 = [0x34,0x60,0x0d] by decide] at m
  have valid := paid code
  rw [image,List.append_assoc] at valid
  have v := Gate.takeJump p w f [0x34,0x60,0x0d] rest g [] 13 f.environment.value (by decide)
    (wrap code.length) (Gate.fail++code) h rfl rfl valid
  exact m.chain (Path.cons v .nil)

theorem arguments (n : Nat) (lo : 1 ≤ n) (hi : n < 256) :
    Path cfg w 4 (place f a (alloc n ++ b) [] (g+11))
      (place f (a++alloc n) b [0,17,asWord n,asWord n] g) := by
  have one := literalAct p.toBook [] (asWord n) (by decide)
  have two := duplicate p.toPlus (asWord n) [] (by decide)
  have three := literalAct p.toBook [asWord n,asWord n] 17 (by simp)
  have four := literalAct p.toBook [17,asWord n,asWord n] 0 (by simp)
  have seq := splitAct (splitAct (splitAct one two) three) four
  rw [smallPush n lo hi,show Compact.emit 17 = [0x60,0x11] by decide,
      show Compact.emit 0 = [0x5f] by decide, pushedPrice,ite_eq_right (pos n lo hi),
      show pushedPrice 17 = 3 by decide, show pushedPrice 0 = 2 by decide] at seq
  exact seq w f a b g

end Boot

end

section

namespace Boot
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 15000
set_option maxHeartbeats 1900000

variable {cfg : Config} (p : Gate.Prices cfg) (w : Journal) (f : Frame)
    (g fuel : Nat)
include p

theorem returnPayload (pre suffix : List Byte) (m : List Byte) (n : Nat)
    (hi : n < 256) (len : m.length = 32*words n) :
    instruction cfg w (place {f with memory:=m} pre (0xf3::suffix) [0,asWord n] g) =
    .ok (.done ⟨.success,readBytes m 0 n,w,g,0⟩) := by
  exact Gate.giveBack p w {f with memory:=m} pre suffix [] g n
    (by dsimp; rw [len]; exact enough n)
    (by dsimp; rw [len];simp)
    (by dsimp; rw [len];unfold words;omega) (by decide) (by omega)

/-- Actual CODECOPY followed by RETURN, with exact input memory and fee. -/
theorem payload (code : List Byte) (hi : code.length < 256) (empty : f.memory = []) :
    let n := code.length
    run (fuel+3) cfg w
      (place f (start++alloc n) (0x39::0x5f::0xf3::(Gate.fail++code))
        [0,17,asWord n,asWord n] (g+2+charge n)) =
      .ok ⟨.success,code,w,g,3⟩ := by
  let n := code.length
  let addr := start++alloc n
  let r := Gate.fail++code
  have read := past (wrap n++Gate.fail) code
  have moveIt := move p w f addr (0x5f::0xf3::r) (g+2) code hi empty read
  have z := zeroStep p.toBook w {f with memory:=copied code} (addr++[0x39])
    (0xf3::r) [asWord n] g (by simp)
  have stop := returnPayload p w f g (addr++[0x39]++[0x5f]) r
    (copied code) n hi (huge code)
  rw [complete code] at stop
  have walk := Path.cons moveIt (Path.cons z .nil)
  exact walk.continueRun (fuel+1) (run_done fuel stop)

def bill (n : Nat) := 31 + 6*words n

theorem installed (code : List Byte) (lo : 1 ≤ code.length)
    (hi : code.length < 256) (empty : f.memory = []) (free : f.environment.value = 0) :
    run (fuel+10) cfg w (place f [] (image code) [] (g+bill code.length)) =
      .ok ⟨.success,code,w,g,10⟩ := by
  let n := code.length
  let r := 0x39::0x5f::0xf3::(Gate.fail++code)
  let c := g+2+charge n
  have entry := accept p w f (alloc n++r) (c+11) free
  have loaded := arguments p w f start r c n lo hi
  have ran := (entry.chain loaded).continueRun (fuel+3) (payload p w f g fuel code hi empty)
  rw [show c+11+15=g+bill n by unfold c bill charge;omega] at ran
  exact ran

def result (code : List Byte) (w : Journal) (env : World.Environment) (gas : Nat) :=
  if env.value = 0 then Result.mk .success code w (gas-bill code.length) 10
  else Result.mk .reverted [] w (gas-20) 7

theorem runImage (code : List Byte) (lo : 1 ≤ code.length)
    (hi : code.length < 256) (empty : f.memory = []) (ok : 79 ≤ g) (long : 10 ≤ fuel) :
    run fuel cfg w (place f [] (image code) [] g) = .ok (result code w f.environment g) := by
  by_cases e : f.environment.value = 0
  · have safe : bill code.length ≤ g := by unfold bill words;omega
    have done := installed p w f (g-bill code.length) (fuel-10) code lo hi empty e
    rw [Nat.sub_add_cancel safe,Nat.sub_add_cancel long] at done
    rw [result,ite_eq_left e]
    exact done
  · have a := reject p w f (g-20+5) code e
    have b := Gate.fails p w f (wrap code.length) code (g-20) (fuel-7) [] (by simp) empty
    have ran := a.continueRun (fuel-7+4) b
    rw [show fuel-7+4+3=fuel by omega,show g-20+5+15=g by omega] at ran
    rw [result,ite_eq_right e]
    exact ran

end Boot

end

section

namespace Found
open SolarTV SolarTV.EVM.State EvmRules
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

def creator (w : Journal) (env : World.Environment) : Account := account w env.address

def named (cr : Account) (salt : Option Word) (init : List Byte) : Address :=
  match salt with
  | none => createAddress cr.address cr.nonce
  | some s => create2Address cr.address s init

def mark (w : Journal) (cr : Account) (a : Address) : Journal :=
  warmAddress (putAccount w {cr with nonce := cr.nonce+1}) a

def created (cfg : Config) (ck : Journal) (a : Address) : Account :=
  {(account ck a) with
    nonce := if cfg.fork.atLeast .spuriousDragon then 1 else 0
    code := []
    storage := []
    transient := []
    created := true
    destroyed := false}

def before (cfg : Config) (ck : Journal) (a : Address) : Journal :=
  let fresh := created cfg ck a
  let q := putAccount ck fresh
  {q with original := fresh::q.original.filter (fun acc => acc.address != a)}

def entered (cfg : Config) (ck : Journal) (sender a : Address) (v : Word) : Journal :=
  let q := before cfg ck a
  (transfer q sender a v).getD q

def env (parent : World.Environment) (sender a : Address) (v : Word) : World.Environment :=
  {parent with address:=a,codeAddress:=a,caller:=sender,value:=v,input:=[],depth:=parent.depth+1}

def insert (q : Journal) (a : Address) (bytes : List Byte) : Journal :=
  putAccount q {(account q a) with code := bytes}

def released (cfg : Config) (ck : Journal) (a : Address) (r : Result) : MessageOutcome :=
  let deposit := 200*r.data.length
  let success := r.stop == .success && validDeployedCode cfg.fork r.data && deposit ≤ r.gas
  ⟨if success then a.setWidth 256 else 0,
    if r.stop = .reverted then r.data else [],
    if success then insert r.world a r.data else ck,
    if success then r.gas-deposit else if r.stop = .reverted then r.gas else 0,r.work⟩

def limit (cr : Account) (parent : World.Environment) (v : Word) : Bool :=
   parent.depth ≥ 1024 || cr.balance.ult v || cr.nonce ≥ 2^64-1

def produce (executor : ChildExecutor) (cfg : Config) (parent : World.Environment) (cr : Account)
    (v : Word) (a : Address) (init : List Byte) (ck : Journal) (supplied : Nat) :
    Except String MessageOutcome := do
  let r ← executor (entered cfg ck cr.address a v)
    {environment:=env parent cr.address a v,code:=init,gas:=supplied}
  return released cfg ck a r

/-- Only a definitional cut in the genuine child-message semantics. -/
theorem factor (executor : ChildExecutor) (cfg : Config) (w : Journal)
    (parent : World.Environment) (salt : Option Word) (v : Word) (init : List Byte) (supplied : Nat) :
    executeCreation executor cfg w parent salt v init supplied =
      let cr := creator w parent
      let a := named cr salt init
      let ck := mark w cr a
      if limit cr parent v then .ok ⟨0,[],w,supplied,0⟩ else
        if collision ck a then .ok ⟨0,[],ck,0,0⟩ else
          produce executor cfg parent cr v a init ck supplied := by rfl

theorem lookup (w : Journal) (a : Account) : account (putAccount w a) a.address = a := by
  simp [putAccount,account]

theorem retrieve (w : Journal) (a : Address) (code : List Byte) :
    account (insert w a code) a = {(account w a) with code:=code} := by
  have k := lookup w {(account w a) with code:=code}
  change account _ (account w a).address = _ at k
  rw [RewriteM.lookupSelf] at k
  exact k

theorem noPay (cfg : Config) (ck : Journal) (sender a : Address) :
    entered cfg ck sender a 0 = before cfg ck a := by
  simp [entered,transfer]
  split <;> rfl

theorem reset (cfg : Config) (ck : Journal) (a : Address) :
    account (before cfg ck a) a = created cfg ck a := by
  have k := lookup ck (created cfg ck a)
  have addr : (created cfg ck a).address = a := RewriteM.lookupSelf ck a
  rw [addr] at k
  exact k

end Found

end

section

namespace Found
open SolarTV SolarTV.EVM.State EvmRules
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000

def installed (cfg : Config) (ck : Journal) (a : Address) (code : List Byte)
    (supplied : Nat) : MessageOutcome :=
  ⟨a.setWidth 256,[],insert (before cfg ck a) a code,supplied-Boot.bill code.length-200*code.length,10⟩

def finish (cfg : Config) (ck : Journal) (a : Address) (code : List Byte)
    (v : Word) (supplied : Nat) : MessageOutcome :=
  if v = 0 then installed cfg ck a code supplied else ⟨0,[],ck,supplied-20,7⟩

def expected (cfg : Config) (w : Journal) (parent : World.Environment)
    (salt : Option Word) (v : Word) (code : List Byte) (supplied : Nat) : MessageOutcome :=
  let cr := creator w parent
  let a := named cr salt (Boot.image code)
  let ck := mark w cr a
  if limit cr parent v then ⟨0,[],w,supplied,0⟩ else
    if collision ck a then ⟨0,[],ck,0,0⟩ else finish cfg ck a code v supplied

end Found

end
