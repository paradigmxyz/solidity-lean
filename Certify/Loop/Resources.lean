import Certify.Loop.ResourcesCore
import Certify.Loop.ResourcesSearch
import Certify.Loop.LoopFuel
import Certify.Stages.Infer
import Certify.Stages.AsmCert
import Verify.Gas.FixedFuel.Measured
import Verify.Gas.FixedFuel.MeasuredDec
import Verify.ShapeGeneric
import W1Proofs.Tactic
import SolarTV.Composition

/-!
# `certify_loop_resources`: the fixed-fuel premises of a runtime loop

The command form of solar's `loop_resources.py` module (`Loop/<fn>/Resources` or `LoopResources`).
From the final EVM IR stage and the runtime bytecode (constants in the environment, evaluated in
the interpreter), the loop's numbers (a `loop_fuel` document: header, body `B`, exit `X`, entry
`E` and the gas parts) and the call's selector and argument count, it

* runs the block-fact search (`Certify.Loop.Search.search`): the block facts of the final EVM IR
  and the three proof paths of `Measured.loops_of`, for the first loop shape that closes;
* infers the loop checker's certificate (`Certify.Stages.infer`), or reads it from an `asm_cert`
  document, bound to the stage and bytecode of the program in its export (`(gen := G)`,
  `Certify.Stages.exportAsmTarget`, `AsmCertJ.toDocFor`) as the stage parts bind one;
* adds to the namespace the declarations the generator wrote as text, with the same names and
  statements: `code`, `cert`, `maxs`, `check_ok`, `Kmax`, `verdict`, `fit`, `Valid`, `inhabited`,
  `record`, the block facts, `loops`, `premises`, `total` and `resources_evmir`.

Every theorem is checked by the kernel as the generated text was; a declaration that does not
check refuses with `{"ok":false,"step":"resources","reason":"<decl>: ..."}`, and a search that
finds no shape refuses with the generator's reason. The module states a limit that is one call
argument, one ABI argument and the measures `dec` and `down`; other shapes and limits the search
finds refuse with "not ported: …".

`certify_fixed_fuel_verdict` evaluates `Verify.Gas.FixedFuel.verdictOf` on a legacy obligation and
refuses with fixed_fuel.py's reason when it is out of gas.
-/

namespace Certify.Loop.Resources

open Lean Elab Command
open Certify.Loop Certify.Loop.Search

set_option hygiene false

def num (n : Nat) : Term := Syntax.mkNumLit (toString n)

/-- A literal as the generator writes it (hexadecimal from `2 ^ 16`). -/
def litT (n : Nat) : Term := Syntax.mkNumLit (litText n)

def boolT (b : Bool) : MacroM Term := if b then `(true) else `(false)

def optBoolT : Option Bool → MacroM Term
  | none => `(none)
  | some b => do `(some $(← boolT b))

def listT (xs : Array Term) : MacroM Term := `([$xs,*])

def natList (xs : List Nat) : MacroM Term := listT (xs.toArray.map num)

def ident (s : String) : Ident := mkIdent (Name.mkSimple s)

/-! ## Words, hypotheses and facts as terms -/

partial def swT : SW → MacroM Term
  | .lit n => pure (litT n)
  | .var x => pure (ident x)
  | .op f args => do
    let fn := mkIdent (`EvmRules.Evm ++ Name.mkSimple f)
    let as ← args.toArray.mapM fun a => do
      let t ← swT a
      if a.isAtom then pure t else `(($t))
    pure ⟨Syntax.mkApp fn as⟩
  | .cdw a => do `(calldataWord call $(← swT a))
  | .sload st k => do
    let kt ← swT k
    if st == Search.initial then `((State.initial call).storage $kt)
    else pure ⟨Syntax.mkApp (mkIdent (Name.mkStr (Name.mkSimple st) "storage")) #[kt]⟩
  | .cv => `(BitVec.ofNat 256 call.callvalue)
  | .cds => `(BitVec.ofNat 256 call.calldata.size)

def baseT (b : Base) : MacroM Term := do
  let l ← swT b.lhs
  let r ← swT b.rhs
  if b.rel == "lt" then `($l < $r) else `($l = $r)

def hypT (h : Hyp) : MacroM Term := do
  let p ← baseT h.base
  if h.neg then `(¬$p) else pure p

/-- The tactic of a block fact that reads storage after writing it (Measured's `sym_exec_st`
after resolving the reads once before any split). -/
def storeReadsTac : MacroM (TSyntax `tactic) :=
  `(tactic| (
    obtain ⟨cd, hcd⟩ : ∃ cd, cd = calldataWord call := ⟨_, rfl⟩
    sym_norm
    try simp (config := { decide := true }) only
      [Verify.Gas.FixedFuel.Measured.update_apply, ite_true, ite_false] at *
    all_goals sym_exec_st))

/-- The statement and proof of one block fact. -/
def factCmd (prog : Ident) (f : Fact) : MacroM Command := do
  let name := ident f.name
  let vs : Array Ident := (Array.range f.nvars).map fun i => ident s!"v{i}"
  let mut bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) :=
    #[← `(bracketedBinder| {o : Oracle}), ← `(bracketedBinder| {call : Call})]
  if f.nvars > 0 then bs := bs.push (← `(bracketedBinder| {$vs* : EvmRules.Word}))
  bs := bs.push (← `(bracketedBinder| {s : State}))
  let mut i := 0
  for h in f.hyps do
    bs := bs.push (← `(bracketedBinder| ($(ident s!"h{i}") : $(← hypT h))))
    i := i + 1
  let blk := num f.block
  let entry ← f.entry.toArray.mapM swT
  match f.stop with
  | .goto nb st =>
    let st ← st.toArray.mapM swT
    if f.storeReads then
      `(command| theorem $name $bs* :
          ∃ s', EVM.Program.block o call $prog ($blk, [$entry,*], s) =
            some (.inr ($(num nb), [$st,*], s')) := ⟨_, by $(← storeReadsTac):tactic⟩)
    else
      `(command| theorem $name $bs* :
          ∃ s', EVM.Program.block o call $prog ($blk, [$entry,*], s) =
            some (.inr ($(num nb), [$st,*], s')) := ⟨_, by sym_exec⟩)
  | .halt =>
    if f.storeReads then
      `(command| theorem $name $bs* :
          halts (EVM.Program.block o call $prog ($blk, [$entry,*], s)) = true := by
        $(← storeReadsTac):tactic)
    else
      `(command| theorem $name $bs* :
          halts (EVM.Program.block o call $prog ($blk, [$entry,*], s)) = true := by
        sym_exec)

/-! ## Proof paths as terms -/

def hpT : HP → MacroM Term
  | .name x => pure (ident x)
  | .decided xs => do
    let ids ← xs.toArray.mapM fun x => `(Lean.Parser.Tactic.simpLemma| $(ident x):ident)
    `((by simp only [$ids,*]; decide))

def appT (a : App) : MacroM Term := do
  let as ← a.proofs.toArray.mapM hpT
  if as.isEmpty then pure (ident a.fact)
  else `(($(⟨Syntax.mkApp (ident a.fact) as⟩)))

/-- What the paths need from the shape and the entry's bounds. -/
structure PathCtx where
  part : Part
  /-- The entry's bound proofs, by index. -/
  bounds : Array Term := #[]

def stepT (lem : String) (pos byDecide : Bool) : MacroM Term := do
  let ne ← if pos then `((MeasuredDec.ne_of_pos hk)) else `(hk)
  let f := mkIdent lem.toName
  if byDecide then `($f $ne (by decide)) else `($f $ne)

partial def nodeT (cx : PathCtx) : Node → MacroM Term
  | .next a bind k => do
    let at_ ← appT a
    let kt ← nodeT cx k
    let lam ← if bind == "_" then `(fun _ => $kt) else `(fun $(ident bind):ident => $kt)
    if cx.part == .exit then `(ends_next $at_ $lam) else `(.next $at_ $lam)
  | .cases h q yes no => do
    let c ← baseT q
    let yt ← nodeT cx yes
    let nt ← nodeT cx no
    `(if $(ident h):ident : $c then $yt else $nt)
  | .halt a => do
    let at_ ← appT a
    if cx.part == .exit then `(ends_of_halts $at_) else `(.here (.inr (ends_of_halts $at_)))
  | .header a g m => do
    let at_ ← appT a
    let gt : Term ← match g with
      | some x => pure ⟨(ident x).raw⟩
      | none => `(trivial)
    match cx.part, m with
    | .iter, .step lem pos bd =>
      let st ← stepT lem pos bd
      `(.next $at_ fun _ => .here (.inl ⟨_, _, rfl, rfl, $gt, $st⟩))
    | .entry, .bound i =>
      let some mp := cx.bounds[i]? | Macro.throwError "internal: a bound without a proof"
      `(.next $at_ fun _ => .here (.inl ⟨_, _, rfl, rfl, by exact $gt, by exact $mp⟩))
    | _, _ => Macro.throwError (refusalText "resources" "the loop's exit returns to its header")

/-! ## The inputs -/

/-- The loop's numbers, from a `loop_fuel` document. -/
structure Fuel where
  numbers : FuelNumbers
  selector : Option Nat

/-- The loop's numbers, from a decoded `loop_fuel` document. -/
def Fuel.ofLoopFuel (lf : LoopFuel) : Except String Fuel :=
  match lf.outcome with
  | .bounded n | .outOfGas n _ => .ok { numbers := n, selector := lf.selector }
  | .unsupported why => .error s!"loop: {why}"

/-- The loop's numbers, from a `loop_fuel` document's body (its whole shape checked first). -/
def fuelOfBody (b : Json) : Except String Fuel := do
  Fuel.ofLoopFuel (← LoopFuel.ofBody b)

/-- The loop's numbers, from a `loop_fuel` document (its envelope opened). -/
def fuelOf (j : Json) : Except String Fuel := do
  Fuel.ofLoopFuel (← LoopFuel.ofDocument j)

/-- The command's inputs. -/
structure Input where
  /-- The resource module's namespace. -/
  ns : Name
  /-- The final EVM IR program constant. -/
  prog : Name
  /-- The runtime bytes constant (`List Nat`). -/
  bytecode : Name
  /-- The loop function's selector and ABI argument count (the limit is the search's). -/
  call : CallShape
  fuel : Fuel
  /-- An `asm_cert` document, read (`Certify.Stages.readAsmCertBody`): the certificate to state
  instead of the inferred one. -/
  asmCert : Option Certify.Stages.AsmCertDoc := none
  /-- A mutation for the negative tests (loop_resources_check.sh): `counter` (the measure reads
  the next header word), `edge` (the first fact that goes to a block goes to the one after it),
  `byte` (the first PUSH4 immediate's first byte flipped in `code`). -/
  mutate : Option String := none

def evalConstAs (α : Type) (ty c : Name) : CommandElabM α := do
  let env ← getEnv
  match unsafe env.evalConstCheck α (← getOptions) ty c with
  | .ok v => pure v
  | .error e => refuseRecord "resources" s!"input: {c}: {e}"

def evalBytes (c : Name) : CommandElabM (List Nat) := do
  let env ← getEnv
  match unsafe env.evalConst (List Nat) (← getOptions) c with
  | .ok v => pure v
  | .error e => refuseRecord "resources" s!"input: {c}: {e}"

def wordLimit : Nat := 2 ^ 64

/-- The declaration `code`: the runtime bytes of the constant `bytecode` (`List Nat`), or with the
`byte` mutation the first PUSH4 immediate's first byte flipped. Every name in it is written from the
root, so a declaration of the module's namespace (or of one around it) cannot stand in for the
input constant, `List.map`, `UInt8.ofNat`, `List.range` or `ByteArray`. -/
def codeCmd (bytecode : Name) (byteMutation : Bool) : MacroM Command := do
  let bc := mkIdent (`_root_ ++ bytecode)
  if byteMutation then
    -- abbrev code := let c := bytes bc; set! c (i + 1) (c[i + 1] ^^^ 1), i the first PUSH4
    `(command| abbrev code : _root_.ByteArray :=
        let c := (⟨(_root_.List.map _root_.UInt8.ofNat $bc).toArray⟩ : _root_.ByteArray)
        let i := (_root_.List.range c.size).find? (fun j => c.get! j == 0x63) |>.getD 0
        c.set! (i + 1) (c.get! (i + 1) ^^^ 1))
  else
    -- abbrev code := ByteArray.mk (List.toArray (List.map UInt8.ofNat bc))
    `(command| abbrev code : _root_.ByteArray := ⟨(_root_.List.map _root_.UInt8.ofNat $bc).toArray⟩)

/-- `e` without the metadata in its applications (the elaborator marks some arguments, such as
`borrowed`; the kernel ignores it). -/
def dropMData : Expr → Expr
  | .mdata _ b => dropMData b
  | .app f a => .app (dropMData f) (dropMData a)
  | e => e

/-- The value `code` must elaborate to without a mutation: the bytes of the constant `bytecode`. -/
def codeValue (bytecode : Name) : Expr :=
  mkApp (mkConst ``ByteArray.mk)
    (mkApp2 (mkConst ``List.toArray [Level.zero]) (mkConst ``UInt8)
      (mkApp4 (mkConst ``List.map [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``UInt8)
        (mkConst ``UInt8.ofNat) (mkConst bytecode)))

/-- Why the module's statement is not over its inputs, if it is not. `env0` is the environment
before the module, `env` after it and `ns` its namespace (in full). The statements of `premises`
and `resources_evmir`, and the declarations they reach that the module added (with the values of
its definitions), must reach no declaration that existed before the module under `ns` or a
namespace around it, other than the inputs `prog` and `bytecode`: such a declaration is one a
name of the module's text resolved to in place of the one it means. Both statements must name
`prog` and `ns.code`, and without a mutation `code` must be exactly the bytes of `bytecode`
(`codeValue`). -/
def namesProblem (env0 env : Environment) (ns prog bytecode : Name) (mutated : Bool) :
    Option String := Id.run do
  let around (c : Name) : Bool := (ns.componentsRev.length > 0) &&
    (List.range ns.componentsRev.length).any fun k =>
      let p := (List.range k).foldl (fun q _ => q.getPrefix) ns
      !p.isAnonymous && p.isPrefixOf c
  for d in [`premises, `resources_evmir] do
    let some ci := env.find? (ns ++ d) | return some s!"{d}: not declared in {ns}"
    let cs := ci.type.getUsedConstants
    unless cs.contains prog do return some s!"{d}: its statement does not name the program {prog}"
    unless cs.contains (ns ++ `code) do return some s!"{d}: its statement does not name {ns ++ `code}"
  match env.find? (ns ++ `code) with
  | some (.defnInfo d) =>
    unless mutated || dropMData d.value == codeValue bytecode do
      return some s!"code: its value is not the bytes of {bytecode}"
    unless d.value.getUsedConstants.contains bytecode do
      return some s!"code: its value does not name {bytecode}"
  | _ => return some s!"code: not a definition of {ns}"
  let mut seen : NameSet := {}
  let mut work : List Name := [ns ++ `premises, ns ++ `resources_evmir]
  for _ in [0:1000000] do
    let n :: rest := work | break
    work := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let es := match ci with
      | .defnInfo d => [d.type, d.value]
      | _ => [ci.type]
    for e in es do
      for c in e.getUsedConstants do
        if c == prog || c == bytecode then continue
        if env0.contains c then
          if around c then
            return some s!"{n} reaches {c}, a declaration the module did not write, under its namespace {ns}"
        else work := c :: work
  return none

/-- The declarations, in the generator's order. -/
def runResourcesWith (inp : Input) : CommandElabM Unit := do
  let prog ← evalConstAs SolarTV.EVM.Program.Program ``SolarTV.EVM.Program.Program inp.prog
  let code ← evalBytes inp.bytecode
  let n := inp.fuel.numbers
  if let some s := inp.fuel.selector then
    unless s == inp.call.sel do
      refuseRecord "resources" s!"input: the loop_fuel document's selector {s} is not the call's {inp.call.sel}"
  if let some (b, t) := Certify.Stages.outside prog then
    refuseRecord "resources" s!"the final EVM IR is outside the loop checker's fragment: block {b}: {tagText t}"
  let blocks := Certify.Stages.tags prog
  let pi := n.perIterationGas
  let ex := n.exitGas
  -- The certificate, inferred or the document's: emit's checks after the trees, for every shape.
  let certE : Except String Certify.Stages.CertData := match inp.asmCert with
    | some d => if d.route == .loop then .ok d.cert
        else .error s!"input: an asm_cert document of route {repr d.route}, not the loop checker's"
    | none => (Certify.Stages.infer prog code.toArray).mapError (·.message)
  let kmaxI : Int := if ex < wordLimit then ((wordLimit - 1 - ex) / pi : Nat) else -1
  let check (r : Search.Result) : Except String Unit := do
    let c ← certE
    let bmax := c.costs.foldl max 0
    if bmax != n.maxItemCost then .error "the certificate's block cost differs from the obligation's"
    if kmaxI < 0 then .error "the exit alone needs 2^64 gas: out of gas, not a resource proof"
    if let .const mc := r.limit then
      if (mc : Int) > kmaxI then
        .error s!"the loop's {mc} iterations need 2^64 gas or more: out of gas, not a resource proof"
  let num4 : Search.Numbers := { header := n.header, B := n.body, X := n.exit, E := n.entry }
  let r ← match search blocks num4 inp.call.sel inp.call.nargs check with
    | .ok r => pure r
    | .error e => refuseRecord "resources" e
  let .ok c := certE | refuseRecord "resources" "internal: no certificate"
  let Kmax := kmaxI.toNat
  unless n.maxIterations == kmaxI do
    refuseRecord "resources" s!"input: the loop_fuel document's max_iterations {n.maxIterations} is not the bound's {kmaxI}"
  match n.limit, r.limit with
  | .arg i, .arg j | .slot i, .slot j =>
    unless i == j do
      refuseRecord "resources" s!"input: the loop_fuel document's limit is {i}, the loop's is {j}"
  | .literal _, .const _ => pure ()
  | _, _ => refuseRecord "resources" s!"input: the loop_fuel document's limit is not of the loop's kind {r.limit.kind}"
  -- What the module states.
  unless r.limit.kind == "arg" do
    refuseRecord "resources" s!"not ported: a loop limit of kind {r.limit.kind}"
  unless inp.call.nargs == 1 do
    refuseRecord "resources" s!"not ported: {inp.call.nargs} ABI arguments (the command states one)"
  let shape := r.shape
  unless shape.kind == "dec" || shape.kind == "down" do
    refuseRecord "resources" s!"not ported: a loop measure of kind {shape.kind}"
  let call : CallShape := { inp.call with limit := { kind := "arg", index := r.limit.val } }
  let (E, B, X, H) := (n.entry, n.body, n.exit, n.header)
  let ns := mkIdent inp.ns
  -- The inputs from the root: inside `namespace $ns` an unrooted name resolves to a declaration of
  -- the namespace first.
  let progI := mkIdent (`_root_ ++ inp.prog)
  let sel := num call.sel
  let lidx := num r.limit.val
  let dec := shape.kind == "dec"
  let mutate := inp.mutate.getD ""
  -- the mutated facts (edge): the first fact that goes to a block goes to the one after it
  let mut facts := r.facts
  if mutate == "edge" then
    if let some i := facts.findIdx? (fun f => match f.stop with | .goto .. => true | _ => false) then
      let f := facts[i]!
      if let .goto nb st := f.stop then facts := facts.set! i { f with stop := .goto (nb + 1) st }
  -- The proofs' budgets, never above the request's limits.
  let depthT := Syntax.mkNumLit (toString (← recDepthBudget 100000))
  let beatsT := Syntax.mkNumLit (toString (← heartbeatBudget 4000000))
  let run {α} (x : MacroM α) : CommandElabM α := liftMacroM x
  let cmds : Array (String × Syntax) ← run do
    let mut out : Array (String × Syntax) := #[]
    let types ← c.types.toArray.mapM fun t => do listT (← t.toArray.mapM optBoolT)
    let top ← match c.top with
      | some t => pure (num t)
      | none => `(2 ^ 140)
    out := out.push ("code", ← codeCmd inp.bytecode (mutate == "byte"))
    out := out.push ("cert", ← `(command| def cert : SolidCore.Refinement.Solar.Assemble.Cert :=
      { offsets := $(← natList c.offsets), needs := $(← natList c.needs), top := $top,
        turned := $(← natList c.turned), costs := $(← natList c.costs), types := $(← listT types),
        rets := $(← natList c.rets), env := $(← boolT c.env), reads := $(← boolT c.reads) }))
    out := out.push ("maxs", ← `(command| def maxs : List Nat := $(← natList c.maxs)))
    out := out.push ("check_ok", ← `(command| set_option maxRecDepth $depthT in
      theorem check_ok : SolidCore.Refinement.Solar.AssembleLoop.checkL $progI code cert maxs = true :=
        checkL_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)))
    out := out.push ("Kmax", ← `(command| def Kmax : Nat := $(num Kmax)))
    out := out.push ("verdict", ← `(command| theorem verdict {K : Nat} (hK : K ≤ Kmax) :
        verdictOf (some K) (perIterGas cert $(num B)) (exitGas cert $(num E) $(num X)) = .bounded (K * $(num pi) + $(num ex)) :=
      verdict_of (by decide +kernel) (by decide +kernel) (by unfold Kmax at hK; omega)))
    out := out.push ("fit", ← `(command| theorem fit {K : Nat} (hK : K ≤ Kmax) :
        SolidCore.Refinement.Solar.AssembleLoop.gasBoundL cert (fixedFuel $(num E) $(num B) $(num X) K) < 2 ^ 64 :=
      Measured.fit_of (pi := $(num pi)) (ex := $(num ex)) (by decide +kernel) (by decide +kernel)
        (by unfold Kmax at hK; omega)))
    out := out.push ("Valid", ← `(command| def Valid (K : Nat) (call : Call) : Prop := $(← validBody call)))
    out := out.push ("inhabited", ← `(command| theorem inhabited (K : Nat) : ∃ call, Valid K call :=
      $(← inhabitedTerm call)))
    out := out.push ("record", ← `(command| abbrev record : LoopRecord := Measured.record))
    out := out.push ("section", ← `(command| section))
    out := out.push ("set_option", ← `(command| set_option maxHeartbeats $beatsT))
    for f in facts do
      out := out.push (f.name, ← factCmd progI f)
    out := out.push ("end", ← `(command| end))
    -- the loop proof
    let k := if mutate == "counter" then shape.k + 1 else shape.k
    let ws : Array Term := (Array.range r.depth).map fun i => ⟨(ident s!"w{i}").raw⟩
    let wk : Term := ⟨(ident s!"w{shape.k}").raw⟩
    let pos := shape.form == "pos"
    let (mu, hmu) ← if dec then
        pure (← `((MeasuredDec.dec $(num k))), ← `((MeasuredDec.dec_lt $(num k))))
      else
        pure (← `((Measured.down $(num k))), ← `((Measured.down_lt $(num k))))
    let iterHave ← if dec && pos then `(tactic| have hk : 0 < $wk := MeasuredDec.dec_pos (w := $wk) hμ0)
      else if dec then `(tactic| have hk : ¬$wk = 0 := MeasuredDec.dec_ne (w := $wk) hμ0)
      else `(tactic| have hk : ¬$wk = 0 := Measured.down_ne (w := $wk) hμ0)
    let doneHave ← if dec && pos then `(tactic| have hk : ¬0 < $wk := MeasuredDec.dec_not_pos (w := $wk) hμ0)
      else if dec then `(tactic| have hk : $wk = 0 := MeasuredDec.dec_zero (w := $wk) hμ0)
      else `(tactic| have hk : $wk = 0 := Measured.down_zero (w := $wk) hμ0)
    let entryMeas ← if dec then
        `((by refine MeasuredDec.dec_le ?_; simp only [List.getD_cons_succ, List.getD_cons_zero]; exact Measured.arg_le ha hK))
      else `((Measured.meas_neg_le (Measured.arg_le ha hK)))
    let iterT ← nodeT { part := .iter } r.iter
    let some exitN := r.exit | Macro.throwError (refusalText "resources" "internal: no exit path")
    let exitT ← nodeT { part := .exit } exitN
    let entryT ← nodeT { part := .entry, bounds := r.bounds.map fun _ => entryMeas } r.entry
    out := out.push ("loops", ← `(command|
      theorem loops (o : Oracle) (K : Nat) (call : Call) (hv : Valid K call) :
          Loops (EVM.Program.block o call $progI) (0, [], State.initial call) record $(num E) $(num B) $(num X) K := by
        obtain ⟨σs, a0, h0, hK, rfl⟩ := hv
        obtain ⟨hcv, hsz, hsel, ha⟩ := call_facts $sel (by decide) [a0]
          (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; assumption) σs
          (n := 1) rfl $lidx (by decide) (by decide)
        generalize ({ calldata := Abi.calldata $sel [a0], callvalue := 0, storage := σs } : Call) = call at hcv hsz hsel ha ⊢
        refine Measured.loops_of (H := $(num H)) (n := $(num r.depth)) Measured.always $mu $hmu
          (fun ws s hn hg hμ0 => ?_) (fun ws s hn hg hμ0 => ?_) ?_
        · match ws, hn with
          | [$ws,*], _ =>
            $iterHave:tactic
            exact $iterT
        · match ws, hn with
          | [$ws,*], _ =>
            $doneHave:tactic
            exact $exitT
        · exact $entryT))
    out := out.push ("premises", ← `(command| theorem premises {K : Nat} (hK : K ≤ Kmax) :
        SolidCore.Refinement.Solar.AssembleLoop.checkL $progI code cert maxs = true ∧
        (∀ call, Valid K call → Loops (EVM.Program.block Shapes.oracle call $progI)
          (0, [], SolarTV.Machine.State.initial call) record $(num E) $(num B) $(num X) K) ∧
        SolidCore.Refinement.Solar.AssembleLoop.gasBoundL cert (fixedFuel $(num E) $(num B) $(num X) K) < 2 ^ 64 :=
      ⟨check_ok, fun call hv => loops Shapes.oracle K call hv, fit hK⟩))
    out := out.push ("total", ← `(command| theorem total {K : Nat} (_hK : K ≤ Kmax) :
        ∀ call, Valid K call → ∃ obs, (evmirSem Shapes.oracle).run $progI call = some obs :=
      total_of_loops fun call hv => loops Shapes.oracle K call hv))
    out := out.push ("resources_evmir", ← `(command| theorem resources_evmir {K : Nat} (hK : K ≤ Kmax) :
        SolidCore.Refinement.Shapes.Resources (evmirSem Shapes.oracle) $progI code (Valid K)
          (fun _ => K * $(num pi) + $(num ex)) :=
      resources_of_verdict (verdict hK) check_ok Shapes.oracle (fun _ => Shapes.oracle_ok.1)
        (fun _ => Shapes.oracle_ok.2)
        (total hK)
        (Stage.refl _ _ _) (fun call hv => loops Shapes.oracle K call hv)))
    pure out
  let opens : Array Syntax ← run do
    pure #[← `(command| open SolarTV SolarTV.Machine SolarTV.Milestone.W1),
      ← `(command| open SolidCore.Refinement SolidCore.Refinement.Solar SolidCore.Refinement.Generic Verify.Gas.FixedFuel),
      ← `(command| open Verify.LoopSource.Interface),
      ← `(command| open Verify.Gas.FixedFuel.Counted (halts ends_of_halts ends_next call_facts checkL_of verdict_of
        total_of_loops))]
  let env0 ← getEnv
  elabCommand (← `(command| namespace $ns))
  -- The namespace in full: `inp.ns` is relative to the one the command runs in.
  let full ← getCurrNamespace
  for o in opens do elabCommand o
  for (d, stx) in cmds do
    elabDecl "resources" d stx
  if let some why := namesProblem env0 (← getEnv) full inp.prog inp.bytecode (mutate == "byte") then
    refuseRecord "resources" s!"names: {why}"
  checkAxioms "resources" (full ++ `premises)
  checkAxioms "resources" (full ++ `resources_evmir)
  elabCommand (← `(command| end $ns))

/-! ## The command -/

syntax resArg := "(" ident " := " term ")"

/-- `certify_loop_resources N (prog := P) (bytecode := C) (fuel := F) (sel := S) (nargs := A)
[(gen := G) (cert := D)] [(mutate := "counter"|"edge"|"byte")]`: in namespace `N`, the module body of
`Loop/<fn>/Resources` (`LoopResources`). `P` is the final EVM IR stage constant and `C` the runtime
bytes constant (`List Nat`); `F` is a `loop_fuel` document (its envelope or body: JSON text, a
path, or a constant of type `Lean.Json` or `String`); `D` an `asm_cert` document (same forms)
whose certificate is stated instead of the inferred one. A certificate is bound as the stage parts
bind one: to the target of `P` in the export `G` (`Certify.Stages.exportAsmTarget`: `P`'s row of
`G.Manifest.stages` and `G`'s bytecode) by `AsmCertJ.toDocFor`, so its `stage`, `stage_sha256` and
`bytecode_sha256` must be that row's file and digest and the bytecode's digest, else it is refused
with the class `asm_target`; `C` must then be `G.bytecode`, the bytes that target validates, and a
certificate without `(gen := G)` is refused. -/
syntax (name := loopResources) "certify_loop_resources " ident (ppSpace resArg)* : command

@[command_elab loopResources]
def elabLoopResources : CommandElab := fun stx => do
  let ns := stx[1].getId
  let mut args : List (String × Syntax) := []
  for a in stx[2].getArgs do
    args := args ++ [(a[1].getId.toString, a[3])]
  let get (k : String) : CommandElabM Syntax := match args.lookup k with
    | some v => pure v
    | none => refuseRecord "resources" s!"input: missing ({k} := ...)"
  let natArg (k : String) : CommandElabM Nat := do
    match (← get k).isNatLit? with
    | some v => pure v
    | none => refuseRecord "resources" s!"input: ({k} := ...) is not a numeral"
  let identArg (k : String) : CommandElabM Name := do
    let s ← get k
    unless s.isIdent do refuseRecord "resources" s!"input: ({k} := ...) is not a constant"
    liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
  let fuel ← match fuelOf (← jsonOfSource (← get "fuel")) with
    | .ok f => pure f
    | .error e => refuseRecord "resources" s!"input: {e}"
  let gen? ← match args.lookup "gen" with
    | some s =>
      if s.isIdent then pure (some s.getId)
      else refuseRecord "resources" "input: (gen := ...) is not a namespace"
    | none => pure none
  let prog ← identArg "prog"
  let bytecode ← identArg "bytecode"
  -- The certificate is bound to the program it is stated for, as the stage parts bind one: the
  -- target of `prog` in the export `gen` (its row of `gen.Manifest.stages` and `gen`'s bytecode,
  -- `exportAsmTarget`), checked field by field (`AsmCertJ.toDocFor`: stage, stage digest and
  -- bytecode digest), with the class `asm_target`; the bytes stated are `gen.bytecode`, the ones the
  -- target validates.
  let asmCert ← match args.lookup "cert" with
    | some s => do
      let j ← jsonOfSource s
      let a ← match Certify.Schema.openAsmCert j with
        | .ok a => pure a
        | .error e => refuseRecord "resources" s!"input: {e}"
      let some gen := gen?
        | refuseRecord "resources" "input: (cert := ...) without (gen := ...): a certificate is bound to its export's Manifest and bytecode"
      unless bytecode == gen ++ `bytecode do
        Certify.Stages.refuseTarget s!"the bytecode constant {bytecode} is not the export's {gen ++ `bytecode}, the bytes the certificate is bound to"
      let target ← Certify.Stages.exportAsmTarget gen prog
      match a.toDocFor target with
        | .ok d => pure (some d)
        | .error f =>
          if f.kind == Certify.Stages.asmTargetKind then throwError (Certify.Schema.asmTargetRefusal f.message)
          else refuseRecord "resources" s!"input: {f.message}"
    | none => pure none
  let mutate := (args.lookup "mutate").bind (·.isStrLit?)
  let call : CallShape := { sel := ← natArg "sel", nargs := ← natArg "nargs" }
  runResourcesWith {
    ns := ns, prog := prog, bytecode := bytecode, call := call, fuel := fuel, asmCert := asmCert,
    mutate := mutate }

/-- The fixed-fuel verdict of a legacy obligation (`verdictOf`), or fixed_fuel.py's refusal. -/
def verdictOfJson (j : Json) : Except String Nat := do
  let ob ← Obligation.ofLegacy j
  ob.check

/-- `certify_fixed_fuel_verdict "<json or path>"`: refuses (step `resource`, fixed_fuel.py's reason)
unless `verdictOf` on the obligation's numbers is bounded. -/
syntax (name := fixedFuelVerdict) "certify_fixed_fuel_verdict " (str <|> ident) : command

@[command_elab fixedFuelVerdict]
def elabFixedFuelVerdict : CommandElab := fun stx => do
  let j ← jsonOfSource stx[1]
  match verdictOfJson j with
  | .ok G => logInfo m!"bounded {G}"
  | .error e => refuseRecord "resource" e

end Certify.Loop.Resources
