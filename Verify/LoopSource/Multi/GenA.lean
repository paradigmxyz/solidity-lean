import Verify.LoopSource.Multi.CoupleSeqs
import Verify.LoopSource.Multi.EquivN
import Verify.LoopSource.Invariant.GenWhile
import SolidCore.Refinement.KernelRfl

/-!
# The abstract-exit route's generator (untrusted): data, coupling and a concrete pre-check

For a function whose body is one block with a `while` loop at its top level, `pre ++ whileLoop cnd body ::
post`, this module computes what the abstract-exit route's theorems take and checks the proposed parts on
concrete valuations before anything is emitted. Nothing here is trusted: the emitted modules state each
fact for the kernel (`check` and the erasures by `kernel_rfl`, the sequents by `wordnorm`).

* `dataA`: the source side. The prefix `pre` must erase (`eraseStep`) to one normal end, the loop's state
  `S1` (first version: a prefix that may revert or return is refused, so the source always reaches the
  loop); the loop's data is `GenWhile.dataOf`'s with no exit words (`check` never reads them); the header
  must start right after the call's words (`wd.base E = nargs`, which `toSrcθ`'s substitution needs); the
  suffix erases at the header; the tree is `brTree` of the whole popped branch.
* `proposeθ`: the coupling, each source header word as a word the MIR header holds (one of the cut's
  header words, or a call word), fitted where the MIR's traced header valuations and the source's
  `iterV` agree step by step on every small call. Untrusted: the coupled sequents check it.
* `precheck`: the coupled sequents (`coupledSeqs`) and the source sequents (`whileSeqsA`) evaluated on the
  traced valuations; a refuted sequent refuses with its index.
-/

namespace Verify.LoopSource.Multi.GenA
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Equiv Verify.LoopSource.Invariant Verify.LoopSource.Multi
open Verify.LoopSource.Equiv.Inv (F Seq callsOf holdsB leafAt traceFrom)
open Verify.LoopSource.Equiv.GenObl (Config)

/-- The loop at the top level of a statement list: the statements before it, its condition and body,
and the statements after it. -/
def splitLoop : List Stmt → Option (List Stmt × Expr × Stmt × List Stmt)
  | [] => none
  | .whileLoop c b :: rest => some ([], c, b, rest)
  | s :: rest => (splitLoop rest).map fun (pre, c, b, post) => (s :: pre, c, b, post)

/-- What the abstract-exit route's theorems take of the source. -/
structure DataA where
  E : EraseEnv
  fn : FunctionDef
  ws : List Nat
  wd : WhileData
  /-- The loop's statement fuel: the body erases at `n + 1` and the function runs at `n + 2` (`n + 3` when
  the loop is a block down). -/
  n : Nat
  /-- Whether the loop is in a block after the body's own statements `pre0` (the front end's shape). -/
  nested : Bool
  pre0 : List Stmt
  bpre0 : Br
  pre : List Stmt
  cnd : Expr
  body : Stmt
  post : List Stmt
  bpre : Br
  bpost : Br
  bfull : Br
  T : Tree

def ofOption {α : Type} (why : String) : Option α → Except String α
  | some a => .ok a
  | none => .error why

/-- `GenWhile.dataOf` with the body searched by `eraseStepA` (compound assignments to locals). -/
def dataOfA (E : EraseEnv) (S1 : SymState) (cnd : Expr) (body : Stmt) : Except String WhileData := do
  let wd0 : WhileData := { S1, slots := [], k := 0, c := .lit 0, gs := [], S2 := S1, exit := [] }
  let H := wd0.H E
  let c ← match eraseExpr E.fields H cnd with
    | some ([], c) => pure c
    | some (_ :: _, _) => throw "the loop's condition has overflow guards: the while route takes a condition that erases with none"
    | none => throw "the loop's condition does not erase at the header"
  let some (k, gs, S2) := (List.range 65).findSome? fun k => do
      let b ← eraseStepA E k body H
      let (gs, S2) ← splitG b
      pure (k, gs, S2)
    | throw "the loop's body does not erase at the header to overflow guards before one normal end (eraseStep: x++, x--, assignments, no nested loop, break, continue, return or revert)"
  let wd := { wd0 with k, c, gs, S2 }
  if S2 != instS (wd.base E) wd.len wd.step H then
    throw "the body's end is not the header with its own words (the loop writes storage or declares a local outside a block)"
  pure wd

/-- The run's checked contract, its function at the selector and the function's ABI widths. -/
def envParts (cfg : Config) :
    Except String (SolidCore.Solidity.TypeCheck.CheckedContract × FunctionDef × List Nat) := do
  let some c := cfg.contract?.toOption | throw "the source does not type-check"
  let some fn := c.core.findFunctionBySelector? cfg.sel
    | throw "the checked contract has no function at the selector"
  let some ws := widthsOf fn.params fn.paramAbiCleanups
    | throw "the function's parameters are not words (widthsOf is none)"
  if fn.params.length != cfg.nargs then
    throw s!"the function has {fn.params.length} parameters, not the cut's {cfg.nargs}"
  pure (c, fn, ws)

theorem envParts_spec {cfg : Config} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {fn : FunctionDef} {ws : List Nat} (h : envParts cfg = .ok (c, fn, ws)) :
    cfg.contract? = .ok c ∧ c.core.findFunctionBySelector? cfg.sel = some fn ∧
      widthsOf fn.params fn.paramAbiCleanups = some ws := by
  unfold envParts at h
  cases hc : cfg.contract? with
  | error e => simp [hc, Except.toOption] at h
  | ok c' =>
    simp only [hc, Except.toOption] at h
    cases hf : c'.core.findFunctionBySelector? cfg.sel with
    | none => simp [hf] at h
    | some fn' =>
      cases hw : widthsOf fn'.params fn'.paramAbiCleanups with
      | none => simp [hf, hw] at h
      | some ws' =>
        simp only [hf, hw] at h
        split at h
        · simp [bind, Except.bind] at h
        · simp only [pure, Except.pure] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, hf, hw⟩

/-- The source side of the abstract-exit route for a given environment, function and widths, at the statement fuel `cfg.fuel = n + 2`. -/
def dataAt (cfg : Config) (E : EraseEnv) (fn : FunctionDef) (ws : List Nat) : Except String DataA := do
  let .block ss := fn.body | throw "the function's body is not one block"
  -- The loop at the body's top level, or in a block that ends the body (the front end's shape).
  let (nested, pre0, pre, cnd, body, post) ← match splitLoop ss with
    | some (pre, cnd, body, post) => pure (false, [], pre, cnd, body, post)
    | none => match ss.getLast? with
      | some (.block inner) => match splitLoop inner with
        | some (pre, cnd, body, post) => pure (true, ss.dropLast, pre, cnd, body, post)
        | none => throw "no while loop at the top level of the function's body or of its last block"
      | _ => throw "no while loop at the top level of the function's body or of its last block"
  if cfg.fuel < 3 then throw "the statement fuel is below 3"
  let n := if nested then cfg.fuel - 3 else cfg.fuel - 2
  let (bpre0, S0) ← if nested then do
      let b ← ofOption "the body's statements before the loop's block do not erase (eraseStepA)"
        (eraseSeq (eraseStepA E (n + 2)) pre0 (initState fn).push)
      let .leaf (.normal S0) := b
        | throw "the body's statements before the loop's block may end other than normally: not supported yet"
      pure (b, S0.push)
    else pure (.leaf (.normal (initState fn).push), (initState fn).push)
  let bpre ← ofOption "the statements before the loop do not erase (eraseStepA)"
    (eraseSeq (eraseStepA E (n + 1)) pre S0)
  let .leaf (.normal S1) := bpre
    | throw "the statements before the loop may end other than normally (a revert or a return): not supported yet"
  let wd ← dataOfA E S1 cnd body
  if !checkA E wd cnd body then throw "the loop's data does not check (checkA)"
  if wd.base E != cfg.nargs then
    throw s!"the loop's header starts at word {wd.base E}, not after the call's {cfg.nargs} words"
  if !(decide (wd.k + loopFuel ≤ n)) then throw "the statement fuel is below the loop's"
  let bpost ← ofOption "the statements after the loop do not erase at the header (eraseStep)"
    (eraseSeq (eraseStepA E (n + 1)) post (wd.H E))
  let bI ← ofOption "the branch does not join" (bpre.bind (fun _ => some bpost))
  let bfull ← if nested then
      ofOption "the outer branch does not join" (bpre0.bind (fun _ => some (bI.mapS SymState.pop)))
    else pure bI
  let T ← ofOption "the branch has no tree (brTree)" (brTree fn (argFacts ws 0) (bfull.mapS SymState.pop))
  pure { E, fn, ws, wd, n, nested, pre0, bpre0, pre, cnd, body, post, bpre, bpost, bfull, T }

/-- **The source side of the abstract-exit route** for the run's contract and function: `dataAt` at the
function's erasure environment, with the environment, function and widths set from `envParts`. -/
def dataA (cfg : Config) : Except String DataA := do
  let (c, fn, ws) ← envParts cfg
  let d ← dataAt cfg { envOf c.core with facts := argFacts ws 0 } fn ws
  pure { d with E := { envOf c.core with facts := argFacts ws 0 }, fn := fn, ws := ws }

/-- What `dataA cfg = .ok d` says of `d`'s environment, function and widths. -/
theorem dataA_spec {cfg : Config} {d : DataA} (h : dataA cfg = .ok d) :
    ∃ c, cfg.contract? = .ok c ∧ c.core.findFunctionBySelector? cfg.sel = some d.fn ∧
      widthsOf d.fn.params d.fn.paramAbiCleanups = some d.ws ∧
      d.E = { envOf c.core with facts := argFacts d.ws 0 } := by
  unfold dataA at h
  cases he : envParts cfg with
  | error e => simp [he, bind, Except.bind] at h
  | ok p =>
    obtain ⟨c, fn, ws⟩ := p
    obtain ⟨hc, hf, hw⟩ := envParts_spec he
    cases hd : dataAt cfg { envOf c.core with facts := argFacts ws 0 } fn ws with
    | error e => simp [he, hd, bind, Except.bind] at h
    | ok d0 =>
      simp only [he, hd, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨c, hc, hf, hw, rfl⟩

/-- The MIR's header valuations on a call, in order. -/
def mirTrace (nargs : Nat) (le li : List (Facts × Out)) (fuel : Nat) (ρ : Val) : List Val :=
  match leafAt ρ le with
  | some (.back hs) => traceFrom nargs li fuel (nextVal nargs ρ hs)
  | _ => []

/-- Each traced MIR header valuation with the source's header valuation at the same step. -/
def pairs (d : DataA) (nargs : Nat) (le li : List (Facts × Out)) (calls : List Val) (fuel : Nat) :
    List (Val × Val) :=
  calls.flatMap fun ρ => (mirTrace nargs le li fuel ρ).zipIdx.map fun (σ, k) => (σ, iterV d.E d.wd ρ k)

/-- **The coupling**, fitted: for each source header word, the first MIR header word or call word equal
to it on every traced pair. -/
def proposeθ (d : DataA) (nargs nhw : Nat) (ps : List (Val × Val)) : Except String (List WExpr) := do
  if ps.isEmpty then throw "no traced run reaches the loop's header twice: nothing to fit"
  let cands : List WExpr := (List.range nhw).map (fun k => .arg (nargs + k)) ++ (List.range nargs).map .arg
  (List.range d.wd.len).mapM fun j =>
    match cands.find? (fun c => ps.all fun (σ, s) => c.eval σ == (WExpr.arg (nargs + j)).eval s) with
    | some c => pure c
    | none => throw s!"no MIR header word equals source header word {j} on every traced step"

/-- **The pre-check**: the coupled and the source sequents on the traced valuations. -/
def precheck (d : DataA) (nargs : Nat) (θs : List WExpr) (Is X : List F) (μ : WExpr)
    (cases : List Facts) (le li : List (Facts × Out)) (probe srcProbe : List Val) :
    Except String (List Seq × List Seq) := do
  let θ := fun j => θs.getD j (.lit 0)
  let cs := coupledSeqs d.E d.wd nargs θ Is X cases d.T le li
  let ss ← ofOption "whileSeqsA is none: a fact mentions a header word" (whileSeqsA d.E d.wd Is μ)
  if let some i := GenWhile.refutedAt cs probe then
    throw s!"coupled sequent {i} has a concrete counterexample"
  if let some i := GenWhile.refutedAt ss srcProbe then
    throw s!"source sequent {i} has a concrete counterexample"
  pure (cs, ss)

/-- A fact the kernel decided on the run's data holds of the data. -/
theorem field_of_map {cfg : Config} {α : Type} {P : DataA → α} {v : α}
    (h : (dataA cfg).toOption.map P = some v) {d : DataA} (hd : dataA cfg = .ok d) : P d = v := by
  simp only [hd, Except.toOption, Option.map_some, Option.some.injEq] at h
  exact h

/-- Two projections the kernel found equal on the run's data are equal on it. -/
theorem fields_of_map {cfg : Config} {α : Type} {P Q : DataA → α}
    (h : (dataA cfg).toOption.map P = (dataA cfg).toOption.map Q) {d : DataA} (hd : dataA cfg = .ok d) :
    P d = Q d := by
  simp only [hd, Except.toOption, Option.map_some, Option.some.injEq] at h
  exact h


/-! ## The source side from the data -/

/-- The body the data describes: the outer statements, then the loop's block. -/
def rebuild (d : DataA) : Stmt :=
  .block (d.pre0 ++ [.block (d.pre ++ .whileLoop d.cnd d.body :: d.post)])

/-- **The data's decidable facts** for a loop one block down whose prefixes are single normal leaves: the
three erasures, the joins and the tree, the loop's check and fuel, word returns. -/
def factsB (d : DataA) : Bool :=
  match d.bpre0, d.bpre with
  | .leaf (.normal S0), .leaf (.normal S1) =>
    d.fn.returns.all wordBinding &&
    decide (eraseSeq (eraseStepA d.E (d.n + 2)) d.pre0 (initState d.fn).push = some d.bpre0) &&
    decide (eraseSeq (eraseStepA d.E (d.n + 1)) d.pre S0.push = some d.bpre) &&
    decide (S1 = d.wd.S1) &&
    decide (eraseSeq (eraseStepA d.E (d.n + 1)) d.post (d.wd.H d.E) = some d.bpost) &&
    decide ((d.bpre.bind (fun _ => some d.bpost)).bind
      (fun bI => d.bpre0.bind (fun _ => some (bI.mapS SymState.pop))) = some d.bfull) &&
    decide (brTree d.fn (argFacts d.ws 0) (d.bfull.mapS SymState.pop) = some d.T) &&
    checkA d.E d.wd d.cnd d.body && decide (d.wd.k + loopFuel ≤ d.n)
  | _, _ => false

/-- **The source shows the data's tree at the loop's own exit** on every valid call. -/
theorem srcShows_of_data {cfg : Config} (hsel : cfg.sel < 2 ^ 32) {d : DataA}
    (hd : dataA cfg = .ok d) (hbody : d.fn.body = rebuild d) (hf : factsB d = true)
    {I : Val → Val → Prop} {μ : Val → Val → Nat} (ho : OblA d.E d.wd I μ) :
    ∃ c, cfg.contract? = .ok c ∧
      Verify.LoopSource.Multi.SrcShows (d.n + 3) c cfg.sel d.fn d.ws
        (fun ρ => (d.T.eval (srcVal d.E d.wd (fun _ => True) ρ)).obs) := by
  obtain ⟨c, hc, hfind, hw, hE⟩ := dataA_spec hd
  refine ⟨c, hc, ?_⟩
  unfold factsB at hf
  split at hf
  · rename_i S0 S1 h0 h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hret, hpre0⟩, hpre⟩, hS1⟩, hpost⟩, hjoin⟩, hT⟩, hchk⟩, hk⟩ := hf
    rw [h1] at hpre hjoin
    rw [h0] at hpre0 hjoin
    simp only [Br.bind, Option.bind_some] at hjoin
    obtain ⟨bI, hI, hfull⟩ : ∃ bI, (Br.leaf (.normal S1)).bind (fun _ => some d.bpost) = some bI ∧
        (Br.leaf (.normal S0)).bind (fun _ => some (bI.mapS SymState.pop)) = some d.bfull :=
      ⟨d.bpost, rfl, hjoin⟩
    rw [hE] at ho hchk hpre0 hpre hpost
    have h := srcShows_whileN (f0 := eraseStepA _ (d.n + 2)) (f := eraseStepA _ (d.n + 1))
      hsel hfind hw hret ho hk hchk
      (fun ctx s S b h => runs_eraseStepA _ ctx _ s S b h)
      (fun ctx s S b h => runs_eraseStepA _ ctx _ s S b h)
      hbody hpre0 (by simp [endsAt]) hpre (by subst hS1; simp [endsAt]) hpost
      (by simp [condsBelow]) (by simp [condsBelow]) hI hfull hT
    rw [hE, ← srcVal_leaves_true (S0 := S0) (S1 := S1)]
    exact h
  · simp at hf

/-! ## The probe -/

/-- A JSON string. -/
def qs (s : String) : String := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

/-- **Probe**: the source data, the cut's leaves, the traced pairs and the fitted coupling, as one JSON line;
exit 2 with the reason on stderr when any of them is missing. -/
def probe (cfg : Config) : IO UInt32 := do
  let d ← match dataA cfg with
    | .ok d => pure d
    | .error why => return ← Verify.LoopSource.Equiv.GenObl.refuse why
  let some (le, li) := cfg.cut.check .off cfg.stage0 cfg.sel cfg.nargs
    | Verify.LoopSource.Equiv.GenObl.refuse "cut.check is none: the certificate does not match the MIR"
  let calls := callsOf cfg.nargs Verify.LoopSource.Equiv.GenObl.slots
  let ps := pairs d cfg.nargs le li calls 20
  let θ ← match proposeθ d cfg.nargs cfg.cut.nhw ps with
    | .ok θ => pure θ
    | .error why => return ← Verify.LoopSource.Equiv.GenObl.refuse why
  let theta := "[" ++ String.intercalate "," (θ.map fun w => qs ((reprStr w).replace "\n" " ")) ++ "]"
  let names := "[" ++ String.intercalate "," ((GenWhile.namesOf d.wd.S1).map qs) ++ "]"
  IO.println s!"\{\"format\":\"abstract probe 1\",\"route\":\"while-abstract\",\"nested\":{d.nested},\"base\":{d.wd.base d.E},\"len\":{d.wd.len},\"k\":{d.wd.k},\"theta\":{theta},\"names\":{names},\"pairs\":{ps.length},\"leaves\":[{le.length},{li.length}],\"steps\":{Verify.Phase3.Route.GenInfer.arr ((GenWhile.stepsOf d.wd).map Verify.Phase3.Route.GenInfer.wj)},\"inits\":{Verify.Phase3.Route.GenInfer.arr ((GenWhile.initsOf d.wd).map Verify.Phase3.Route.GenInfer.wj)}}"
  return 0

/-! ## The concrete check of a proposed source invariant -/

/-- **Check**: the probe's steps, the MIR-only invariant inferred on the traced header valuations, then
`precheck` with the source invariant `Is` and measure `μs`; prints the sequent counts or the first refuted one. -/
def check (cfg : Config) (Is : List F) (μs : WExpr) : IO UInt32 := do
  let d ← match dataA cfg with
    | .ok d => pure d
    | .error why => return ← Verify.LoopSource.Equiv.GenObl.refuse why
  let some (le, li) := cfg.cut.check .off cfg.stage0 cfg.sel cfg.nargs
    | Verify.LoopSource.Equiv.GenObl.refuse "cut.check is none: the certificate does not match the MIR"
  let calls := callsOf cfg.nargs Verify.LoopSource.Equiv.GenObl.slots
  let ps := pairs d cfg.nargs le li calls 20
  let θ ← match proposeθ d cfg.nargs cfg.cut.nhw ps with
    | .ok θ => pure θ
    | .error why => return ← Verify.LoopSource.Equiv.GenObl.refuse why
  let vals := Verify.LoopSource.Equiv.Inv.traceVals cfg.nargs le li calls 20
  let X := Verify.LoopSource.Equiv.Inv.inferT cfg.nargs cfg.cut.nhw le li vals
  let srcProbe := ps.map (·.2)
  match precheck d cfg.nargs θ Is X μs cfg.cut.cases le li (calls ++ vals) srcProbe with
  | .ok (cs, ss) =>
    IO.println s!"\{\"format\":\"abstract check 1\",\"coupled\":{cs.length},\"source\":{ss.length},\"X\":{X.length},\"probe\":{(calls ++ vals).length},\"src_probe\":{srcProbe.length}}"
    return 0
  | .error why =>
    let cs := coupledSeqs d.E d.wd cfg.nargs (fun j => θ.getD j (.lit 0)) Is X cfg.cut.cases d.T le li
    let shown := match GenWhile.refutedAt cs (calls ++ vals) with
      | some i => (reprStr (cs.getD i ([], none))).take 1500
      | none => ""
    IO.eprintln s!"abstract check: refused: {why}\n{shown}"
    return 2

/-! ## From the emitted sequents to the obligations -/

/-- The sequents the route computes for a run's configuration, proposed invariants and coupling. -/
def allSeqsOf (cfg : Config) (Is : List F) (μs : WExpr) (θs : List WExpr) (X : List F) :
    Option (List Seq) := do
  let d ← (dataA cfg).toOption
  let (le, li) ← cfg.cut.check .off cfg.stage0 cfg.sel cfg.nargs
  let ss ← whileSeqsA d.E d.wd Is μs
  some (coupledSeqs d.E d.wd cfg.nargs (fun j => θs.getD j (.lit 0)) Is X cfg.cut.cases d.T le li ++ ss)

/-- **The emitted sequents, valid, give the source obligations and the coupled MIR sequents.** -/
theorem allSeqsOf_sound {cfg : Config} {Is : List F} {μs : WExpr} {θs : List WExpr} {X : List F}
    {all : List Seq} (h : allSeqsOf cfg Is μs θs X = some all) (hv : ∀ s ∈ all, s.Valid)
    {d : DataA} (hd : dataA cfg = .ok d) {le li : List (Facts × Out)}
    (hc : cfg.cut.check .off cfg.stage0 cfg.sel cfg.nargs = some (le, li)) :
    OblA d.E d.wd (InvP Is) (measP μs) ∧
      CoupledValid d.E d.wd cfg.nargs (fun j => θs.getD j (.lit 0)) Is X cfg.cut.cases d.T le li := by
  simp only [allSeqsOf, hd, Except.toOption, hc, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff] at h
  obtain ⟨ss, hss, h⟩ := h
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨oblA_of_whileSeqsA hss fun s hs => hv s (List.mem_append_right _ hs),
    coupledValid_of_seqs fun s hs => hv s (List.mem_append_left _ hs)⟩

/-- The emitted sequents exist only for data the route computed. -/
theorem exists_data {cfg : Config} {Is : List F} {μs : WExpr} {θs : List WExpr} {X : List F}
    {all : List Seq} (h : allSeqsOf cfg Is μs θs X = some all) :
    ∃ d, dataA cfg = .ok d ∧ ∃ le li, cfg.cut.check .off cfg.stage0 cfg.sel cfg.nargs = some (le, li) := by
  unfold allSeqsOf at h
  cases hd : dataA cfg with
  | error e => simp [hd, Except.toOption] at h
  | ok d =>
    refine ⟨d, rfl, ?_⟩
    cases hc : cfg.cut.check .off cfg.stage0 cfg.sel cfg.nargs with
    | none => simp [hd, hc, Except.toOption] at h
    | some p => exact ⟨p.1, p.2, rfl⟩

/-! ## Emission of the sequent module -/

/-- **Emit** the module stating every coupled and source sequent, each with its `wordnormW` proof, and the
`kernel_rfl` equation tying the list to the one `dataA`, the cut's check, `coupledSeqs` and `whileSeqsA` compute. -/
def emit (cfg : Config) (Is : List F) (μs : WExpr) (cfgText : String) : IO UInt32 := do
  let rel := cfg.pre ++ "Obl"
  let path := cfg.root ++ "/" ++ rel ++ ".lean"
  let d ← match dataA cfg with
    | .ok d => pure d
    | .error why => return ← Verify.LoopSource.Equiv.GenObl.refuse why
  let some (le, li) := cfg.cut.check .off cfg.stage0 cfg.sel cfg.nargs
    | Verify.LoopSource.Equiv.GenObl.refuse "cut.check is none: the certificate does not match the MIR"
  let calls := callsOf cfg.nargs Verify.LoopSource.Equiv.GenObl.slots
  let ps := pairs d cfg.nargs le li calls 20
  let θ ← match proposeθ d cfg.nargs cfg.cut.nhw ps with
    | .ok θ => pure θ
    | .error why => return ← Verify.LoopSource.Equiv.GenObl.refuse why
  let vals := Verify.LoopSource.Equiv.Inv.traceVals cfg.nargs le li calls 20
  let X := Verify.LoopSource.Equiv.Inv.inferT cfg.nargs cfg.cut.nhw le li vals
  let (cs, ss) ← match precheck d cfg.nargs θ Is X μs cfg.cut.cases le li (calls ++ vals) (ps.map (·.2)) with
    | .ok r => pure r
    | .error why => return ← Verify.LoopSource.Equiv.GenObl.refuse why
  let all := cs ++ ss
  let one (s : String) : String := s.replace "\n" " "
  let defs := String.intercalate "\n" (all.zipIdx.map fun (s, i) =>
    s!"def q{i} : Verify.LoopSource.Equiv.Inv.Seq := {one (reprStr s)}\n\ntheorem v{i} : Verify.LoopSource.Equiv.Inv.Seq.Valid q{i} := by\n  simp only [q{i}, Verify.LoopSource.Equiv.Inv.Seq.Valid]\n  first\n    | wordnormW\n    | wordnorm\n")
  let lit := "[" ++ String.intercalate ", " ((List.range all.length).map fun i => s!"q{i}") ++ "]"
  let conj := (List.range all.length).foldr (fun i acc => s!"List.forall_mem_cons.mpr ⟨v{i}, {acc}⟩")
    "fun _ h => absurd h List.not_mem_nil"
  let imps := String.intercalate "\n" ((cfg.imports ++ ["Verify.LoopSource.Multi.GenA", "Verify.LoopSource.Multi.FinalSpecA", "Verify.Phase3.Infer.SeqW"]).map (s!"import {·}"))
  let text :=
    imps ++ "\n\n/-! Generated by Verify.LoopSource.Multi.GenA.emit; do not edit. -/\n\n" ++
    s!"namespace {cfg.ns}.Abs\nopen Verify.LoopSource.Equiv.Inv\nopen Verify.LoopSource.Multi Verify.LoopSource.Multi.GenA\n\n" ++
    s!"def cfg : Verify.LoopSource.Equiv.GenObl.Config :=\n{cfgText}\n\n" ++
    s!"def Is : List Verify.LoopSource.Equiv.Inv.F := {one (reprStr Is)}\n\n" ++
    s!"def μs : SolidCore.Refinement.Generic.WExpr := {one (reprStr μs)}\n\n" ++
    s!"def θs : List SolidCore.Refinement.Generic.WExpr := {one (reprStr θ)}\n\n" ++
    s!"def X : List Verify.LoopSource.Equiv.Inv.F := {one (reprStr X)}\n\n" ++
    "/-- The sequents the route computes from this run's source, cut and proposed invariants. -/\n" ++
    "def allV : Option (List Verify.LoopSource.Equiv.Inv.Seq) := allSeqsOf cfg Is μs θs X\n\n" ++
    defs ++ "\n" ++
    s!"def all : List Verify.LoopSource.Equiv.Inv.Seq := {lit}\n\n" ++
    "kernel_rfl all_eq allV (some all)\n\n" ++
    s!"theorem valid : ∀ s ∈ all, Verify.LoopSource.Equiv.Inv.Seq.Valid s :=\n  show ∀ s ∈ {lit}, Verify.LoopSource.Equiv.Inv.Seq.Valid s from\n  {conj}\n\n" ++
    "/-- **The obligations**: the source loop's and the coupled MIR leaves', from the checked sequents. -/\n" ++
    "theorem obls {d : DataA} (hd : dataA cfg = .ok d) {le li : List (SolidCore.Refinement.Generic.Facts × Verify.LoopSource.Equiv.Out)}\n" ++
    "    (hc : cfg.cut.check .off cfg.stage0 cfg.sel cfg.nargs = some (le, li)) :\n" ++
    "    OblA d.E d.wd (Verify.LoopSource.Invariant.InvP Is) (Verify.LoopSource.Invariant.measP μs) ∧\n" ++
    "      CoupledValid d.E d.wd cfg.nargs (fun j => θs.getD j (.lit 0)) Is X cfg.cut.cases d.T le li :=\n" ++
    "  allSeqsOf_sound all_eq valid hd hc\n\n" ++
    "#print axioms obls\n\n" ++
    "def bodyV : Option SolidCore.Solidity.Source.Stmt := (dataA cfg).toOption.map (·.fn.body)\n\n" ++
    s!"kernel_rfl body_eq bodyV (some ({one (reprStr d.fn.body)}))\n\n" ++
    "def rebuildV : Option SolidCore.Solidity.Source.Stmt := (dataA cfg).toOption.map rebuild\n\n" ++
    s!"kernel_rfl rebuild_eq rebuildV (some ({one (reprStr (rebuild d))}))\n\n" ++
    "def factsV : Option Bool := (dataA cfg).toOption.map factsB\n\n" ++
    "kernel_rfl facts_eq factsV (some true)\n\n" ++
    "def mirV : Option Bool := (dataA cfg).toOption.map (mirB cfg)\n\n" ++
    "kernel_rfl mir_eq mirV (some true)\n\n" ++
    "def wsV : Option (List Nat) := (dataA cfg).toOption.map (·.ws)\n\n" ++
    s!"kernel_rfl ws_eq wsV (some {d.ws})\n\n" ++
    s!"/-- The tree at the loop's own exit. -/\ndef Te : SolidCore.Refinement.Generic.Tree := {one (reprStr d.T)}\n\n" ++
    s!"/-- The loop's condition over the header words. -/\ndef ce : SolidCore.Refinement.Generic.WExpr := {one (reprStr d.wd.c)}\n\n" ++
    "def partsV : Option (SolidCore.Refinement.Generic.Tree × Nat × Nat × SolidCore.Refinement.Generic.WExpr) :=\n  (dataA cfg).toOption.map specParts\n\n" ++
    s!"kernel_rfl parts_eq partsV (some (Te, {d.wd.base d.E}, {d.wd.len}, ce))\n\n" ++
    "/-- **The source side**: on every valid call the source shows the data's tree at its loop's own exit. -/\n" ++
    "theorem src : ∃ d, dataA cfg = .ok d ∧ ∃ c, cfg.contract? = .ok c ∧\n" ++
    "    Verify.LoopSource.Multi.SrcShows (d.n + 3) c cfg.sel d.fn d.ws\n" ++
    "      (fun ρ => (d.T.eval (Verify.LoopSource.Multi.srcVal d.E d.wd (fun _ => True) ρ)).obs) := by\n" ++
    "  obtain ⟨d, hd, le, li, hc⟩ := exists_data all_eq\n" ++
    "  exact ⟨d, hd, srcShows_of_data (by decide) hd\n" ++
    "    ((field_of_map body_eq hd).trans (field_of_map rebuild_eq hd).symm) (field_of_map facts_eq hd)\n" ++
    "    (obls hd hc).1⟩\n\n" ++
    "#print axioms src\n\n" ++
    s!"end {cfg.ns}.Abs\n"
  IO.FS.writeFile path text
  IO.println s!"\{\"format\":\"loop obligations 1\",\"route\":\"while-abstract\",\"modules\":[{qs rel}],\"measure\":{qs (one (reprStr μs))},\"sequents\":{cs.length},\"source_sequents\":{ss.length},\"X\":{X.length},\"theta\":{qs (one (reprStr θ))}}"
  return 0

/-! ## Smoke test: `WhileSum`'s loop body erases with a compound step -/

namespace Smoke

/-- A state where `i`, `n`, `s` are the words `.arg 2`, `.arg 0`, `.arg 1`. -/
def S : SymState :=
  { scopes := [[("i", .arg 2)], [], [("n", .arg 0), ("s", .arg 1)]], writes := [], logs := [],
    next := some 0 }

/-- `s += i; i++;` -/
def body : Stmt :=
  .block [.exprStmt (.assignment (some .add) (some (.uint 256)) (.var "s") (.var "i")),
    .exprStmt (.incDec .add true (some (.uint 256)) (.var "i"))]

def E : EraseEnv := { fields := [], events := [], tbl := [], facts := [] }

-- The body erases to overflow guards before one normal end (where `eraseStep` has no erasure).
#guard match eraseStepA E 8 body S with
  | some b => (SolidCore.Refinement.Generic.Loop.splitG b).isSome
  | none => false

#guard (Verify.LoopSource.Invariant.eraseStep E 8 body S).isNone

end Smoke

end Verify.LoopSource.Multi.GenA
