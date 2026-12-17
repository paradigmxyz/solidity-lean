import Lean
import Certify.Loop.Budget
import Certify.Rec.Cuts.Infer
import Verify.Phase3.RecSeg

/-!
# Cut points at recursive call sites: the stage command

`certify_rec_cuts A B S "run.json"` adds the cut-point proof of the stage from `A` to
`B` of a module with one self-recursive function: the cut tests, the frame relation `B_Fr`, the
relations `B_rels`, the relation lemmas, one segment proof per relation, `B_segments`, `B_sim`
and `B_bounded`. `S` is the module's first lowered MIR stage; the JSON file holds what the stage
values do not (`Input`): the functions' names, the passes' names, the EVM IR programs' block
numbers and the schedule map.

The inference (`Infer.lean`) runs in the interpreter on the evaluated stage values; every
declaration is built as syntax that names its constants, and elaborated and kernel-checked as the
same text would be. A module outside the slice is refused with an error whose message is the JSON
record `{"ok":false,"step":"rec_cuts","reason":...}`.

Covered: lowered MIR to lowered MIR, lowered MIR to EVM IR and EVM IR to EVM IR stages, as the Python
writer covers them.
-/

namespace Certify.Rec.Cuts

open Lean Elab Command Term Meta

/-- Refuse with the JSON record as the error message. -/
def refuse {α : Type} (r : Refusal) : CommandElabM α := throwError (r.toJson.compress)

def liftInfer {α : Type} (x : InferM α) : CommandElabM α :=
  match x with
  | .ok a => pure a
  | .error r => refuse r

/-- The kind of a stage constant: lowered MIR or EVM IR. -/
inductive Side where
  | mir
  | evm
  deriving BEq

def sideOf (n : Name) : CommandElabM Side := do
  let ci ← getConstInfo n
  if ci.type == Lean.mkConst ``SolarTV.MIR.Lowered.Module then return .mir
  if ci.type == Lean.mkConst ``SolarTV.EVM.Program.Program then return .evm
  throwError "{n} is neither a lowered MIR module nor an EVM IR program"

def evalMir (n : Name) : CommandElabM MirModule := do
  match (unsafe (← getEnv).evalConstCheck MirModule (← getOptions) ``SolarTV.MIR.Lowered.Module n) with
  | .ok m => pure m
  | .error e => throwError "cannot evaluate {n}: {e}"

def evalEvm (n : Name) : CommandElabM SolarTV.EVM.Program.Program := do
  match (unsafe (← getEnv).evalConstCheck SolarTV.EVM.Program.Program (← getOptions)
      ``SolarTV.EVM.Program.Program n) with
  | .ok m => pure m
  | .error e => throwError "cannot evaluate {n}: {e}"

set_option hygiene false

/-! ## Syntax helpers -/

def sid (s : String) : Ident := mkIdent (Name.mkSimple s)
def nlit (n : Nat) : Term := quote n

/-- A return label as the word `pushLabel` pushes. -/
def W (n : Nat) : CommandElabM Term := `(BitVec.ofNat 256 $(nlit n))

/-- A stack term: the symbols top first (`ret` the label, `vK` a word), then the tail. -/
def stk (syms : List Sym) (word : Nat → Term) (label tail : Term) : CommandElabM Term := do
  let mut acc := tail
  for x in syms.reverse do
    let p := match x with
      | .ret => label
      | .v i => word i
    acc ← `(($p) :: $acc)
  return acc

def conj (xs : List Term) : CommandElabM Term := do
  match xs.reverse with
  | [] => `(True)
  | last :: rest => rest.foldlM (fun acc x => `($x ∧ $acc)) last

def exs (vs : List (String × Term)) (body : Term) : CommandElabM Term :=
  vs.foldrM (fun (x, t) acc => do let xi := sid x; `(∃ ($xi:ident : $t), $acc)) body

def orChain (xs : List Term) : CommandElabM Term := do
  match xs with
  | [] => `(false)
  | x :: rest => rest.foldlM (fun acc y => `($acc || $y)) x

def explicitB (x : String) (t : Term) : CommandElabM (TSyntax ``Lean.Parser.Term.bracketedBinder) :=
  `(bracketedBinder| ($(sid x) : $t))
def implicitB (x : String) (t : Term) : CommandElabM (TSyntax ``Lean.Parser.Term.bracketedBinder) :=
  `(bracketedBinder| {$(sid x) : $t})

def memProof (i : Nat) : CommandElabM Term := do
  let mut t ← `(List.Mem.head _)
  for _ in [0:i] do t ← `(List.Mem.tail _ ($t))
  return t

def simpLemmas (xs : List Ident) : CommandElabM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  xs.toArray.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)

def tacSeq (ts : Array (TSyntax `tactic)) : CommandElabM (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
  `(Lean.Parser.Tactic.tacticSeq| $[$ts]*)

def rcasesAlts (n : Nat) : CommandElabM (TSyntax ``Lean.Parser.Tactic.rcasesPatMed) := do
  let ps ← (List.range n).toArray.mapM fun _ => `(rcasesPat| rfl)
  return ⟨Syntax.node .none ``Lean.Parser.Tactic.rcasesPatMed
    #[mkNullNode (mkSepArray (ps.map (·.raw)) (mkAtom "|"))]⟩

/-- A relation: its variables on both sides, the two configurations and the conditions. -/
structure Rel where
  srcVars : List (String × Term)
  tgtVars : List (String × Term)
  src : Term
  tgt : Term
  conds : List Term
  isInit : Bool := false
  deriving Inhabited

/-! ## The EVM IR to EVM IR stage -/

/-- The declarations of the stage from `A` to `B`, both EVM IR, after the module header. -/
def emitEE (A B : Ident) (p : String) (sh : Shape) (va vb : EvmView) (mp : Nat) (w : Nat)
    (fuelA fuelB : Nat) (heartbeats : Nat) : CommandElabM Unit := do
  let WD ← `(EvmRules.Word)
  let STK ← `(EVM.Stack)
  let ST ← `(State)
  let CFG ← `(Nat × EVM.Stack × State)
  let BOUNDt := nlit BOUND
  let wt := nlit w
  let nm (s : String) := sid (p ++ s)
  let Fr := nm "_Fr"
  let rels := nm "_rels"
  let names : List (Site × String) :=
    (sh.sites.zipIdx.map fun (s, n) => (s, s!"r{n}")) ++ (sh.outer.zipIdx.map fun (s, n) => (s, s!"o{n}"))
  let ctorOf (s : Site) : Ident :=
    mkIdent (Name.mkStr (Name.mkSimple (p ++ "_Fr")) (((names.find? (·.1 == s)).map (·.2)).getD "?"))
  let bnd (tail word : Term) : CommandElabM Term :=
    `(($tail).length + $wt * ($word).toNat ≤ $BOUNDt)
  let v (x : String) : Term := sid x
  let aw (i : Nat) : Term := sid s!"a{i}"
  let ww (i : Nat) : Term := sid s!"w{i}"
  let eeBelow (vw : EvmView) (s : Site) (L T : Term) := stk (vw.belowOf s) ww L T
  let eeEntry (vw : EvmView) (L T : Term) := stk vw.entryLayout aw L T
  let wsOf (s : Site) := wordVars [va.belowOf s, vb.belowOf s]
  let elab1 (c : TSyntax `command) : CommandElabM Unit := elabCommand c
  -- Cut tests.
  let cutDefs (side : String) (vw : EvmView) : CommandElabM (Ident × Ident) := do
    let name := nm s!"_cut{side}"
    let mk := nm s!"_cut{side}_mk"
    let tests := vw.entry :: ((sh.sites.map vw.retOf).eraseDups.toArray.qsort (· < ·)).toList
    let tx ← orChain (← tests.mapM fun i => `(x.1 == $(nlit i)))
    let tb ← orChain (← tests.mapM fun i => `(b == $(nlit i)))
    elab1 (← `(command| def $name : Nat × EVM.Stack × State → Bool := fun x => $tx))
    elab1 (← `(command| theorem $mk (b : Nat) (st : EVM.Stack) (s : State) :
                            $name (b, st, s) = ($tb) := rfl))
    return (name, mk)
  let (cutA, mkA) ← cutDefs "A" va
  let (cutB, mkB) ← cutDefs "B" vb
  let unf ← simpLemmas [mkA, mkB]
  -- The frame relation.
  let mut ctors := #[]
  for s in sh.outer ++ sh.sites do
    let isOuter := sh.outer.contains s
    let wb ← (wsOf s).toArray.mapM fun i => explicitB s!"w{i}" WD
    let c := ctorOf s
    let c := mkIdent (Name.mkSimple (c.getId.getString!))
    let ra ← W (va.retOf s)
    let rb ← W (vb.retOf s)
    if isOuter then
      let bs := wb ++ #[← explicitB "T" STK, ← explicitB "T'" STK,
        ← explicitB "hb" (← `(T.length ≤ $BOUNDt)), ← explicitB "hb'" (← `(T'.length ≤ $BOUNDt))]
      let ty ← `($Fr $ra ($(← eeBelow va s (v "L") (v "T"))) $rb ($(← eeBelow vb s (v "L") (v "T'"))))
      ctors := ctors.push (← `(Lean.Parser.Command.ctor| | $c:ident $bs:bracketedBinder* : $ty))
    else
      let bs := wb ++ #[← explicitB "L" WD, ← explicitB "L'" WD, ← explicitB "T" STK, ← explicitB "T'" STK,
        ← explicitB "hb" (← bnd (v "T") (ww mp)), ← explicitB "hb'" (← bnd (v "T'") (ww mp)),
        ← explicitB "t" (← `($Fr L T L' T'))]
      let ty ← `($Fr $ra ($(← eeBelow va s (v "L") (v "T"))) $rb ($(← eeBelow vb s (v "L'") (v "T'"))))
      ctors := ctors.push (← `(Lean.Parser.Command.ctor| | $c:ident $bs:bracketedBinder* : $ty))
  elab1 (← `(command| inductive $Fr : EvmRules.Word → EVM.Stack → EvmRules.Word → EVM.Stack → Prop $[$ctors]*))
  -- The relations: the first configurations, F's entry, each resume point.
  let ews := wordVars [va.entryLayout]
  let init0 ← `((0, [], State.initial call))
  let initRel : Rel := { srcVars := [], tgtVars := [], src := init0, tgt := init0, conds := [], isInit := true }
  let entryRel : Rel := {
    srcVars := ews.map (fun i => (s!"a{i}", WD)) ++ [("L", WD), ("T", STK), ("s", ST)]
    tgtVars := [("L'", WD), ("T'", STK)]
    src := ← `(($(nlit va.entry), $(← eeEntry va (v "L") (v "T")), s))
    tgt := ← `(($(nlit vb.entry), $(← eeEntry vb (v "L'") (v "T'")), s))
    conds := [← bnd (v "T") (aw mp), ← bnd (v "T'") (aw mp), ← `($Fr L T L' T')] }
  let mut resumeRels := #[]
  for s in sh.sites do
    resumeRels := resumeRels.push ({
      srcVars := [("r", WD)] ++ (wsOf s).map (fun i => (s!"w{i}", WD)) ++ [("L", WD), ("T", STK), ("s", ST)]
      tgtVars := [("L'", WD), ("T'", STK)]
      src := ← `(($(nlit (va.retOf s)), r :: $(← eeBelow va s (v "L") (v "T")), s))
      tgt := ← `(($(nlit (vb.retOf s)), r :: $(← eeBelow vb s (v "L'") (v "T'")), s))
      conds := [← bnd (v "T") (ww mp), ← bnd (v "T'") (ww mp), ← `($Fr L T L' T')] } : Rel)
  let allRels : List Rel := initRel :: entryRel :: resumeRels.toList
  let bodies ← allRels.toArray.mapM fun r => do
    let inner ← conj ([← `(x = $(r.src)), ← `(x' = $(r.tgt))] ++ r.conds)
    let b ← exs (r.srcVars ++ r.tgtVars) inner
    `(fun x x' => $b)
  elab1 (← `(command| def $rels (call : Call) : List (Nat × EVM.Stack × State → Nat × EVM.Stack × State → Prop) :=
                        [$bodies,*]))
  -- Relation lemmas.
  let m1 ← memProof 1
  let abind ← ews.toArray.mapM fun i => implicitB s!"a{i}" WD
  let awArgs : Array Term := ews.toArray.map aw
  let mut mkOuter := #[]
  for (s, n) in sh.outer.zipIdx do
    let name := nm s!"_mkO{n}"
    mkOuter := mkOuter.push name
    let ws := wsOf s
    let tla ← eeBelow va s (v "L") (v "T")
    let tlb ← eeBelow vb s (v "L") (v "T'")
    let srcc ← `(($(nlit va.entry), $(← eeEntry va (← `(($(← W (va.retOf s))))) (← `(($tla)))), s))
    let tgt ← `(($(nlit vb.entry), $(← eeEntry vb (← `(($(← W (vb.retOf s))))) (← `(($tlb)))), s))
    let bs := #[← implicitB "call" (← `(Call))] ++ abind ++ (← ws.toArray.mapM fun i => implicitB s!"w{i}" WD) ++
      #[← implicitB "T" STK, ← implicitB "s" ST, ← implicitB "y" CFG]
    let hc ← conj [← `(y = $tgt), ← bnd (← `(($tla))) (aw mp), ← bnd (← `(($tlb))) (aw mp),
      ← `(T.length ≤ $BOUNDt), ← `(T'.length ≤ $BOUNDt)]
    let h ← exs [("T'", STK)] hc
    let bs := bs.push (← explicitB "h" h)
    let wsT : Array Term := ws.toArray.map ww
    let fr ← `($(ctorOf s) $wsT* T T' h3 h4)
    let args : Array Term := awArgs ++ #[← `(_), ← `(_), v "s", ← `(_), ← `(_), ← `(rfl), v "hy", v "h1", v "h2", fr]
    elab1 (← `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q $srcc y := by
                          obtain ⟨T', hy, h1, h2, h3, h4⟩ := h
                          exact rel_mem ($m1) ⟨$args,*⟩))
  let mut mkCall := #[]
  for (s, n) in sh.sites.zipIdx do
    let name := nm s!"_mkC{n}"
    mkCall := mkCall.push name
    let ws := wsOf s
    let tla ← eeBelow va s (v "L") (v "T")
    let tlb ← eeBelow vb s (v "L'") (v "T'")
    let srcc ← `(($(nlit va.entry), $(← eeEntry va (← `(($(← W (va.retOf s))))) (← `(($tla)))), s))
    let tgt ← `(($(nlit vb.entry), $(← eeEntry vb (← `(($(← W (vb.retOf s))))) (← `(($tlb)))), s))
    let bs := #[← implicitB "call" (← `(Call)), ← implicitB "L" WD, ← implicitB "L'" WD,
      ← implicitB "T" STK, ← implicitB "T'" STK, ← explicitB "hF" (← `($Fr L T L' T'))] ++ abind ++
      (← ws.toArray.mapM fun i => implicitB s!"w{i}" WD) ++ #[← implicitB "s" ST, ← implicitB "y" CFG]
    let hc ← conj [← `(y = $tgt), ← bnd (v "T") (ww mp), ← bnd (v "T'") (ww mp),
      ← bnd (← `(($tla))) (aw mp), ← bnd (← `(($tlb))) (aw mp)]
    let bs := bs.push (← explicitB "h" hc)
    let wsT : Array Term := ws.toArray.map ww
    let fr ← `($(ctorOf s) $wsT* L L' T T' h1 h2 hF)
    let args : Array Term := awArgs ++ #[← `(_), ← `(_), v "s", ← `(_), ← `(_), ← `(rfl), v "hy", v "h3", v "h4", fr]
    elab1 (← `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q $srcc y := by
                          obtain ⟨hy, h1, h2, h3, h4⟩ := h
                          exact rel_mem ($m1) ⟨$args,*⟩))
  let mut mkResume := #[]
  for (s, n) in sh.sites.zipIdx do
    let name := nm s!"_mkR{n}"
    mkResume := mkResume.push name
    let r := resumeRels[n]!
    let mi ← memProof (2 + n)
    let vs := (r.srcVars.map (·.1)).filter (fun x => !["L", "T", "s"].contains x)
    let bs := #[← implicitB "call" (← `(Call)), ← implicitB "L" WD, ← implicitB "L'" WD,
      ← implicitB "T" STK, ← implicitB "T'" STK, ← explicitB "hF" (← `($Fr L T L' T'))] ++
      (← vs.toArray.mapM fun x => implicitB x WD) ++ #[← implicitB "s" ST, ← implicitB "y" CFG]
    let hc ← conj [← `(y = $(r.tgt)), r.conds[0]!, r.conds[1]!]
    let bs := bs.push (← explicitB "h" hc)
    let args : Array Term := (vs.toArray.map v) ++ #[v "L", v "T", v "s", v "L'", v "T'", ← `(rfl), v "hy", v "h1", v "h2", v "hF"]
    elab1 (← `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q $(r.src) y := by
                          obtain ⟨hy, h1, h2⟩ := h
                          exact rel_mem ($mi) ⟨$args,*⟩))
  -- Segments.
  let segRel ← `(SegRel Agree (fun y y' => ∃ Q ∈ $rels call, Q y y'))
  let hbT : NumLit := Syntax.mkNumLit (toString heartbeats)
  let mut segs := #[]
  for (r, n) in allRels.zipIdx do
    let name := nm s!"_seg{n}"
    segs := segs.push name
    let mut bs := #[← explicitB "o" (← `(Oracle)), ← explicitB "call" (← `(Call))]
    for (x, t) in r.srcVars ++ r.tgtVars do bs := bs.push (← explicitB x t)
    for (c, i) in r.conds.zipIdx do bs := bs.push (← explicitB s!"h{i}" c)
    let ty ← `(∃ k, $segRel
                  (seg (EVM.Program.block o call $A) $cutA k $(r.src))
                  (seg (EVM.Program.block o call $B) $cutB $(nlit fuelB) $(r.tgt)))
    let mut tacs : Array (TSyntax `tactic) := #[← `(tactic| refine ⟨$(nlit fuelA), ?_⟩)]
    if r.isInit then
      let ms := mkOuter
      tacs := tacs.push (← `(tactic| rec_seg [$unf,*] [$ms,*]))
    else
      let hF := sid s!"h{r.conds.length - 1}"
      let mut calls : Array Ident := #[]
      for (mk, m) in mkCall.toList.zipIdx do
        let cm := sid s!"c{m}"
        tacs := tacs.push (← `(tactic| have $cm:ident := @$mk call _ _ _ _ $hF))
        calls := calls.push cm
      let mut alts := #[]
      for s in sh.outer do
        let pat := ((wsOf s).map (fun i => sid s!"q{i}")).toArray ++ #[sid "T0", sid "T0'", sid "hj", sid "hj'"]
        let c := sid ((ctorOf s).getId.getString!)
        let seq ← tacSeq #[← `(tactic| rec_seg [$unf,*] [$calls,*])]
        alts := alts.push (← `(Lean.Parser.Tactic.inductionAlt| | $c:ident $[$pat:ident]* => $seq))
      for (s, m) in sh.sites.zipIdx do
        let pat := ((wsOf s).map (fun i => sid s!"q{i}")).toArray ++
          #[sid "L0", sid "L0'", sid "T0", sid "T0'", sid "hb", sid "hb'", sid "t"]
        let c := sid ((ctorOf s).getId.getString!)
        let mkr := mkResume[m]!
        let cb := calls.push (sid "b0")
        let seq ← tacSeq #[← `(tactic| have b0 := @$mkr call _ _ _ _ t), ← `(tactic| rec_seg [$unf,*] [$cb,*])]
        alts := alts.push (← `(Lean.Parser.Tactic.inductionAlt| | $c:ident $[$pat:ident]* => $seq))
      tacs := tacs.push (← `(tactic| cases $hF:ident with $alts:inductionAlt*))
    let seq ← tacSeq tacs
    elab1 (← `(command| set_option maxHeartbeats $hbT in
                          theorem $name $bs:bracketedBinder* : $ty := by $seq))
  -- All segments, the simulation and its bound.
  let segsName := nm "_segments"
  let mut caseTacs : Array (TSyntax `tactic) := #[]
  for (r, n) in allRels.zipIdx do
    let vs := (r.srcVars ++ r.tgtVars).map (·.1)
    let hs := (List.range r.conds.length).map (s!"h{·}")
    let pat : Array Ident := (vs.map sid).toArray ++ #[sid "rfl", sid "rfl"] ++ (hs.map sid).toArray
    let args : Array Term := (vs ++ hs).toArray.map v
    let segN := segs[n]!
    let seq ← tacSeq #[← `(tactic| obtain ⟨$[$pat:ident],*⟩ := holds), ← `(tactic| exact $segN o call $args*)]
    caseTacs := caseTacs.push (← `(tactic| · $seq))
  let alts ← rcasesAlts allRels.length
  let tacs : Array (TSyntax `tactic) := #[← `(tactic| intro P mem x x' holds),
    ← `(tactic| simp only [$rels:ident, List.mem_cons, List.not_mem_nil, or_false] at mem),
    ← `(tactic| rcases mem with $alts:rcasesPatMed)] ++ caseTacs
  let seq ← tacSeq tacs
  elab1 (← `(command| theorem $segsName (o : Oracle) (call : Call) :
                        ∀ P ∈ $rels call, ∀ x x', P x x' → ∃ k, $segRel
                          (seg (EVM.Program.block o call $A) $cutA k x)
                          (seg (EVM.Program.block o call $B) $cutB $(nlit fuelB) x') := by $seq))
  let simName := nm "_sim"
  let m0 ← memProof 0
  let fb := nlit fuelB
  let segApp ← `($segsName o call P m x x' hP)
  elab1 (← `(command|
    def $simName (o : Oracle) :
        CutPoint.LayerSim EVM.Program.layer EVM.Program.layer o $A $B anyCall where
      σ := Nat × EVM.Stack × State
      τ := Nat × EVM.Stack × State
      step call := EVM.Program.block o call $A
      step' call := EVM.Program.block o call $B
      init call := (0, [], State.initial call)
      init' call := (0, [], State.initial call)
      runs _ _ := rfl
      runs' _ _ := rfl
      cut := $cutA
      cut' := $cutB
      Rel call := fun x x' => ∃ P ∈ $rels call, P x x'
      start _ _ := ⟨_, $m0, rfl, rfl⟩
      sim call _ := CutPoint.Sim.of_each fun P m x x' hP =>
        match $segApp:term with | ⟨k, s⟩ => ⟨k, $fb, s⟩))
  let bndName := nm "_bounded"
  elab1 (← `(command|
    theorem $bndName (o : Oracle) (call : Call) :
        CutPoint.BoundedSim (EVM.Program.block o call $A) $cutA
          (EVM.Program.block o call $B) $cutB Agree
          (fun x x' => ∃ P ∈ $rels call, P x x') $fb :=
      fun x x' ⟨P, m, h⟩ => $segsName o call P m x x' h))


/-! ## The lowered MIR to EVM IR stage -/

/-- The elements of a list term (`List.cons` and `List.nil` applications). -/
partial def listElems (e : Expr) : Option (List Expr) :=
  match e.getAppFnArgs with
  | (``List.nil, _) => some []
  | (``List.cons, #[_, hd, tl]) => (hd :: ·) <$> listElems tl
  | _ => none

/-- The list term after its first `n` elements. -/
partial def listDrop (e : Expr) : Nat → Option Expr
  | 0 => some e
  | n + 1 => match e.getAppFnArgs with
    | (``List.cons, #[_, _, tl]) => listDrop tl n
    | _ => none

/-- A subterm of a stage constant's value as syntax that elaborates to it again: the delaborator's
output, with nothing elided. -/
def delabTerm (e : Expr) : CommandElabM Term := liftTermElabM do
  withOptions (fun o => (o.setBool `pp.deepTerms true).set `pp.maxSteps (10000000 : Nat) |>.setBool `pp.proofs true)
    (PrettyPrinter.delab e)

/-- The instructions after the `k`-th call of block `b` of function `f`, and the block's
terminator, as subterms of the module constant's value. -/
def restAndTerm (modVal : Expr) (fn : SolarTV.MIR.Lowered.Function) (s : Site) :
    CommandElabM (Term × Term) := do
  let (f, b, k) := s
  let some c := callSite? fn b k | throwError "no call {k} in bb{b}"
  let fail {α : Type} : CommandElabM α := throwError "unexpected shape of the module's value"
  let #[fs, _] := (modVal.getAppArgs) | fail
  let some fns := listElems fs | fail
  let some fe := fns[f]? | fail
  let #[bs, _, _] := fe.getAppArgs | fail
  let some blks := listElems bs | fail
  let some be := blks[b]? | fail
  let #[_, insts, term] := be.getAppArgs | fail
  let some rest := listDrop insts (c.index + 1) | fail
  return (← delabTerm rest, ← delabTerm term)

/-- The declarations of the stage from `A` (lowered MIR) to `B` (EVM IR), after the module header. -/
def emitME (A B : Ident) (p : String) (sh : Shape) (fa : MirModule) (faVal : Expr) (vb : EvmView)
    (mp : Nat) (w : Nat) (fuelA fuelB : Nat) (heartbeats : Nat) (pass : String) : CommandElabM Unit := do
  let WD ← `(EvmRules.Word)
  let STK ← `(EVM.Stack)
  let ST ← `(State)
  let ENV ← `(MIR.Lowered.Env)
  let LIST ← `(List MIR.Lowered.Return)
  let CB ← `(Nat × EVM.Stack × State)
  let BOUNDt := nlit BOUND
  let wt := nlit w
  let nm (s : String) := sid (p ++ s)
  let Fr := nm "_Fr"
  let rels := nm "_rels"
  let Ft := nlit sh.F
  let Aentry := mkIdent (A.getId ++ `entry)
  let names : List (Site × String) :=
    (sh.sites.zipIdx.map fun (s, n) => (s, s!"r{n}")) ++ (sh.outer.zipIdx.map fun (s, n) => (s, s!"o{n}"))
  let short (s : Site) : String := ((names.find? (·.1 == s)).map (·.2)).getD "?"
  let ctorOf (s : Site) : Ident := mkIdent (Name.mkStr (Name.mkSimple (p ++ "_Fr")) (short s))
  let bnd (tail word : Term) : CommandElabM Term :=
    `(($tail).length + $wt * ($word).toNat ≤ $BOUNDt)
  let v (x : String) : Term := sid x
  let envw (env : String) (i : Nat) : Term := Unhygienic.run `($(sid env) $(nlit i))
  let meBelow (s : Site) (env : String) (L T : Term) := stk (vb.belowOf s) (envw env) L T
  let meEntry (env : String) (L T : Term) := stk vb.entryLayout (envw env) L T
  let frame (s : Site) (env : Term) : CommandElabM Term := do
    let (f, b, k) := s
    let fn := fa.functions[f]!
    let (rest, term) ← restAndTerm faVal fn s
    let dst ← match (callSite? fn b k).bind (·.dst) with
      | some d => `((some $(nlit d)))
      | none => `(none)
    `(⟨$(nlit f), $(nlit b), $dst, $rest, $term, $env, [], none⟩)
  let resumePos (s : Site) : CommandElabM Term := do
    let (f, b, _) := s
    let (rest, term) ← restAndTerm faVal fa.functions[f]! s
    `(MIR.Lowered.Pos.resume $(nlit f) $(nlit b) $rest ($term))
  let elab1 (c : TSyntax `command) : CommandElabM Unit := elabCommand c
  -- Cut tests.
  let cutA := nm "_cutA"
  let cutAe := nm "_cutA_enter"
  let cutAr := nm "_cutA_resume"
  let enter ← `((f == $Ft && b == 0))
  let resBlocks := (sh.sites.map (·.2.1)).eraseDups.toArray.qsort (· < ·) |>.toList
  let res ← orChain (← resBlocks.mapM fun blk => `(b == $(nlit blk)))
  let resume ← `((f == $Ft && ($res)))
  elab1 (← `(command| def $cutA : MIR.Lowered.Frame → Bool := fun x =>
                        match x.2.1 with
                        | .enter f _ b => $enter
                        | .resume f b .. => $resume))
  elab1 (← `(command| theorem $cutAe (rs : List MIR.Lowered.Return) (f p b : Nat) (env : MIR.Lowered.Env) (s : State) :
                        $cutA (rs, .enter f p b, env, s) = $enter := rfl))
  elab1 (← `(command| theorem $cutAr (rs : List MIR.Lowered.Return) (f b : Nat) (is : List MIR.Lowered.Inst) (t : MIR.Lowered.Terminator) (env : MIR.Lowered.Env) (s : State) :
                        $cutA (rs, .resume f b is t, env, s) = $resume := rfl))
  let cutB := nm "_cutB"
  let mkB := nm "_cutB_mk"
  let tests := vb.entry :: ((sh.sites.map vb.retOf).eraseDups.toArray.qsort (· < ·)).toList
  let tx ← orChain (← tests.mapM fun i => `(x.1 == $(nlit i)))
  let tb ← orChain (← tests.mapM fun i => `(b == $(nlit i)))
  elab1 (← `(command| def $cutB : Nat × EVM.Stack × State → Bool := fun x => $tx))
  elab1 (← `(command| theorem $mkB (b : Nat) (st : EVM.Stack) (s : State) :
                          $cutB (b, st, s) = ($tb) := rfl))
  let unf ← simpLemmas [cutAe, cutAr, mkB]
  -- The frame relation.
  let mut ctors := #[]
  for s in sh.outer ++ sh.sites do
    let c := sid (short s)
    let rb ← W (vb.retOf s)
    if sh.outer.contains s then
      let bs := #[← explicitB "c" ENV, ← explicitB "junk" STK, ← explicitB "hb" (← `(junk.length ≤ $BOUNDt))]
      let ty ← `($Fr [$(← frame s (v "c"))] $rb ($(← meBelow s "c" (v "L") (v "junk"))))
      ctors := ctors.push (← `(Lean.Parser.Command.ctor| | $c:ident $bs:bracketedBinder* : $ty))
    else
      let bs := #[← explicitB "c" ENV, ← explicitB "rs" LIST, ← explicitB "L" WD, ← explicitB "T" STK,
        ← explicitB "hb" (← bnd (v "T") (envw "c" mp)), ← explicitB "t" (← `($Fr rs L T))]
      let ty ← `($Fr ($(← frame s (v "c")) :: rs) $rb ($(← meBelow s "c" (v "L") (v "T"))))
      ctors := ctors.push (← `(Lean.Parser.Command.ctor| | $c:ident $bs:bracketedBinder* : $ty))
  elab1 (← `(command| inductive $Fr : List MIR.Lowered.Return → EvmRules.Word → EVM.Stack → Prop $[$ctors]*))
  -- The relations.
  let sv : List (String × Term) := [("rs", LIST), ("env", ENV), ("s", ST)]
  let tv : List (String × Term) := [("L", WD), ("T", STK)]
  let initA ← `(([], .enter $Aentry 0 0, fun _ => 0, MIR.Lowered.Module.startState $A (State.initial call)))
  let initB ← `((0, [], State.initial call))
  let initRel : Rel := { srcVars := [], tgtVars := [], src := initA, tgt := initB, conds := [], isInit := true }
  let entryRel : Rel := {
    srcVars := sv, tgtVars := tv
    src := ← `((rs, .enter $Ft 0 0, env, s))
    tgt := ← `(($(nlit vb.entry), $(← meEntry "env" (v "L") (v "T")), s))
    conds := [← bnd (v "T") (envw "env" mp), ← `($Fr rs L T)] }
  let mut resumeRels := #[]
  for s in sh.sites do
    let some d := dstOf fa s | refuse ⟨s!"{pass}: a recursive call whose result no value binds"⟩
    resumeRels := resumeRels.push ({
      srcVars := sv, tgtVars := tv
      src := ← `((rs, $(← resumePos s), env, s))
      tgt := ← `(($(nlit (vb.retOf s)), ($(envw "env" d)) :: $(← meBelow s "env" (v "L") (v "T")), s))
      conds := [← bnd (v "T") (envw "env" mp), ← `($Fr rs L T)] } : Rel)
  let allRels : List Rel := initRel :: entryRel :: resumeRels.toList
  let bodies ← allRels.toArray.mapM fun r => do
    let inner ← conj ([← `(x = $(r.src)), ← `(x' = $(r.tgt))] ++ r.conds)
    let b ← exs (r.srcVars ++ r.tgtVars) inner
    `(fun x x' => $b)
  elab1 (← `(command| def $rels (call : Call) : List (MIR.Lowered.Frame → Nat × EVM.Stack × State → Prop) :=
                        [$bodies,*]))
  -- Relation lemmas.
  let m1 ← memProof 1
  let mut mkOuter := #[]
  for (s, n) in sh.outer.zipIdx do
    let name := nm s!"_mkO{n}"
    mkOuter := mkOuter.push name
    let tl ← meBelow s "c" (v "L") (v "junk")
    let tgt ← `(($(nlit vb.entry), $(← meEntry "env" (← `(($(← W (vb.retOf s))))) (← `(($tl)))), s))
    let hc ← conj [← `(y = $tgt), ← bnd (← `(($tl))) (envw "env" mp), ← `(junk.length ≤ $BOUNDt)]
    let h ← exs [("junk", STK)] hc
    let bs := #[← implicitB "call" (← `(Call)), ← implicitB "c" ENV, ← implicitB "env" ENV,
      ← implicitB "s" ST, ← implicitB "y" CB, ← explicitB "h" h]
    let fr ← frame s (v "c")
    let ctor := ctorOf s
    elab1 (← `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q ([$fr], .enter $Ft 0 0, env, s) y := by
                          obtain ⟨junk, hy, hb, hj⟩ := h
                          exact rel_mem ($m1) ⟨_, env, s, _, _, rfl, hy, hb, $ctor c junk hj⟩))
  let mut mkCall := #[]
  for (s, n) in sh.sites.zipIdx do
    let name := nm s!"_mkC{n}"
    mkCall := mkCall.push name
    let tl ← meBelow s "c" (v "L") (v "T")
    let tgt ← `(($(nlit vb.entry), $(← meEntry "env" (← `(($(← W (vb.retOf s))))) (← `(($tl)))), s))
    let hc ← conj [← `(y = $tgt), ← bnd (v "T") (envw "c" mp), ← bnd (← `(($tl))) (envw "env" mp)]
    let bs := #[← implicitB "call" (← `(Call)), ← implicitB "rs" LIST, ← implicitB "L" WD, ← implicitB "T" STK,
      ← explicitB "hF" (← `($Fr rs L T)), ← implicitB "c" ENV, ← implicitB "env" ENV,
      ← implicitB "s" ST, ← implicitB "y" CB, ← explicitB "h" hc]
    let fr ← frame s (v "c")
    let ctor := ctorOf s
    elab1 (← `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q ($fr :: rs, .enter $Ft 0 0, env, s) y := by
                          obtain ⟨hy, hb, hn⟩ := h
                          exact rel_mem ($m1) ⟨_, env, s, _, _, rfl, hy, hn, $ctor c rs L T hb hF⟩))
  let mut mkResume := #[]
  for (s, n) in sh.sites.zipIdx do
    let name := nm s!"_mkR{n}"
    mkResume := mkResume.push name
    let r := resumeRels[n]!
    let mi ← memProof (2 + n)
    let hc ← conj [← `(y = $(r.tgt)), r.conds[0]!]
    let bs := #[← implicitB "call" (← `(Call)), ← implicitB "rs" LIST, ← implicitB "L" WD, ← implicitB "T" STK,
      ← explicitB "hF" (← `($Fr rs L T)), ← implicitB "env" ENV, ← implicitB "s" ST, ← implicitB "y" CB,
      ← explicitB "h" hc]
    elab1 (← `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q $(r.src) y := by
                          obtain ⟨hy, hb⟩ := h
                          exact rel_mem ($mi) ⟨rs, env, s, L, T, rfl, hy, hb, hF⟩))
  -- Segments.
  let segRel ← `(SegRel Agree (fun y y' => ∃ Q ∈ $rels call, Q y y'))
  let hbT : NumLit := Syntax.mkNumLit (toString heartbeats)
  let mut segs := #[]
  for (r, n) in allRels.zipIdx do
    let name := nm s!"_seg{n}"
    segs := segs.push name
    let mut bs := #[← explicitB "o" (← `(Oracle)), ← explicitB "call" (← `(Call))]
    for (x, t) in r.srcVars ++ r.tgtVars do bs := bs.push (← explicitB x t)
    for (c, i) in r.conds.zipIdx do bs := bs.push (← explicitB s!"h{i}" c)
    let ty ← `(∃ k, $segRel
                  (seg (MIR.Lowered.moduleBlock o call $A) $cutA k $(r.src))
                  (seg (EVM.Program.block o call $B) $cutB $(nlit fuelB) $(r.tgt)))
    let mut tacs : Array (TSyntax `tactic) := #[← `(tactic| refine ⟨$(nlit fuelA), ?_⟩)]
    if r.isInit then
      let ms := mkOuter
      tacs := tacs.push (← `(tactic| rec_seg [$unf,*] [$ms,*]))
    else
      let hF := sid s!"h{r.conds.length - 1}"
      let mut calls : Array Ident := #[]
      for (mk, m) in mkCall.toList.zipIdx do
        let cm := sid s!"c{m}"
        tacs := tacs.push (← `(tactic| have $cm:ident := @$mk call _ _ _ $hF))
        calls := calls.push cm
      let mut alts := #[]
      for s in sh.outer do
        let pat := #[sid "c", sid "junk", sid "hj"]
        let c := sid (short s)
        let seq ← tacSeq #[← `(tactic| rec_seg [$unf,*] [$calls,*])]
        alts := alts.push (← `(Lean.Parser.Tactic.inductionAlt| | $c:ident $[$pat:ident]* => $seq))
      for (s, m) in sh.sites.zipIdx do
        let pat := #[sid "c", sid "rs0", sid "L0", sid "T0", sid "hb", sid "t"]
        let c := sid (short s)
        let mkr := mkResume[m]!
        let cb := calls.push (sid "b0")
        let seq ← tacSeq #[← `(tactic| have b0 := @$mkr call _ _ _ t), ← `(tactic| rec_seg [$unf,*] [$cb,*])]
        alts := alts.push (← `(Lean.Parser.Tactic.inductionAlt| | $c:ident $[$pat:ident]* => $seq))
      tacs := tacs.push (← `(tactic| cases $hF:ident with $alts:inductionAlt*))
    let seq ← tacSeq tacs
    elab1 (← `(command| set_option maxHeartbeats $hbT in
                          theorem $name $bs:bracketedBinder* : $ty := by $seq))
  let segsName := nm "_segments"
  let mut caseTacs : Array (TSyntax `tactic) := #[]
  for (r, n) in allRels.zipIdx do
    let vs := (r.srcVars ++ r.tgtVars).map (·.1)
    let hs := (List.range r.conds.length).map (s!"h{·}")
    let pat : Array Ident := (vs.map sid).toArray ++ #[sid "rfl", sid "rfl"] ++ (hs.map sid).toArray
    let args : Array Term := (vs ++ hs).toArray.map v
    let segN := segs[n]!
    let seq ← tacSeq #[← `(tactic| obtain ⟨$[$pat:ident],*⟩ := holds), ← `(tactic| exact $segN o call $args*)]
    caseTacs := caseTacs.push (← `(tactic| · $seq))
  let alts ← rcasesAlts allRels.length
  let tacs : Array (TSyntax `tactic) := #[← `(tactic| intro P mem x x' holds),
    ← `(tactic| simp only [$rels:ident, List.mem_cons, List.not_mem_nil, or_false] at mem),
    ← `(tactic| rcases mem with $alts:rcasesPatMed)] ++ caseTacs
  let seq ← tacSeq tacs
  elab1 (← `(command| theorem $segsName (o : Oracle) (call : Call) :
                        ∀ P ∈ $rels call, ∀ x x', P x x' → ∃ k, $segRel
                          (seg (MIR.Lowered.moduleBlock o call $A) $cutA k x)
                          (seg (EVM.Program.block o call $B) $cutB $(nlit fuelB) x') := by $seq))
  let simName := nm "_sim"
  let m0 ← memProof 0
  let fb := nlit fuelB
  let segApp ← `($segsName o call P m x x' hP)
  elab1 (← `(command|
    def $simName (o : Oracle) :
        CutPoint.LayerSim MIR.Lowered.moduleLayer EVM.Program.layer o $A $B anyCall where
      σ := MIR.Lowered.Frame
      τ := Nat × EVM.Stack × State
      step call := MIR.Lowered.moduleBlock o call $A
      step' call := EVM.Program.block o call $B
      init call := ([], .enter $Aentry 0 0, fun _ => 0, MIR.Lowered.Module.startState $A (State.initial call))
      init' call := (0, [], State.initial call)
      runs _ _ := rfl
      runs' _ _ := rfl
      cut := $cutA
      cut' := $cutB
      Rel call := fun x x' => ∃ P ∈ $rels call, P x x'
      start _ _ := ⟨_, $m0, rfl, rfl⟩
      sim call _ := CutPoint.Sim.of_each fun P m x x' hP =>
        match $segApp:term with | ⟨k, s⟩ => ⟨k, $fb, s⟩))
  let bndName := nm "_bounded"
  elab1 (← `(command|
    theorem $bndName (o : Oracle) (call : Call) :
        CutPoint.BoundedSim (MIR.Lowered.moduleBlock o call $A) $cutA
          (EVM.Program.block o call $B) $cutB Agree
          (fun x x' => ∃ P ∈ $rels call, P x x') $fb :=
      fun x x' ⟨P, m, h⟩ => $segsName o call P m x x' h))


/-! ## The lowered MIR to lowered MIR stage -/

/-- The declarations of the stage from `A` to `B`, both lowered MIR, after the module header. -/
def emitMM (A B : Ident) (p : String) (sh : Shape) (fa fb : MirModule) (faVal fbVal : Expr)
    (fuelA fuelB : Nat) (heartbeats : Nat) (pass : String) : CommandElabM Unit := do
  let ST ← `(State)
  let ENV ← `(MIR.Lowered.Env)
  let LIST ← `(List MIR.Lowered.Return)
  let CB ← `(MIR.Lowered.Frame)
  let nm (s : String) := sid (p ++ s)
  let Fr := nm "_Fr"
  let rels := nm "_rels"
  let Ft := nlit sh.F
  let names : List (Site × String) :=
    (sh.sites.zipIdx.map fun (s, n) => (s, s!"r{n}")) ++ (sh.outer.zipIdx.map fun (s, n) => (s, s!"o{n}"))
  let short (s : Site) : String := ((names.find? (·.1 == s)).map (·.2)).getD "?"
  let ctorOf (s : Site) : Ident := mkIdent (Name.mkStr (Name.mkSimple (p ++ "_Fr")) (short s))
  let v (x : String) : Term := sid x
  let envw (env : String) (i : Nat) : Term := Unhygienic.run `($(sid env) $(nlit i))
  let eqT (lhsEnv rhsEnv : String) (x y : Nat) : CommandElabM Term :=
    `($(envw lhsEnv y) = $(envw rhsEnv x))
  let frameOf (m : MirModule) (mv : Expr) (s : Site) (env : Term) : CommandElabM Term := do
    let (f, b, k) := s
    let fn := m.functions[f]!
    let (rest, term) ← restAndTerm mv fn s
    let dst ← match (callSite? fn b k).bind (·.dst) with
      | some d => `((some $(nlit d)))
      | none => `(none)
    `(⟨$(nlit f), $(nlit b), $dst, $rest, $term, $env, [], none⟩)
  let fra (s : Site) (env : Term) := frameOf fa faVal s env
  let frb (s : Site) (env : Term) := frameOf fb fbVal s env
  let resumePos (m : MirModule) (mv : Expr) (s : Site) : CommandElabM Term := do
    let (f, b, _) := s
    let (rest, term) ← restAndTerm mv m.functions[f]! s
    `(MIR.Lowered.Pos.resume $(nlit f) $(nlit b) $rest ($term))
  let live (s : Site) : List Nat :=
    sortNub (liveAfterCall fa.functions[s.1]! s ++ liveAfterCall fb.functions[s.1]! s)
  let par := (fa.functions[sh.F]!.params.zip fb.functions[sh.F]!.params)
  let elab1 (c : TSyntax `command) : CommandElabM Unit := elabCommand c
  -- Cut tests.
  let enter ← `((f == $Ft && b == 0))
  let resBlocks := (sh.sites.map (·.2.1)).eraseDups.toArray.qsort (· < ·) |>.toList
  let res ← orChain (← resBlocks.mapM fun blk => `(b == $(nlit blk)))
  let resume ← `((f == $Ft && ($res)))
  let mirCut (side : String) : CommandElabM (Ident × Ident × Ident) := do
    let cut := nm s!"_cut{side}"
    let ce := nm s!"_cut{side}_enter"
    let cr := nm s!"_cut{side}_resume"
    elab1 (← `(command| def $cut : MIR.Lowered.Frame → Bool := fun x =>
                          match x.2.1 with
                          | .enter f _ b => $enter
                          | .resume f b .. => $resume))
    elab1 (← `(command| theorem $ce (rs : List MIR.Lowered.Return) (f p b : Nat) (env : MIR.Lowered.Env) (s : State) :
                          $cut (rs, .enter f p b, env, s) = $enter := rfl))
    elab1 (← `(command| theorem $cr (rs : List MIR.Lowered.Return) (f b : Nat) (is : List MIR.Lowered.Inst) (t : MIR.Lowered.Terminator) (env : MIR.Lowered.Env) (s : State) :
                          $cut (rs, .resume f b is t, env, s) = $resume := rfl))
    return (cut, ce, cr)
  let (cutA, cAe, cAr) ← mirCut "A"
  let (cutB, cBe, cBr) ← mirCut "B"
  let unf ← simpLemmas [cAe, cAr, cBe, cBr]
  -- The frame relation.
  let mut ctors := #[]
  for s in sh.outer ++ sh.sites do
    let c := sid (short s)
    let eqs ← (live s).toArray.zipIdx.mapM fun (x, i) => do explicitB s!"h{i}" (← eqT "c'" "c" x x)
    if sh.outer.contains s then
      let bs := #[← explicitB "c" ENV, ← explicitB "c'" ENV] ++ eqs
      let ty ← `($Fr [$(← fra s (v "c"))] [$(← frb s (v "c'"))])
      ctors := ctors.push (← `(Lean.Parser.Command.ctor| | $c:ident $bs:bracketedBinder* : $ty))
    else
      let bs := #[← explicitB "c" ENV, ← explicitB "c'" ENV, ← explicitB "rs" LIST, ← explicitB "rs'" LIST] ++ eqs ++
        #[← explicitB "t" (← `($Fr rs rs'))]
      let ty ← `($Fr ($(← fra s (v "c")) :: rs) ($(← frb s (v "c'")) :: rs'))
      ctors := ctors.push (← `(Lean.Parser.Command.ctor| | $c:ident $bs:bracketedBinder* : $ty))
  elab1 (← `(command| inductive $Fr : List MIR.Lowered.Return → List MIR.Lowered.Return → Prop $[$ctors]*))
  -- The relations.
  let sv : List (String × Term) := [("rs", LIST), ("env", ENV), ("s", ST)]
  let tv : List (String × Term) := [("rs'", LIST), ("env'", ENV)]
  let initA ← `(([], .enter $(mkIdent (A.getId ++ `entry)) 0 0, fun _ => 0, MIR.Lowered.Module.startState $A (State.initial call)))
  let initB ← `(([], .enter $(mkIdent (B.getId ++ `entry)) 0 0, fun _ => 0, MIR.Lowered.Module.startState $B (State.initial call)))
  let initRel : Rel := { srcVars := [], tgtVars := [], src := initA, tgt := initB, conds := [], isInit := true }
  let parEqs ← par.mapM fun (x, y) => eqT "env'" "env" x y
  let entryRel : Rel := {
    srcVars := sv, tgtVars := tv
    src := ← `((rs, .enter $Ft 0 0, env, s))
    tgt := ← `((rs', .enter $Ft 0 0, env', s))
    conds := parEqs ++ [← `($Fr rs rs')] }
  let mut resumeRels := #[]
  for s in sh.sites do
    let d := dstOf fa s
    let xs := sortNub (live s ++ d.toList)
    resumeRels := resumeRels.push ({
      srcVars := sv, tgtVars := tv
      src := ← `((rs, $(← resumePos fa faVal s), env, s))
      tgt := ← `((rs', $(← resumePos fb fbVal s), env', s))
      conds := (← xs.mapM fun x => eqT "env'" "env" x x) ++ [← `($Fr rs rs')] } : Rel)
  let allRels : List Rel := initRel :: entryRel :: resumeRels.toList
  let bodies ← allRels.toArray.mapM fun r => do
    let inner ← conj ([← `(x = $(r.src)), ← `(x' = $(r.tgt))] ++ r.conds)
    let b ← exs (r.srcVars ++ r.tgtVars) inner
    `(fun x x' => $b)
  elab1 (← `(command| def $rels (call : Call) : List (MIR.Lowered.Frame → MIR.Lowered.Frame → Prop) :=
                        [$bodies,*]))
  -- Relation lemmas.
  let m1 ← memProof 1
  let hp : Array Ident := (List.range par.length).toArray.map (fun i => sid s!"hp{i}")
  let mut mkOuter := #[]
  for (s, n) in sh.outer.zipIdx do
    let name := nm s!"_mkO{n}"
    mkOuter := mkOuter.push name
    let lv := live s
    let hc : Array Ident := (List.range lv.length).toArray.map (fun i => sid s!"hc{i}")
    let concl ← conj ([← `(y = ([$(← frb s (v "c'"))], .enter $Ft 0 0, env', s))] ++ parEqs ++
      (← lv.mapM fun x => eqT "c'" "c" x x))
    let h ← exs [("c'", ENV), ("env'", ENV)] concl
    let bs := #[← implicitB "call" (← `(Call)), ← implicitB "c" ENV, ← implicitB "env" ENV,
      ← implicitB "s" ST, ← implicitB "y" CB, ← explicitB "h" h]
    let fr ← fra s (v "c")
    let ctor := ctorOf s
    let pat : Array Ident := #[sid "c'", sid "env'", sid "hy"] ++ hp ++ hc
    let hcT : Array Term := hc.map (·)
    let last ← `($ctor c c' $hcT*)
    let args : Array Term := #[← `(_), v "env", v "s", ← `(_), v "env'", ← `(rfl), v "hy"] ++ hp.map (·) ++ #[last]
    elab1 (← `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q ([$fr], .enter $Ft 0 0, env, s) y := by
                          obtain ⟨$[$pat:ident],*⟩ := h
                          exact rel_mem ($m1) ⟨$args,*⟩))
  let mut mkCall := #[]
  for (s, n) in sh.sites.zipIdx do
    let name := nm s!"_mkC{n}"
    mkCall := mkCall.push name
    let lv := live s
    let hc : Array Ident := (List.range lv.length).toArray.map (fun i => sid s!"hc{i}")
    let concl ← conj ([← `(y = ($(← frb s (v "c'")) :: rs', .enter $Ft 0 0, env', s))] ++ parEqs ++
      (← lv.mapM fun x => eqT "c'" "c" x x))
    let h ← exs [("c'", ENV), ("env'", ENV)] concl
    let bs := #[← implicitB "call" (← `(Call)), ← implicitB "rs" LIST, ← implicitB "rs'" LIST,
      ← explicitB "hF" (← `($Fr rs rs')), ← implicitB "c" ENV, ← implicitB "env" ENV,
      ← implicitB "s" ST, ← implicitB "y" CB, ← explicitB "h" h]
    let fr ← fra s (v "c")
    let ctor := ctorOf s
    let pat : Array Ident := #[sid "c'", sid "env'", sid "hy"] ++ hp ++ hc
    let hcT : Array Term := hc.map (·)
    let last ← `($ctor c c' rs rs' $hcT* hF)
    let args : Array Term := #[← `(_), v "env", v "s", ← `(_), v "env'", ← `(rfl), v "hy"] ++ hp.map (·) ++ #[last]
    elab1 (← `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q ($fr :: rs, .enter $Ft 0 0, env, s) y := by
                          obtain ⟨$[$pat:ident],*⟩ := h
                          exact rel_mem ($m1) ⟨$args,*⟩))
  let mut mkResume := #[]
  for (s, n) in sh.sites.zipIdx do
    let name := nm s!"_mkR{n}"
    mkResume := mkResume.push name
    let r := resumeRels[n]!
    let mi ← memProof (2 + n)
    let k := r.conds.length - 1
    let concl ← conj ([← `(y = $(r.tgt))] ++ r.conds.take k)
    let h ← exs [("env'", ENV)] concl
    let hs : Array Ident := (List.range k).toArray.map (fun i => sid s!"h{i}")
    let bs := #[← implicitB "call" (← `(Call)), ← implicitB "rs" LIST, ← implicitB "rs'" LIST,
      ← explicitB "hF" (← `($Fr rs rs')), ← implicitB "env" ENV, ← implicitB "s" ST, ← implicitB "y" CB,
      ← explicitB "h" h]
    let pat : Array Ident := #[sid "env'", sid "hy"] ++ hs
    let args : Array Term := #[v "rs", v "env", v "s", v "rs'", v "env'", ← `(rfl), v "hy"] ++ hs.map (·) ++ #[v "hF"]
    elab1 (← `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q $(r.src) y := by
                          obtain ⟨$[$pat:ident],*⟩ := h
                          exact rel_mem ($mi) ⟨$args,*⟩))
  -- Segments.
  let segRel ← `(SegRel Agree (fun y y' => ∃ Q ∈ $rels call, Q y y'))
  let hbT : NumLit := Syntax.mkNumLit (toString heartbeats)
  let mut segs := #[]
  for (r, n) in allRels.zipIdx do
    let name := nm s!"_seg{n}"
    segs := segs.push name
    let mut bs := #[← explicitB "o" (← `(Oracle)), ← explicitB "call" (← `(Call))]
    for (x, t) in r.srcVars ++ r.tgtVars do bs := bs.push (← explicitB x t)
    for (c, i) in r.conds.zipIdx do bs := bs.push (← explicitB s!"h{i}" c)
    let ty ← `(∃ k, $segRel
                  (seg (MIR.Lowered.moduleBlock o call $A) $cutA k $(r.src))
                  (seg (MIR.Lowered.moduleBlock o call $B) $cutB $(nlit fuelB) $(r.tgt)))
    let mut tacs : Array (TSyntax `tactic) := #[← `(tactic| refine ⟨$(nlit fuelA), ?_⟩)]
    if r.isInit then
      let ms := mkOuter
      tacs := tacs.push (← `(tactic| rec_seg [$unf,*] [$ms,*]))
    else
      let hF := sid s!"h{r.conds.length - 1}"
      let mut calls : Array Ident := #[]
      for (mk, m) in mkCall.toList.zipIdx do
        let cm := sid s!"c{m}"
        tacs := tacs.push (← `(tactic| have $cm:ident := @$mk call _ _ $hF))
        calls := calls.push cm
      let mut alts := #[]
      for s in sh.outer do
        let pat := #[sid "c", sid "c'"] ++ (List.range (live s).length).toArray.map (fun i => sid s!"e{i}")
        let c := sid (short s)
        let seq ← tacSeq #[← `(tactic| rec_seg [$unf,*] [$calls,*])]
        alts := alts.push (← `(Lean.Parser.Tactic.inductionAlt| | $c:ident $[$pat:ident]* => $seq))
      for (s, m) in sh.sites.zipIdx do
        let pat := #[sid "c", sid "c'", sid "rs0", sid "rs0'"] ++
          (List.range (live s).length).toArray.map (fun i => sid s!"e{i}") ++ #[sid "t"]
        let c := sid (short s)
        let mkr := mkResume[m]!
        let cb := calls.push (sid "b0")
        let seq ← tacSeq #[← `(tactic| have b0 := @$mkr call _ _ t), ← `(tactic| rec_seg [$unf,*] [$cb,*])]
        alts := alts.push (← `(Lean.Parser.Tactic.inductionAlt| | $c:ident $[$pat:ident]* => $seq))
      tacs := tacs.push (← `(tactic| cases $hF:ident with $alts:inductionAlt*))
    let seq ← tacSeq tacs
    elab1 (← `(command| set_option maxHeartbeats $hbT in
                          theorem $name $bs:bracketedBinder* : $ty := by $seq))
  let segsName := nm "_segments"
  let mut caseTacs : Array (TSyntax `tactic) := #[]
  for (r, n) in allRels.zipIdx do
    let vs := (r.srcVars ++ r.tgtVars).map (·.1)
    let hs := (List.range r.conds.length).map (s!"h{·}")
    let pat : Array Ident := (vs.map sid).toArray ++ #[sid "rfl", sid "rfl"] ++ (hs.map sid).toArray
    let args : Array Term := (vs ++ hs).toArray.map v
    let segN := segs[n]!
    let seq ← tacSeq #[← `(tactic| obtain ⟨$[$pat:ident],*⟩ := holds), ← `(tactic| exact $segN o call $args*)]
    caseTacs := caseTacs.push (← `(tactic| · $seq))
  let alts ← rcasesAlts allRels.length
  let tacs : Array (TSyntax `tactic) := #[← `(tactic| intro P mem x x' holds),
    ← `(tactic| simp only [$rels:ident, List.mem_cons, List.not_mem_nil, or_false] at mem),
    ← `(tactic| rcases mem with $alts:rcasesPatMed)] ++ caseTacs
  let seq ← tacSeq tacs
  elab1 (← `(command| theorem $segsName (o : Oracle) (call : Call) :
                        ∀ P ∈ $rels call, ∀ x x', P x x' → ∃ k, $segRel
                          (seg (MIR.Lowered.moduleBlock o call $A) $cutA k x)
                          (seg (MIR.Lowered.moduleBlock o call $B) $cutB $(nlit fuelB) x') := by $seq))
  let simName := nm "_sim"
  let m0 ← memProof 0
  let fb := nlit fuelB
  let segApp ← `($segsName o call P m x x' hP)
  let Ae := mkIdent (A.getId ++ `entry)
  let Be := mkIdent (B.getId ++ `entry)
  elab1 (← `(command|
    def $simName (o : Oracle) :
        CutPoint.LayerSim MIR.Lowered.moduleLayer MIR.Lowered.moduleLayer o $A $B anyCall where
      σ := MIR.Lowered.Frame
      τ := MIR.Lowered.Frame
      step call := MIR.Lowered.moduleBlock o call $A
      step' call := MIR.Lowered.moduleBlock o call $B
      init call := ([], .enter $Ae 0 0, fun _ => 0, MIR.Lowered.Module.startState $A (State.initial call))
      init' call := ([], .enter $Be 0 0, fun _ => 0, MIR.Lowered.Module.startState $B (State.initial call))
      runs _ _ := rfl
      runs' _ _ := rfl
      cut := $cutA
      cut' := $cutB
      Rel call := fun x x' => ∃ P ∈ $rels call, P x x'
      start _ _ := ⟨_, $m0, rfl, rfl⟩
      sim call _ := CutPoint.Sim.of_each fun P m x x' hP =>
        match $segApp:term with | ⟨k, s⟩ => ⟨k, $fb, s⟩))
  let bndName := nm "_bounded"
  elab1 (← `(command|
    theorem $bndName (o : Oracle) (call : Call) :
        CutPoint.BoundedSim (MIR.Lowered.moduleBlock o call $A) $cutA
          (MIR.Lowered.moduleBlock o call $B) $cutB Agree
          (fun x x' => ∃ P ∈ $rels call, P x x') $fb :=
      fun x x' ⟨P, m, h⟩ => $segsName o call P m x x' h))

/-! ## The command -/

/-- Read the run's JSON input. -/
def readInput (path : System.FilePath) : CommandElabM Input := do
  let txt ← IO.FS.readFile path
  match Json.parse txt >>= fromJson? with
  | .ok i => pure i
  | .error e => throwError "{path}: {e}"

/-- The fuel bound of a stage: each block entered at most once between two cut points, and for
lowered MIR each call's resume. -/
def fuelOf (side : Side) (n : Name) : CommandElabM Nat := do
  match side with
  | .evm => return (← evalEvm n).blocks.length + 1
  | .mir =>
    let m ← evalMir n
    return m.functions.foldl (fun acc f => acc + f.blocks.length + (mirCalls f).length) 0 + 2

/-- The inference and declarations of the stage from `a` to `b`, on the exporter's `input`. -/
def stageCmdOf (A B S : Ident) (input : Input) (heartbeats : Nat) : CommandElabM Unit := do
  -- The segment proofs' heartbeats, never above the request's limit.
  let heartbeats ← Certify.Loop.heartbeatBudget heartbeats
  let a ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo A
  let b ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo B
  let s0 ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo S
  let p := b.getString!
  let pass := input.passOf p
  let ka ← sideOf a
  let kb ← sideOf b
  let stage0 ← evalMir s0
  let sh ← liftInfer (shape pass stage0 input.names)
  for (side, n) in [(ka, a), (kb, b)] do
    if side == .mir then
      let m ← evalMir n
      if (← liftInfer (shape pass m input.names)) != sh then
        refuse ⟨s!"{pass}: the recursion's call sites differ across the pass"⟩
  if kb != .mir && input.schedule.isNone then
    refuse ⟨s!"{pass}: no Schedule.json from the exporter"⟩
  let viewOf (n : Name) : CommandElabM EvmView := do
    let d := n.getString!
    let some ids := input.idsOf? d | refuse ⟨s!"{pass}: no block numbers of {d}"⟩
    let prog ← evalEvm n
    unless ids.length == prog.blocks.length do
      refuse ⟨s!"{pass}: the block numbers of {d} do not match its blocks"⟩
    liftInfer (EvmView.make pass ids input.schedule.get! sh)
  let va? ← if ka == .evm then some <$> viewOf a else pure none
  let vb? ← if kb == .evm then some <$> viewOf b else pure none
  let (mp?, w) ← liftInfer (measure pass ([va?, vb?].filterMap id) sh)
  let fuelA ← fuelOf ka a
  let fuelB ← fuelOf kb b
  match va?, vb?, mp? with
  | some va, some vb, some mp =>
    unless va.entryLayout == vb.entryLayout do
      refuse ⟨s!"{pass}: the recursive function's entry layout differs across the pass"⟩
    emitEE A B p sh va vb mp w fuelA fuelB heartbeats
  | none, some vb, some mp =>
    let fa ← evalMir a
    let some faVal := (← getConstInfo a).value? | throwError "{a} has no value"
    emitME A B p sh fa faVal vb mp w fuelA fuelB heartbeats pass
  | none, none, _ =>
    let fa ← evalMir a
    let fb ← evalMir b
    if fa.functions[sh.F]!.params.length != fb.functions[sh.F]!.params.length then
      refuse ⟨s!"{pass}: the recursive function's parameters differ across the pass"⟩
    let some faVal := (← getConstInfo a).value? | throwError "{a} has no value"
    let some fbVal := (← getConstInfo b).value? | throwError "{b} has no value"
    emitMM A B p sh fa fb faVal fbVal fuelA fuelB heartbeats pass
  | _, _, _ =>
    refuse ⟨s!"{pass}: an EVM IR to lowered MIR stage is outside this slice"⟩

/-- The inference and declarations of the stage from `a` to `b`, on the input file `inputPath`. -/
def stageCmd (A B S : Ident) (inputPath : String) (heartbeats : Nat) : CommandElabM Unit := do
  stageCmdOf A B S (← readInput inputPath) heartbeats

/-- `certify_rec_cuts A B S "run.json" N?`: the cut-point proof of the stage from `A` to `B` of a
module with one self-recursive function whose first lowered MIR stage is `S`; `N` is the segment
proofs' heartbeats (2000000 by default; never above the limit in force). -/
syntax (name := certifyRecCuts) "certify_rec_cuts " ident ppSpace ident ppSpace ident ppSpace str
  (ppSpace num)? : command

@[command_elab certifyRecCuts] def elabCertifyRecCuts : CommandElab := fun stx => do
  match stx with
  | `(certify_rec_cuts $a $b $s $i $[$h]?) =>
    stageCmd a b s i.getString ((h.map (·.getNat)).getD 2000000)
  | _ => throwUnsupportedSyntax

end Certify.Rec.Cuts
