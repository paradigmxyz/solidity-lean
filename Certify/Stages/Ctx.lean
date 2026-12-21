import Certify.Stages.Infer

/-! # The certificate of the checker with contexts and gas, inferred

`inferCtx` computes the `AssembleCtx.CtxCert` that `AssembleCtxGas.checkXL` needs for a final
EVM IR whose internal functions are entered at several stack heights: one context per distinct
entry labels a flow analysis from block 0 reaches, with its lowest and highest entry heights and
entry types, and the context every successor enters in. `ctxGas` then gives the certificate the
published statement's checker with contexts and gas takes: the blocks of `F` (outside the
fragment, unreached by the statement's calls) cost nothing, and the memory bound is the one the
checked blocks reach at constant offsets.

This is the inference the driver ran in Python (solar's tools/certify/asm_ctxl.py, with
gen_ctxgas.py's adjustments), ported so that its certificates are the same values. Untrusted:
the kernel's evaluation of the checker re-derives every claim. -/

namespace Certify.Stages

/-- Which blocks a word on the stack may be the label of, when it is a label. -/
abbrev Lab := Option (List Nat)

/-- One context of a block, as data (`AssembleCtx.Ctx`). -/
structure CtxData where
  need : Nat
  max : Nat
  types : List Ty
  labs : List Lab
  succ : List (Nat × Nat)
  rets : List Nat
  deriving Repr, BEq, Inhabited

/-- The certificate with contexts, as data (`AssembleCtx.CtxCert`): the base certificate's fields
(its `needs` empty) and each block's contexts. `top = none` is `2 ^ 140`. -/
structure CtxCertData where
  offsets : List Nat
  top : Option Nat
  turned : List Nat
  costs : List Nat
  rets : List Nat
  env : Bool
  reads : Bool
  calls : Bool
  ctxs : List (List CtxData)
  deriving Repr, BEq, Inhabited

/-- Effects that leave no result (`AssembleCtxTrack.pushesE`). -/
def noPush : List String := ["mstore", "mstore8", "sstore", "tstore", "calldatacopy", "mcopy",
  "codecopy", "returndatacopy"]

def swapFill {α} (xs : List α) (i : Nat) (fill : α) : List α :=
  let at_ := fun j => xs.getD j fill
  (List.range (max xs.length (i + 2))).map fun j =>
    if j == 0 then at_ (i + 1) else if j == i + 1 then at_ 0 else at_ j

def padTo {α} (xs : List α) (k : Nat) (fill : α) : List α :=
  if xs.length < k then xs ++ List.replicate (k - xs.length) fill else xs

/-- An exit of a block's run in a context: the block it enters, the height, types and labels. -/
structure CtxExit where
  target : Nat
  height : Nat
  types : List Ty
  labs : List Lab
  deriving Repr, BEq, Inhabited

/-- The run of block `b` from the context `(h, ty, labs)`: its exits and the labels it pushes. -/
def runCtx (blocks : Array (Array Tag)) (lay : Layout) (b : Nat) (h0 : Nat) (ty0 : List Ty)
    (labs0 : List Lab) : Except Failure (Array CtxExit × List Nat) := do
  let n := blocks.size
  let is := blocks[b]!
  let mut h := h0
  let mut ty := ty0
  let mut labs := labs0
  let mut exits : Array CtxExit := #[]
  let mut pushedL : List Nat := []
  let fail := fun (m : String) => (throw { kind := "context", block := some b, message := m } :
    Except Failure (Array CtxExit × List Nat))
  for k in [0:is.size] do
    let i := is[k]!
    let last := k + 1 == is.size
    let needs := fun (k : Nat) => h < k
    if lay.isTurned b && k + 2 == is.size then
      if needs 1 then return ← fail s!"block {b} needs 1 words at height {h}"
      let t1 := match i with | .jumpi t => t | _ => 0
      let t2 := match is[is.size - 1]! with | .jump t => t | _ => 0
      exits := (exits.push ⟨t1, h - 1, ty.drop 1, labs.drop 1⟩).push ⟨t2, h - 1, ty.drop 1, labs.drop 1⟩
      return (exits, pushedL)
    if last then
      match i with
      | .jump t => if t == b + 1 then
          exits := exits.push ⟨b + 1, h, ty, labs⟩
          return (exits, pushedL)
      | .stop => if b + 1 == n then return (exits, pushedL)
      | _ => pure ()
    match i with
    | .push _ =>
      h := h + 1; ty := some false :: ty; labs := none :: labs
    | .dup j =>
      if needs (j + 1) then return ← fail s!"block {b} needs {j + 1} words at height {h}"
      h := h + 1; ty := ty.getD j none :: ty; labs := (padTo labs (j + 1) none).getD j none :: labs
    | .swap j =>
      if needs (j + 2) then return ← fail s!"block {b} needs {j + 2} words at height {h}"
      ty := swapFill ty j none; labs := swapFill (padTo labs h none) j none
    | .stack "pop" =>
      if needs 1 then return ← fail s!"block {b} needs 1 words at height {h}"
      h := h - 1; ty := ty.drop 1; labs := labs.drop 1
    | .stack "returndatasize" =>
      h := h + 1; ty := some false :: ty; labs := none :: labs
    | .stack name =>
      let some (nd, _) := needOf name | return ← fail s!"block {b}: stack op {name} outside the fragment"
      if needs nd then return ← fail s!"block {b} needs {nd} words at height {h}"
      h := h - nd + 1; ty := some false :: ty.drop nd; labs := none :: labs.drop nd
    | .load =>
      if needs 1 then return ← fail s!"block {b} needs 1 words at height {h}"
      ty := some false :: ty.drop 1; labs := none :: labs.drop 1
    | .store =>
      if needs 2 then return ← fail s!"block {b} needs 2 words at height {h}"
      h := h - 2; ty := ty.drop 2; labs := labs.drop 2
    | .mem name => return ← fail s!"block {b}: memory op {name} outside the fragment"
    | .effect _ _ | .env _ _ | .log _ _ | .staticcall =>
      let (name, arity) := match i with
        | .log _ a => ("log", a)
        | .staticcall => ("staticcall", 6)
        | .env _ a => ("env", a)
        | .effect nm a => (nm, a)
        | _ => ("", 0)
      if needs arity then return ← fail s!"block {b} needs {arity} words at height {h}"
      if noPush.contains name || name == "log" then
        h := h - arity; ty := ty.drop arity; labs := labs.drop arity
      else
        h := h - arity + 1; ty := some false :: ty.drop arity; labs := none :: labs.drop arity
    | .jump t =>
      exits := exits.push ⟨t, h, ty, labs⟩
      return (exits, pushedL)
    | .jumpi t =>
      if needs 1 then return ← fail s!"block {b} needs 1 words at height {h}"
      h := h - 1; ty := ty.drop 1; labs := labs.drop 1
      exits := exits.push ⟨t, h, ty, labs⟩
    | .pushLabel t =>
      pushedL := pushedL ++ [t]
      h := h + 1; ty := some true :: ty; labs := some [t] :: labs
    | .jumpDyn =>
      if needs 1 then return ← fail s!"block {b} needs 1 words at height {h}"
      match labs.head? with
      | some (some ts) =>
        for t in ts do exits := exits.push ⟨t, h - 1, ty.drop 1, labs.drop 1⟩
        return (exits, pushedL)
      | _ => return ← fail s!"block {b}: a dynamic jump to an unknown word"
    | .stop | .ret | .revert => return (exits, pushedL)
    | _ => return ← fail s!"block {b}: {repr i} outside the fragment"
  exits := exits.push ⟨b + 1, h, ty, labs⟩
  return (exits, pushedL)

/-- A context as the analysis keeps it: lowest height, highest height, types and labels. -/
structure CtxEntry where
  need : Nat
  max : Nat
  types : List Ty
  labs : List Lab
  deriving Repr, BEq, Inhabited

/-- The types and labels of the top `h` words; labels sorted, no unknown label at the bottom. -/
def normCtx (ty : List Ty) (labs : List Lab) (h : Nat) : List Ty × List Lab :=
  let ty := (ty ++ List.replicate h none).take h
  let labs := (labs ++ List.replicate h none).take h
  let labs := (labs.reverse.dropWhile (·.isNone)).reverse
  (ty, labs.map (·.map fun l => l.mergeSort (· ≤ ·)))

def mergeCtx (a b : CtxEntry) : CtxEntry :=
  let need := min a.need b.need
  let types := (List.range need).map fun i =>
    let x := a.types.getD i none
    if x == b.types.getD i none then x else none
  { need, max := max a.max b.max, types, labs := a.labs }

/-- The contexts of the final EVM IR, the base certificate's fields and the flags. -/
def inferCtx (p : SolarTV.EVM.Program.Program) (code : Array Nat) : Except Failure CtxCertData := do
  let blocks := tags p
  let n := blocks.size
  let lay ← layout blocks code
  let mut ctxs : Array (Array CtxEntry) := Array.replicate n #[]
  if n > 0 then ctxs := ctxs.set! 0 #[⟨0, 0, [], []⟩]
  let mut succ : Std.HashMap (Nat × Nat) (List (Nat × Nat)) := {}
  let mut pushes : Std.HashMap (Nat × Nat) (List Nat) := {}
  let mut work : Array (Nat × Nat) := #[(0, 0)]
  let mut steps := 0
  while !work.isEmpty do
    steps := steps + 1
    if steps > 100000 then throw { kind := "context", message := "the contexts do not settle" }
    let (b, j) := work.back!
    work := work.pop
    let cur := ctxs[b]![j]!
    let (exits, pushedL) ← runCtx blocks lay b cur.need cur.types cur.labs
    pushes := pushes.insert (b, j) pushedL
    let mut m : List (Nat × Nat) := []
    for e in exits do
      let t := e.target
      if t ≥ n then continue
      let (nty, nlabs) := normCtx e.types e.labs e.height
      let new : CtxEntry := ⟨e.height, e.height + (cur.max - cur.need), nty, nlabs⟩
      if t == b then
        let old := ctxs[b]![j]!
        if mergeCtx old new != old then
          throw { kind := "context", block := some b, message := s!"block {b} jumps to itself in another context" }
        continue
      let idx ← match ctxs[t]!.findIdx? (·.labs == nlabs) with
        | none =>
          ctxs := ctxs.modify t (·.push new)
          let idx := ctxs[t]!.size - 1
          work := work.push (t, idx)
          pure idx
        | some idx =>
          let merged := mergeCtx ctxs[t]![idx]! new
          if merged != ctxs[t]![idx]! then
            ctxs := ctxs.modify t (·.set! idx merged)
            work := work.push (t, idx)
          pure idx
      match m.lookup t with
      | some k => if k != idx then
          throw { kind := "context", block := some b, message := s!"block {b} enters block {t} in two contexts" }
      | none => m := m ++ [(t, idx)]
    succ := succ.insert (b, j) m
  -- The budgets: every item of the block, a turned branch three.
  let mut costs : List Nat := []
  for b in [0:n] do
    let is := blocks[b]!
    let mut items := 0
    for k in [0:is.size] do
      if lay.isTurned b && k + 2 == is.size then
        items := items + 3
        break
      items := items + lowerLen is[k]!
    costs := costs ++ [(if lay.isLabelled b then 1 else 0) + items]
  let rets := (retsOf blocks).mergeSort (· ≤ ·)
  let flat := blocks.toList.flatMap (·.toList)
  let calls := flat.any fun i => match i with
    | .staticcall | .stack "returndatasize" | .effect "returndatasize" _
    | .effect "returndatacopy" _ => true
    | _ => false
  let rows := (List.range n).map fun b =>
    (List.range ctxs[b]!.size).map fun j =>
      let x := ctxs[b]![j]!
      let r := (pushes.getD (b, j) []) ++ x.labs.flatMap (·.getD [])
      { need := x.need, max := x.max, types := x.types, labs := x.labs, succ := ((succ.getD (b, j) []).mergeSort (fun a c => a.1 ≤ c.1)), rets := (r.eraseDups).mergeSort (· ≤ ·) : CtxData }
  return { offsets := lay.offsets.toList, top := none, turned := lay.turned, costs, rets, env := envOf blocks, reads := readsOf blocks, calls, ctxs := rows }

/-- The certificate of `AssembleCtxGas.checkXL F`: `inferCtx`'s with the blocks of `F` costing
nothing, the memory bound the checked blocks reach in each of their contexts (constant offsets
only), and the flags of the checked blocks; `calls` is left out (the checker with gas runs no
call). Refuses when a checked block reaches memory at an offset it does not know. -/
def ctxGas (p : SolarTV.EVM.Program.Program) (code : Array Nat) (F : List Nat) :
    Except Failure CtxCertData := do
  let blocks := tags p
  let n := blocks.size
  if F.contains 0 || F.any (· ≥ n) then
    throw { kind := "usage", message := "the skipped blocks name the entry block or a block past the program" }
  let lay ← layout blocks code
  let c ← inferCtx p code
  let costs := (List.range n).map fun b => if F.contains b then 0 else c.costs.getD b 0
  let mut top := 0
  let mut bail : List Nat := []
  for b in [0:n] do
    if F.contains b then continue
    for x in c.ctxs.getD b [] do
      let ty := x.types.map fun v => some (v.getD false)
      let r := runBlock blocks lay c.rets b x.need ty
      top := max top r.top
      if r.bailed then bail := bail ++ [b]
  unless bail.isEmpty do
    throw { kind := "memory", message := s!"blocks {(bail.eraseDups.mergeSort (· ≤ ·))} reach memory at offsets the checker does not know" }
  let kept := (List.range n).filter (!F.contains ·)
  let env := kept.any fun b => blocks[b]!.any fun i =>
    match i with | .effect "caller" _ | .effect "keccak256" _ => true | _ => false
  let reads := kept.any fun b => blocks[b]!.any fun i => match i with | .env .. => true | _ => false
  return { c with costs, top := some ((top + 31) / 32 * 32), env, reads, calls := false }

end Certify.Stages
