import Certify.Translation.Read
import Certify.Translation.LinkClaim
import Certify.Translation.Statement
import Certify.Translation.Explain

/-!
# Find a candidate and the first unsupported edge

The interpreter's result is diagnostic only. A candidate is not a proof; the kernel must
check the corresponding closed application of the checker on the *same* data.
-/

namespace Certify.Translation
open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal
open SolidCore.Refinement.Generic

/-- Propose a concrete constructor return when we can. This optional check is never
a precondition for validating the runtime on every storage; the theorem about
runtime after deployment universally quantifies over argument lists. -/
def activation (fuel : Nat) (c : TypeCheck.CheckedContract) : Option (List Nat) :=
  let ctor := TypeCheck.CheckedProgram.constructorFunctionFor? c.program c.decl
  let n := (ctor.map (·.params.length)).getD 0
  ([0, 1].map (List.replicate n)).find? (Certificate.active fuel c)

def candidate (i : Input) (c : TypeCheck.CheckedContract) (fuel blocks : Nat) : Certificate :=
  ⟨fuel, blocks, activation fuel c, i.path, i.assembly⟩

def firstFailure (i : Input) (c : TypeCheck.CheckedContract) (w : Certificate) : Except String Unit := do
  unless matchesInterface i.interface c do
    let fs := (selectors c).map fun f => (f.sel, f.params.length)
    throw s!"interface: expected nonempty unique selectors {Explain.brief fs}, got {Explain.brief i.interface}"
  for f in selectors c do
    let args := f.params.length
    let some fn := c.core.findFunctionBySelector? f.sel | throw s!"selector {f.sel}"
    unless lowerFn w.fuel w.blocks c w.path.first f do
      let e := envOf c.core
      if (eraseEntry e w.fuel fn).isNone then
        throw s!"erasure {f.sel} ({fn.name}): {Explain.erasure e w.fuel fn}"
      if (symTree w.path.first f.sel args w.blocks .allSym).isNone then
        throw s!"lowering {f.sel} ({fn.name}): no symbolic result within {w.blocks} blocks"
      throw s!"source mismatch {f.sel} ({fn.name}): equivalence to first lowered MIR not established"
    unless checkValueFn w.blocks c.core w.path.first .allSym f do throw s!"value {f.sel}"
    for paid in [false, true] do
      let q := Query.mk f.sel args paid .allSym w.blocks
      let some tree := Row.tree q (.mir w.path.first) | throw s!"first {f.sel}"
      let mut prev := tree
      for row in w.path.tail, entry in i.manifest.stages.drop 1 do
        let detail := s!"{entry.file} {entry.pass} selector={f.sel} paid={paid}"
        let some cur := row.tree q | throw s!"symbolic run {detail}"
        unless agreeComm prev cur do throw s!"pass mismatch {detail}: equivalence not established"
        prev := cur
  if w.assembly.cert.reads then throw "transaction environment"
  unless w.assembly.check w.path.last i.bytes do throw "assembly"

def probe (i : Input) (fuel blocks : Nat) : Except String Certificate := do
  let c ← (TypeCheck.CheckedInput.contract i.unit i.contract).mapError fun e =>
    s!"source type check: {Explain.brief e}"
  let w := candidate i c fuel blocks
  unless matchesInterface i.interface c && w.check c i.bytes do
    firstFailure i c w
    throw "unclassified refusal"
  return w

/-- A single search policy, not a limit on the theorem. A failed search proves nothing.
In particular the block limit does not become an assumption about the user's loop. -/
def discover (i : Input) : Except String Certificate := probe i 512 64

/-- Tighten the block witness after discovery. Monotonicity would help search quality,
but is not a premise of the proof: keep a successful candidate at every step and
recheck the chosen witness in the kernel. -/
private def minimize (w : Certificate) (accept : Certificate → Bool) :
    Certificate := Id.run do
  let mut best := w
  let mut lo := 0
  for _ in [0:w.blocks.log2 + 1] do
    if best.blocks ≤ lo + 1 then break
    let mid := (lo + best.blocks) / 2
    let test := { w with blocks := mid }
    if accept test then best := test else lo := mid
  return best

def tighten (w : Certificate) (c : TypeCheck.CheckedContract) (bytes : ByteArray) :
    Certificate :=
  minimize w (·.check c bytes)

/-- A linked translation has an actual deployment, not an activation guess.
The certificate contains the raw, ordered path. Derive the linked view only
from the authenticated request and the source execution. -/
def linkedSubject (i : Input) (l : Link.Plan) (x : CreationInput) (tight : Bool) :
    Except String Subject := do
  let .ok c := TypeCheck.CheckedInput.contract i.unit i.contract | throw "link: source type check"
  let some (.returned d _) := x.source c | throw "link: source deployment"
  let some ws := l.words i.path c.core.immutableFields d | throw "link: invalid bindings"
  let w : Certificate := ⟨512, 64, none, i.path, i.assembly⟩
  unless matchesInterface i.interface c do throw "link: selector or arity mismatch"
  unless l.check w ws i.bytes do throw "link: template, relocation table or returned bytes disagree"
  unless Link.checkRuntime w c d ws i.bytes do throw "link: source, pass or assembly mismatch"
  let best := if tight then minimize w (fun z => Link.checkRuntime z c d ws i.bytes) else w
  let some bound := Subject.boundFor best | throw "link: no representable uniform gas bound"
  return ⟨i.unit, i.contract, i.interface, best, i.bytes, some bound⟩

def subject (i : Input) : Except String Subject := do
  let w ← discover i
  let .ok c := TypeCheck.CheckedInput.contract i.unit i.contract | throw "source type check"
  let w := tighten w c i.bytes
  return ⟨i.unit, i.contract, i.interface, w, i.bytes, Subject.boundFor w⟩

end Certify.Translation
