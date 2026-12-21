import Lean
import Certify.Stages.Infer
import Certify.Stages.Ctx
import Certify.Schema.Document
import Certify.Schema.AsmCert
import Certify.Stages.MemBound

/-! # The `asm_cert` document

The driver infers the assembly checkers' certificates and hands them to Lean as an `asm_cert`
document of the solar-certify schema: `route` names the checker (`loop`:
`AssembleLoop.checkL`; `known`: `checkK` with `knowns`; `contexts`: `AssembleCtx`'s checkers with
`ctxs`, the certificate being the base; `recursive`: `AssembleRec.checkF` with `frames`;
`runContexts`: `AssembleCtx.checkX` on the execution route, with `ctxs` and the certificate the base;
`knownContexts`: `AssembleCtxKnown.checkXK`, with `ctxs` and `knowns`; `boundedMemory`:
`AssembleCtxMem.checkXM` with the fields of `knownContexts` and `mem`, the memory bound of the blocks the
known constants leave unbounded, schema 2.5's `cert::MemBound`), with the
`Assemble.Cert`, the highest heights `maxs`, the blocks the checker with contexts and gas skips
(`skipped`) and the gas bound the driver states (`gas_bound`). The route is read, never inferred.
The body is decoded once, in its version's shape, and upgraded to the current version as a typed
value (`Certify.Schema.openAsmCert`, `Certify.Schema.readAsmCertChecked`); a certificate is selected by
that value's route and stated from that value (`AsmCertJ.toDoc`).
It is untrusted: the declarations built from it state it as data and the kernel's evaluation of the
checker re-derives every claim. Integers that can exceed 2^53 (`top`, known words, the gas bound)
are decimal strings.

A certificate is used only for the stage and bytecode it names (`Certify.Stages.AsmTarget`): its
`stage`, `stage_sha256` and `bytecode_sha256` are checked against the stage and bytecode it is used
for (`AsmCertJ.checkTarget`) and a mismatch is refused with the class `asm_target`. A request's
certificates are bound when the request reader reads them (`Certify.Schema.CertifyRequest.asmCerts`);
a command on an export binds the certificate to the row of the export's `Manifest.stages` of the
program it checks, matched by the program's full name (`selectManifestRow`), and to the export's
bytecode (`exportAsmTarget`), and a bare document is stated only for a target
(`AsmCertJ.toDocFor`). -/

namespace Certify.Stages

open Lean

/-- The checker an `asm_cert` document is for. -/
inductive AsmRoute where
  | loop | known | contexts | recursive
  /-- The execution route's checker with contexts (`AssembleCtx.checkX`): one check per calling
  context, memory at any offset, every gas below `2 ^ 256` and no gas bound. -/
  | runContexts
  /-- The checker with contexts and constants known across blocks (`AssembleCtxKnown.checkXK`), on
  `ctxs` and `knowns`: one check per calling context, memory bounded by the known constants. -/
  | knownContexts
  /-- The checker with bounded memory (`AssembleCtxMem.checkXM`), on the fields of `knownContexts`
  and `mem`: the blocks `mem.blocks` may reach memory the constants do not bound, up to the bound's
  `memTop`; no gas bound is stated (each call's gas is `Verify.Gas.Mem.callGasM`). -/
  | boundedMemory
  deriving BEq, Repr, Inhabited

/-- An `asm_cert` document, read. -/
structure AsmCertDoc where
  route : AsmRoute
  cert : CertData
  calls : Bool
  creates : Bool
  ctxs : Option (List (List CtxData)) := none
  frames : Option FramesJ := none
  skipped : List Nat := []
  gasBound : Option Nat := none
  /-- The memory bound of the route `boundedMemory`; none on every other route. -/
  mem : Option Verify.Gas.Mem.MemBound := none
  deriving Inhabited

def bad {α} (m : String) : Except Failure α := throw { kind := "input", message := m }

def parseDec (s : String) : Except Failure Nat :=
  match s.toNat? with
  | some n => pure n
  | none => bad s!"not a decimal integer: {s}"

def lift {α} (x : Except String α) : Except Failure α :=
  match x with
  | .ok a => pure a
  | .error e => bad e

/-- The name a route is written with. -/
def AsmRoute.name : AsmRoute → String
  | .loop => "loop" | .known => "known" | .contexts => "contexts" | .recursive => "recursive"
  | .runContexts => "runContexts" | .knownContexts => "knownContexts" | .boundedMemory => "boundedMemory"

/-- Why the fields route `route` reads do not hold, every reason, as solar's 2.5 decoder gives them
(`cert::AsmCert::validate`): `mem` is set for `boundedMemory` and no other route;
`knownContexts` and `boundedMemory` have `ctxs` and `knowns`; `boundedMemory` has no gas bound, and
its memory bound names a slot and a block, each slot a word (not negative and below `2 ^ 256`, where it
would alias a lower slot), each block one of the program's (a row of `ctxs`), and none of its `base`,
`per_word` and fuel numbers is negative. -/
def AsmCertJ.why (d : AsmCertJ) (route : AsmRoute) : List String := Id.run do
  let r := route.name
  let bounded := route == .boundedMemory
  let mut why : List String := []
  match d.mem, bounded with
  | some _, false => why := why ++ [s!"route {r} has a memory bound, which only boundedMemory states"]
  | none, true => why := why ++ [s!"route {r} has no memory bound"]
  | _, _ => pure ()
  if route == .knownContexts || bounded then
    if d.ctxs.isNone then why := why ++ [s!"route {r} has no ctxs"]
    if d.knowns.isNone then why := why ++ [s!"route {r} has no knowns"]
  if bounded && d.gas_bound.isSome then why := why ++ [s!"route {r} has a gas bound"]
  if bounded then
    if let some m := d.mem then
      if m.slots.isEmpty then why := why ++ ["the memory bound names no slot"]
      if m.blocks.isEmpty then why := why ++ ["the memory bound names no block"]
      if let some ctxs := d.ctxs then
        for b in m.blocks.filter (· >= ctxs.length) do
          why := why ++ [s!"the memory bound's block {b} is not one of the program's {ctxs.length} blocks"]
      -- The form has checked each integer canonical, so a negative one starts with its sign.
      for slot in m.slots do
        if slot.startsWith "-" then why := why ++ [s!"the memory bound's slot {slot} is negative"]
        else if (slot.toNat?.getD 0) ≥ 2 ^ 256 then
          why := why ++ [s!"the memory bound's slot {slot} is not below 2^256"]
      for (name, n) in [("base", m.base), ("per_word", m.per_word), ("fuel entry", m.fuel.entry),
          ("fuel body", m.fuel.body), ("fuel exit", m.fuel.exit)] do
        if n.startsWith "-" then why := why ++ [s!"the memory bound's {name} {n} is negative"]
  return why

/-- Each block's largest context `max`, block by block: what `maxs` restates on the routes with
contexts. -/
def ctxMaxs (ctxs : List (List CtxData)) : List Nat :=
  ctxs.map fun row => row.foldl (fun m x => Nat.max m x.max) 0

/-- Refuses, on the routes whose checker reads each block's maxima from its contexts
(`runContexts`, `knownContexts` and `boundedMemory`), a `maxs` that is not, block by block, the
largest `max` of the block's contexts (`ctxMaxs`), rather than ignore it. -/
def checkCtxMaxs (route : AsmRoute) (ctxs : Option (List (List CtxData))) (maxs : List Nat) :
    Except Failure Unit := do
  unless [AsmRoute.runContexts, .knownContexts, .boundedMemory].contains route do return
  let some cs := ctxs | return
  let want := ctxMaxs cs
  unless maxs == want do
    bad s!"asm_cert: the route {route.name}: maxs {maxs} is not each block's largest context max {want}"

/-- The certificate an `asm_cert` body states, from its typed value (decoded once, at its version,
and upgraded: `Certify.Schema.decodeAsmCertAt`): its route, then every field the route reads checked,
each refused with its reason. No JSON is read here. -/
def AsmCertJ.toDoc (d : AsmCertJ) : Except Failure AsmCertDoc := do
  let c := d.cert
  let maxs := d.maxs
  let knownsS := d.knowns
  let ctxsJ := d.ctxs
  let frames := d.frames
  let skipped := d.skipped
  let gasS := d.gas_bound
  let routeS := d.route
  let route ← match routeS with
    | "loop" => pure AsmRoute.loop
    | "known" => pure .known
    | "contexts" => pure .contexts
    | "recursive" => pure .recursive
    | "runContexts" => pure .runContexts
    | "knownContexts" => pure .knownContexts
    | "boundedMemory" => pure .boundedMemory
    | r => bad s!"asm_cert: unknown route {r}"
  -- Schema 2.5's check of the fields each route reads, every reason at once.
  let why := d.why route
  unless why.isEmpty do bad s!"asm_cert: an asm_cert whose route's fields do not hold: {"; ".intercalate why}"
  -- The checkers with known contexts read no frames: a certificate with them is refused.
  if (route == .knownContexts || route == .boundedMemory) && frames.isSome then
    bad s!"asm_cert: the route {route.name} takes no frames"
  let mem ← match d.mem with
    | none => pure none
    | some m => some <$> lift (m.toMemBound)
  let top ← parseDec c.top
  let knowns ← match knownsS with
    | none => pure none
    | some ks => some <$> ks.mapM (·.mapM fun w => match w with
        | none => pure none
        | some s => some <$> parseDec s)
  if route == .known && knowns.isNone then bad "asm_cert: the route known without knowns"
  if route == .contexts && ctxsJ.isNone then bad "asm_cert: the route contexts without ctxs"
  if route == .runContexts && ctxsJ.isNone then bad "asm_cert: the route runContexts without ctxs"
  -- The route checks every gas below `2 ^ 256` with the contexts alone: a gas bound, known
  -- constants or frames would be fields nothing reads, so a certificate with any of them is refused.
  if route == .runContexts && gasS.isSome then bad "asm_cert: the route runContexts states no gas bound"
  if route == .runContexts && knownsS.isSome then bad "asm_cert: the route runContexts takes no knowns"
  if route == .runContexts && frames.isSome then bad "asm_cert: the route runContexts takes no frames"
  if route == .recursive && frames.isNone then bad "asm_cert: the route recursive without frames"
  let gasBound ← match gasS with
    | none => pure none
    | some s => some <$> parseDec s
  let ctxs := ctxsJ.map (·.map (·.map fun x => ({ need := x.need, max := x.max, types := x.types, labs := x.labs, succ := x.succ, rets := x.rets } : CtxData)))
  -- `maxs` restates each block's largest context `max`, which the routes with contexts read from
  -- the contexts alone: a `maxs` that disagrees with them is refused rather than ignored.
  checkCtxMaxs route ctxs maxs
  return { route, calls := c.calls, creates := c.creates, ctxs, frames, skipped, gasBound, mem, cert := { offsets := c.offsets, needs := c.needs, top := if top == dynTop then none else some top, turned := c.turned, costs := c.costs, types := c.types, rets := c.rets, env := c.env, reads := c.reads, maxs, knowns } }

/-- The certificate the body `d` states for the target `t`: refused with the class `asm_target`
unless `d` names that stage, stage digest and bytecode digest (`AsmCertJ.checkTarget`), then stated
(`AsmCertJ.toDoc`). -/
def AsmCertJ.toDocFor (d : AsmCertJ) (t : AsmTarget) : Except Failure AsmCertDoc := do
  if let .error e := d.checkTarget t then throw ({ kind := asmTargetKind, message := e } : Failure)
  d.toDoc

/-- Refuses with the class `asm_target`, for the reason `m`: the error's text is the refusal record
(`Certify.Schema.asmTargetRefusal`). -/
def refuseTarget {α : Type} (m : String) : Elab.Command.CommandElabM α :=
  throwError (Certify.Schema.asmTargetRefusal s!"{asmTargetKind}: {m}")

/-- The value of a compiled constant of an export, evaluated in the interpreter (as
`Certify.Stages.evalIn` evaluates one; this module does not import the stage commands, whose syntax
would reserve words its importers use). -/
unsafe def evalTargetUnsafe (α) [Inhabited α] (n : Name) : Elab.Command.CommandElabM α := do
  match (← getEnv).evalConst α (← getOptions) n with
  | .ok v => pure v
  | .error e => refuseTarget s!"cannot evaluate {n}: {e}"

@[implemented_by evalTargetUnsafe]
opaque evalTarget (α) [Inhabited α] (n : Name) : Elab.Command.CommandElabM α

/-- The stage and bytecode an `asm_cert` used on the program `prog` (its constant's full name) of the
export `gen` is for: the row of `gen.Manifest.stages`, each row typed (`ManifestRow.ofTuple`), whose
definition in `gen` is `prog` exactly (`selectManifestRow`: compared as names, never by the last
component; refused when no row or several rows are, or when the row's document is listed twice), its
file (`<stem>.json`) and its SHA-256 (the stage document's), and the SHA-256
`gen.Manifest.bytecodeSha256` names, refused unless it is the digest of the bytes
`gen.Manifest.bytecodeHex` holds and the code the checkers read (`gen.bytecode`) is those bytes or
their start; with that code, the bytes validated. Every refusal has the class `asm_target`. -/
def exportAsmTargetCode (gen prog : Name) : Elab.Command.CommandElabM (AsmTarget × List Nat) := do
  let rowsN := gen ++ `Manifest ++ `stages
  let shaN := gen ++ `Manifest ++ `bytecodeSha256
  let hexN := gen ++ `Manifest ++ `bytecodeHex
  for n in [rowsN, shaN, hexN, gen ++ `bytecode] do
    unless (← getEnv).contains n do
      refuseTarget s!"{n} is not in the environment: a certificate is bound to its export's Manifest and bytecode"
  let tuples ← evalTarget (List (String × String × String × String)) rowsN
  let rows ← match tuples.mapM ManifestRow.ofTuple with
    | .ok rows => pure rows
    | .error e => refuseTarget s!"{rowsN}: {e}"
  let row ← match selectManifestRow rows gen prog with
    | .ok row => pure row
    | .error e => refuseTarget s!"{rowsN}: {e}"
  let sha ← evalTarget String shaN
  let some bytes := Certify.Schema.hexBytes? (← evalTarget String hexN)
    | refuseTarget s!"{hexN} is not lowercase hex"
  let got := Certify.Sha256.hexDigest bytes
  unless got == sha do refuseTarget s!"the export's bytecode has the digest {got}, {shaN} names {sha}"
  let code ← evalTarget (List Nat) (gen ++ `bytecode)
  unless code.isPrefixOf (bytes.toList.map (·.toNat)) do
    refuseTarget s!"{gen ++ `bytecode} is not the start of the bytes {hexN} holds"
  return ({ stage := row.file, stageSha256 := row.sha256, bytecodeSha256 := sha }, code)

/-- The target of `exportAsmTargetCode`, without the code. -/
def exportAsmTarget (gen prog : Name) : Elab.Command.CommandElabM AsmTarget :=
  return (← exportAsmTargetCode gen prog).1

/-- An `asm_cert` body of version `v`, decoded once in that version's shape and upgraded
(`Certify.Schema.decodeAsmCertAt`), then stated (`AsmCertJ.toDoc`). -/
def readAsmCertBodyAt (v : Nat × Nat) (body : Json) : Except Failure AsmCertDoc := do
  (← lift (Certify.Schema.decodeAsmCertAt v body)).toDoc

/-- An `asm_cert` body of the current version (2.5's shape, which 2.6 keeps): its whole shape checked
against its form (`Certify.Schema.Form.asmCert`: every field and no other, each integer at its width),
then decoded once (`readAsmCertBodyAt`). -/
def readAsmCertBody (body : Json) : Except Failure AsmCertDoc := readAsmCertBodyAt (2, 6) body

/-- Whether an `asm_cert` is a request's main certificate (route loop, known, recursive or an
execution route), not the contexts one (route contexts) of an every-caller run: read from its typed
value. -/
def AsmCertJ.isMain (d : AsmCertJ) : Bool := d.route != "contexts"

/-- The main `asm_cert` document of a request already decoded (`req`, its references relative to
`dir`): each `asm_cert` it names is read once, after its SHA-256 is checked, into its typed value,
and bound to the stage and bytecode it is used for, `target?` or else the request's
(`Certify.Schema.CertifyRequest.asmCerts`), the main one selected by that value's route and stated
from it; the request itself is not read again. -/
def asmCertOfRequest (req : Certify.Schema.CertifyRequest) (dir : System.FilePath)
    (target? : Option AsmTarget := none) : IO (Except Failure AsmCertDoc) := do
  -- A request may name two certificates, told apart by route: the main one (loop, known or
  -- recursive) and the contexts one (route contexts) of an every-caller run.
  let main := ((← req.asmCerts dir target?).map (·.2)).filter (·.isMain)
  match main with
  | #[d] => return d.toDoc
  | #[] => return bad "the request names no asm_cert document of route loop, known or recursive"
  | _ => return bad "the request names several asm_cert documents of route loop, known or recursive"

/-- What a document an `asm_cert` is read from is: a `certify_request`, decoded, with the directory
its references are relative to, or a bare `asm_cert` body. -/
inductive AsmSource where
  | request (req : Certify.Schema.CertifyRequest) (dir : System.FilePath)
  | bare (doc : AsmCertJ)

/-- The document at `path`, read once: its bytes are read and parsed one time, and a
`certify_request` is decoded from that parse (`Certify.Schema.decodeRequest`), a bare `asm_cert`
decoded from it once, at its version (`Certify.Schema.openAsmCert`). -/
def readAsmSource (path : System.FilePath) : IO (Except Failure AsmSource) := do
  let j ← match Certify.Schema.parseDocument (← IO.FS.readFile path) with
    | .ok j => pure j
    | .error e => return bad s!"{path}: {e}"
  let env ← match (fromJson? j : Except String Certify.Schema.Envelope) with
    | .ok e => pure e
    | .error e => return bad s!"{path}: {e}"
  if env.kind == "certify_request" then
    return match Certify.Schema.decodeRequest path j with
      | .ok req => .ok (.request req (path.parent.getD "."))
      | .error e => bad e
  Certify.Schema.noteAsmCertRead
  match Certify.Schema.openAsmCert j with
  | .ok d => return .ok (.bare d)
  | .error e => return bad e

/-- The `asm_cert` document at `path`, for the stage and bytecode `target`: a `certify_request` there
names it, and it is read after its SHA-256 is checked (`asmCertOfRequest`); a bare `asm_cert`
document is read after its envelope is checked. Either is refused with the class `asm_target` unless
it names `target`. The file at `path` is read once (`readAsmSource`). -/
def readAsmCert (path : System.FilePath) (target : AsmTarget) : IO (Except Failure AsmCertDoc) := do
  match ← readAsmSource path with
  | .error f => return .error f
  | .ok (.request req dir) => asmCertOfRequest req dir (some target)
  | .ok (.bare d) => return d.toDocFor target

/-- The certificate with contexts an `asm_cert` document of route `contexts` or `runContexts`
gives: its certificate as the base (no needs or types), and its contexts. -/
def AsmCertDoc.ctxCert (d : AsmCertDoc) : Except Failure CtxCertData := do
  unless d.route == .contexts || d.route == .runContexts || d.route == .knownContexts ||
      d.route == .boundedMemory do
    bad "asm_cert: not the route contexts, runContexts, knownContexts or boundedMemory"
  let some ctxs := d.ctxs | bad "asm_cert: no ctxs"
  -- The base's needs and types are the contexts' (each context has its own); the driver may write
  -- them as zeros and empty lists, which say nothing.
  unless d.cert.needs.all (· == 0) && d.cert.types.all (·.isEmpty) && !d.creates do
    bad "asm_cert: the base of a certificate with contexts has no needs, types or creations"
  return { offsets := d.cert.offsets, top := d.cert.top, turned := d.cert.turned, costs := d.cert.costs, rets := d.cert.rets, env := d.cert.env, reads := d.cert.reads, calls := d.calls, ctxs }

/-- An `asm_cert` document from certificate data, as the driver writes one: every field written
(no contexts, frames or skipped blocks, and no gas bound), with the stage document's and the
bytecode's SHA-256. -/
def asmCertJson (stage stageSha256 bytecodeSha256 : String) (route : String) (c : CertData) : Json :=
  let body : Json := Json.mkObj [("stage", stage), ("stage_sha256", stageSha256), ("bytecode_sha256", bytecodeSha256),
    ("route", route), ("maxs", toJson c.maxs),
    ("knowns", toJson (c.knowns.map (·.map (·.map (·.map toString))))),
    ("ctxs", Json.null), ("frames", Json.null), ("skipped", Json.arr #[]), ("gas_bound", Json.null),
    ("cert", toJson ({ offsets := c.offsets, needs := c.needs, top := toString (c.top.getD dynTop), turned := c.turned, costs := c.costs, types := c.types, rets := c.rets, env := c.env, reads := c.reads, calls := false, creates := false } : AsmCertCert))]
  Certify.Schema.envelope "asm_cert" body

end Certify.Stages
