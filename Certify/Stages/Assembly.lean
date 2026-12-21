import Lean
import Certify.Stages.Run
import W1Proofs.Items
import W1Proofs.WalkAt

/-! # `certify_assembly`

The final EVM IR against the bytecode by the assembly walk (see `Certify.Stages.Command`): this
module imports only the walk, so an assembly module stays as light as the driver's. -/

namespace Certify.Stages

open Lean Elab Command Meta Term

/-! ## `certify_assembly` -/

/-- The blocks the final EVM IR's static jumps and pushed labels target, leaving out a block's
final transfer to the block after it, which falls through. -/
def jumpTargets (p : SolarTV.EVM.Program.Program) : List Nat := Id.run do
  let blocks := p.blocks.toArray
  let n := blocks.size
  let mut targets : List Nat := []
  let add := fun (ts : List Nat) (t : Nat) => if ts.contains t then ts else ts ++ [t]
  for idx in [0:n] do
    let is := blocks[idx]!.toArray
    let nxt := if idx + 1 < n then some (idx + 1) else none
    let len := is.size
    let tail : Option (Nat × Option Nat × Nat) :=
      if len ≥ 2 then
        match is[len - 2]!, is[len - 1]! with
        | .jumpi y, .jump z => some (len - 2, some y, z)
        | _, .jump z => some (len - 1, none, z)
        | _, _ => none
      else if len == 1 then
        match is[0]! with
        | .jump z => some (0, none, z)
        | _ => none
      else none
    let stop := match tail with | some (s, _, _) => s | none => len
    for k in [0:stop] do
      match is[k]! with
      | .jump t | .jumpi t | .pushLabel t => targets := add targets t
      | _ => pure ()
    match tail with
    | none => pure ()
    | some (_, none, z) => if some z != nxt then targets := add targets z
    | some (_, some y, z) =>
      if some z != nxt then
        targets := add targets z
        if some y != nxt then targets := add targets y
      else targets := add targets y
  return targets

/-- The jump tables' targets, in program order. -/
def jumpTables (p : SolarTV.EVM.Program.Program) : List (List Nat) :=
  p.blocks.flatMap fun b => b.filterMap fun i => match i with | .jumpTable ts => some ts | _ => none

/-- The layout of the walk: each jump table's spelling (`none` packed, `some w` a stride table of
width `w`) and each labelled block's offset, matched against the code's JUMPDESTs in order. -/
def walkLayout (p : SolarTV.EVM.Program.Program) (code : Array Nat) :
    Except Failure (List (Option Nat) × List (Nat × Nat)) := do
  let ops := decode code
  let dests := (ops.filter (·.op == 0x5B)).toList.map (·.pc)
  let tables := jumpTables p
  let targets := ((jumpTargets p) ++ tables.flatten).eraseDups.mergeSort (· ≤ ·)
  let isPush := fun (op : Nat) => 0x60 ≤ op && op ≤ 0x7F
  let mut spellings : List (Option Nat) := []
  let mut stubs : List Nat := []
  let mut fresh := p.blocks.length
  for k in [0:ops.size] do
    let w := (ops.extract k (k + 5)).toList.map (·.op)
    if w.length ≥ 4 && isPush w[0]! && w[1]! == 0x90 && w[2]! == 0x1A && w[3]! == 0x56 then
      spellings := spellings ++ [none]
    else if w.length == 5 && w[0]! == 0x60 && ops[k]!.imm > 3 && isPush w[2]! &&
        w[1]! == 0x02 && w[3]! == 0x01 && w[4]! == 0x56 then
      spellings := spellings ++ [some (ops[k]!.imm - 3)]
      stubs := stubs ++ [fresh]
      fresh := fresh + 1
  unless spellings.length == tables.length do
    throw { kind := "assembly", message := s!"{tables.length} jump tables but {spellings.length} picks in an encoding the assembly check spells (packed bytes or a stride table)" }
  let strideTables := (tables.zip spellings).filterMap fun (t, s) => s.map fun _ => t
  let mut labelled : List (Option Nat) := targets.map some
  for (l, t) in stubs.zip strideTables do
    labelled := labelled ++ [some l] ++ List.replicate (t.length - 1) none
  unless labelled.length == dests.length do
    throw { kind := "assembly", message := s!"{labelled.length} jump targets but {dests.length} JUMPDESTs" }
  return (spellings, (labelled.zip dests).filterMap fun (t, d) => t.map (·, d))

def hasEnvRead (p : SolarTV.EVM.Program.Program) : Bool :=
  p.blocks.any fun b => b.any fun i => match i with | .effect (.env _) _ => true | _ => false

syntax (name := certifyAssembly) "certify_assembly " ident " in " ident : command

@[command_elab certifyAssembly] def elabAssembly : CommandElab := fun stx => do
  let `(certify_assembly $gen in $ns) := stx | throwUnsupportedSyntax
  let gen := gen.getId
  let ps ← programStages gen
  let some (some last) := ps.back? | refuse { kind := "input", message := "the final EVM IR is not in the environment" }
  let p ← evalIn SolarTV.EVM.Program.Program last.defn
  if (← getEnv).contains (gen ++ `Manifest ++ `immutables) then
    refuse { kind := "unsupported", message := "a program with immutables (the linked decoding is not ported)" }
  let mut code := (← evalIn (List Nat) (gen ++ `bytecode)).toArray
  if (← getEnv).contains (gen ++ `dataStart) then
    code := code.extract 0 (← evalIn Nat (gen ++ `dataStart))
  let (spellings, pairs) ← liftFailure (walkLayout p code)
  let mut offset : Term := num 0
  for (t, d) in pairs.reverse do
    offset ← `(if $(i `label) = $(num t) then $(num d) else $offset)
  let spellT ← spellings.toArray.mapM fun s => match s with
    | none => `(SolarTV.Milestone.W1.Spelling.packed)
    | some w => `(SolarTV.Milestone.W1.Spelling.stride $(num w))
  let itemsOf : Term ← if spellings.isEmpty then `(SolarTV.Milestone.W1.itemsOf $(i last.defn))
    else `(SolarTV.Milestone.W1.itemsWith [$spellT,*] $(i last.defn))
  let kernel := evmBlocks p > 100 || hasEnvRead p
  let itemsTac ← if kernel then `(tactic| decide +kernel) else `(tactic| decide)
  let items := i `items
  let offsetI := i `offset
  let stream := i `stream
  let bytecode := i (gen ++ `bytecode)
  let label := i `label
  let mut cmds : Array Command := #[]
  cmds := cmds.push (← `(command|
    def $items : List SolarTV.Assembly.Item := ($itemsOf).getD []))
  cmds := cmds.push (← `(command|
    theorem $(i `items_eq) : $itemsOf = some $items := by $itemsTac:tactic))
  cmds := cmds.push (← `(command|
    def $offsetI ($label : Nat) : Nat := $offset))
  if code.size > 1024 then
    cmds := cmds.push (← `(command|
      def $stream : List (Nat × SolarTV.Assembly.Instr) :=
        (SolarTV.Assembly.walkAt $(num code.size) $offsetI 0 $bytecode $items).getD []))
    cmds := cmds.push (← `(command|
      theorem $(i `walkAt_eq) : SolarTV.Assembly.walkAt $(num code.size) $offsetI 0 $bytecode $items = some $stream := by
        decide +kernel))
    cmds := cmds.push (← `(command|
      theorem $(i `walk_eq) : SolarTV.Assembly.walk $bytecode $offsetI 0 $items = some $stream :=
        SolarTV.Assembly.walk_of_walkAt (by decide +kernel) $(i `walkAt_eq)))
  else
    cmds := cmds.push (← `(command|
      def $stream : List (Nat × SolarTV.Assembly.Instr) := (SolarTV.Assembly.walk $bytecode $offsetI 0 $items).getD []))
    cmds := cmds.push (← `(command|
      theorem $(i `walk_eq) : SolarTV.Assembly.walk $bytecode $offsetI 0 $items = some $stream := by decide +kernel))
  cmds := cmds.push (← `(command|
    theorem $(i `checked) : SolarTV.Assembly.Walk $bytecode $offsetI 0 $items $stream :=
      SolarTV.Assembly.walk_sound $(i `walk_eq)))
  cmds := cmds.push (← `(command|
    theorem $(i `decodes) : SolarTV.Assembly.decodeFrom $bytecode (List.length $bytecode + 1) 0 = $stream :=
      SolarTV.Assembly.walk_decodes $(i `checked) _ (by have := SolarTV.Assembly.walk_length $(i `checked); omega)))
  inNamespace ns.getId #[i `SolarTV.Assembly, i gen, i `SolarTV.Milestone.W1] cmds
  for n in [`walk_eq, `decodes] do checkAxioms (ns.getId ++ n)

end Certify.Stages
