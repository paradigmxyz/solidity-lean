import Lean

/-! # Declaration parity

`certify_compare A B "out.json"` checks that the declarations under namespace `B` are those under
`A`: the same names (relative to each namespace), the same type `Expr`s and, for definitions,
the same value `Expr`s, with every constant under `B` read as the one under `A` of the same name.
It writes one JSON record to the file and fails when they differ, and when there is nothing to
compare: no declaration under `A`, or a name of `only [...]` that is not declared under both
namespaces (`absent`), so a parity check over absent or misspelled declarations never passes.
Used to validate the stage commands against the modules the Python driver generated over the same
exported stages. -/

namespace Certify.Stages

open Lean Elab Command

def underNs (env : Environment) (ns : Name) : Array Name :=
  env.constants.fold (init := #[]) fun acc n _ =>
    if ns.isPrefixOf n && n != ns && !n.isInternalDetail && !n.isInternal then acc.push n else acc

def rename (a b : Name) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => if b.isPrefixOf n then some (.const (n.replacePrefix b a) us) else none
    | _ => none

syntax (name := certifyCompare) "certify_compare " ident ident str (&" only " "[" ident,* "]")? : command

@[command_elab certifyCompare] def elabCompare : CommandElab := fun stx => do
  let `(certify_compare $a $b $out $[only [$only?,*]]?) := stx | throwUnsupportedSyntax
  let only : Option (List Name) := only?.map fun xs => xs.getElems.toList.map (·.getId)
  let a := a.getId
  let b := b.getId
  let env ← getEnv
  let keep := fun (ns n : Name) => match only with | none => true | some xs => xs.contains (n.replacePrefix ns .anonymous)
  let as := (underNs env a).filter (keep a)
  let bs := (underNs env b).filter (keep b)
  let mut missing := #[]
  let mut typeDiff := #[]
  let mut valueDiff := #[]
  let mut same := 0
  for n in as do
    let m := n.replacePrefix a b
    match env.find? n, env.find? m with
    | some ca, some cb =>
      if ca.type != rename a b cb.type then typeDiff := typeDiff.push (toString (n.replacePrefix a .anonymous))
      else
        match ca, cb with
        | .defnInfo da, .defnInfo db =>
          if da.value != rename a b db.value then valueDiff := valueDiff.push (toString (n.replacePrefix a .anonymous))
          else same := same + 1
        | .thmInfo _, .thmInfo _ => same := same + 1
        | _, _ => typeDiff := typeDiff.push (toString (n.replacePrefix a .anonymous) ++ " (kind)")
    | _, _ => missing := missing.push (toString (n.replacePrefix a .anonymous))
  let extra := (bs.filter fun m => !(env.contains (m.replacePrefix b a))).map fun m => toString (m.replacePrefix b .anonymous)
  -- Each name asked for is compared: declared under both namespaces.
  let absent := ((only.getD []).filter fun x => !(env.contains (a ++ x) && env.contains (b ++ x))).toArray.map toString
  let ok := !as.isEmpty && absent.isEmpty && missing.isEmpty && extra.isEmpty && typeDiff.isEmpty && valueDiff.isEmpty
  let j := Json.mkObj [("ok", Lean.toJson ok), ("a", Lean.toJson (toString a)), ("b", Lean.toJson (toString b)),
    ("names", Lean.toJson as.size), ("identical", Lean.toJson same), ("missing", Lean.toJson missing),
    ("extra", Lean.toJson extra), ("typeDiff", Lean.toJson typeDiff), ("valueDiff", Lean.toJson valueDiff),
    ("absent", Lean.toJson absent)]
  IO.FS.writeFile out.getString (j.compress ++ "\n")
  unless ok do throwError j.compress

end Certify.Stages
