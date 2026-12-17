import Certify.Translation.Entry

/-! Word-sized return values in JSON and the polarity of a proof. -/

namespace Certify.Tests.Counterexample

open Lean Certify.Translation

private def largest : Nat := 2 ^ 256 - 1
private def input : Invocation :=
  ⟨8192, 3, 0, [1, largest, 1], [(largest, 0)]⟩
private def result : Receipt :=
  ⟨5, 2 ^ 62, false, [78, 72, 123, 113], [], [(largest, 0)]⟩
private def exampleCase : Counterexample := ⟨0, input, result⟩

private def original : Request :=
  { file := "call", sha256 := String.ofList (List.replicate 64 '0') }
private def negative := {original with violation := some (.call exampleCase)}
private def decoded : Except String Request := do
  Request.decode (← Certify.Schema.parseDocument negative.json.compress)

#guard original.json != negative.json
#guard Store.inputList [negative] != Store.inputList [original]
#guard (decoded.map Request.json).toOption == some negative.json
#guard negative.json.compress.contains s!"\"{largest}\""
#guard negative.json.compress.contains s!"\"{2 ^ 62}\""

private def editInput (key : String) (value : Json) : Bool := Id.run do
  let j := toJson exampleCase
  let input := (j.getObjValD "input").setObjVal! key value
  return (fromJson? (α := Counterexample) (j.setObjVal! "input" input)).isOk

#guard !editInput "value" (.str "-1")
#guard !editInput "value" (.str "00")
#guard !editInput "args" (toJson [largest])
#guard !editInput "selector" (toJson (2^32 : Nat))
#guard !editInput "extra" .null

private def deploy (k v : Nat) : Request :=
  { original with violation := some (.creation ⟨.invariant, [(k, v)]⟩) }

#guard (Request.decode (deploy largest largest).json).isOk
#guard !(Request.decode (deploy 0 (largest + 1)).json).isOk
#guard !(Request.decode (deploy (largest + 1) 0).json).isOk
#guard Store.inputList [deploy 0 4] != Store.inputList [deploy 0 5]
#guard Store.inputList [deploy 0 4] != Store.inputList [negative]
#guard !(Request.decode ((deploy 0 4).json.setObjVal! "violation"
  ((toJson exampleCase).setObjVal! "creation" .null))).isOk

private def admitted (i : Invocation) (r : Receipt) :=
  (Request.decode ({ original with violation := some (.call ⟨0,i,r⟩) } : Request).json).isOk

#guard admitted { input with sender := 2^160 - 1 } result
#guard !admitted { input with sender := 2^160 } result
#guard !admitted { input with args := [largest + 1] } result
#guard !admitted { input with value := largest + 1 } result
#guard !admitted { input with storage := [(0,largest + 1)] } result
#guard !admitted { input with storage := [(largest + 1,0)] } result
#guard !admitted { input with storage := [(0,1),(0,0)] } result
#guard !admitted input { result with slots := [(0,1),(0,1)] }
#guard !admitted input { result with slots := [(largest + 1,0)] }
#guard !admitted input { result with logs := [([largest + 1],[])] }
#guard !admitted input { result with logs := [([0,1,2,3,4],[])] }
private def aliasedInit : Request :=
  { original with violation := some (.creation ⟨.invariant, [(0, 1), (0, 2)]⟩) }

#guard !(Request.decode aliasedInit.json).isOk

end Certify.Tests.Counterexample
