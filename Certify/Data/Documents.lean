import Certify.Schema.Document
import Certify.Data.Json

/-!
# The fields of the `interface` and `source_facts` documents a run's parts read

Each document a part reads is checked against its whole form when it is read
(`Certify.Schema.Form.interface`, `Certify.Schema.Form.sourceFacts`: every field, and no other,
each at its width), then decoded once into the structures below, which hold the fields the caller
route, the succeeds witness, the generic source check and the statement read. A field the parts do
not read is not here: the derived decoders skip it, and the form has already checked it.
-/

namespace Certify.Data.Doc

open Lean

/-- `interface::Span`: where a declaration is, by line. -/
structure Span where
  line : Nat
  deriving FromJson, Inhabited, Repr

/-- `interface::WordType`: one ABI head word of a parameter. -/
inductive WordType where
  | bool
  | uint (bits : Nat)
  | int (bits : Nat)
  | enum (count : Nat)
  | fixedBytes (bytes : Nat)
  deriving FromJson, Inhabited, Repr, BEq

/-- A 256-bit word of the interchange (`0x` and lowercase hex without leading zeros). -/
structure Word where
  val : Nat
  deriving Inhabited, Repr, BEq

instance : FromJson Word := ⟨fun j => (⟨·⟩) <$> Certify.Data.wordOfJson? j⟩

/-- `interface::Param`: its ABI head words, `none` for a dynamic type. -/
structure Param where
  name : String
  abi_type : String
  words : Option (Array WordType) := none
  deriving FromJson, Inhabited, Repr

/-- `interface::Tag`: a NatSpec tag by its name, such as `custom:ensures`. -/
structure Tag where
  tag : String
  deriving FromJson, Inhabited, Repr

/-- An external function of the `interface`. -/
structure Function where
  name : String
  signature : String
  selector : Nat
  kind : String
  inputs : Array Param
  mutability : String
  natspec : Array Tag
  deriving FromJson, Inhabited, Repr

/-- An event of the `interface`: its signature and topic. -/
structure Event where
  signature : String
  topic : Option Word := none
  deriving FromJson, Inhabited, Repr

/-- An immutable of the `interface`. -/
structure Immutable where
  id : Nat
  name : String
  deriving FromJson, Inhabited, Repr

/-- The constructor of the `interface`. -/
structure Constructor where
  inputs : Array Param
  deriving FromJson, Inhabited, Repr

/-- The `interface` document's body, as the parts read it. -/
structure Interface where
  contract : String
  functions : Array Function
  events : Array Event
  immutables : Array Immutable
  «constructor» : Option Constructor := none
  deriving FromJson, Inhabited, Repr

instance : Certify.Schema.AboutContract Interface := ⟨(.contract ·.contract)⟩

/-- A source feature of `source_facts`, with whether only creation reaches it. -/
structure Feature where
  feature : String
  detail : String
  creation_only : Bool
  span : Span
  deriving FromJson, Inhabited, Repr

/-- A loop of `source_facts`: its function, where it is, whether only creation runs it, and its
trip count when the source fixes one. -/
structure Loop where
  «function» : String
  creation_only : Bool
  span : Span
  trip_count : Option Certify.Schema.BigInt := none
  deriving FromJson, Inhabited, Repr

/-- The `source_facts` document's body, as the parts read it: the contract the facts are about
(the request's, checked when the document is read: `CertifyRequest.bindDocument`), its features
and its loops. -/
structure SourceFacts where
  contract : String
  features : Array Feature
  loops : Array Loop
  deriving FromJson, Inhabited, Repr

instance : Certify.Schema.AboutContract SourceFacts := ⟨(.contract ·.contract)⟩

/-- The features of optional source facts: none without them. -/
def SourceFacts.featuresOf (f : Option SourceFacts) : Array Feature := (f.map (·.features)).getD #[]

/-- The loops of optional source facts: none without them. -/
def SourceFacts.loopsOf (f : Option SourceFacts) : Array Loop := (f.map (·.loops)).getD #[]

/-- A document of a request read in `IO` (`CertifyRequest.document?`: its digest and form checked),
decoded once into `α`, and bound to the request's contract on that body. -/
def read? (α : Type) [FromJson α] [Certify.Schema.AboutContract α] (req : Certify.Schema.CertifyRequest)
    (dir : System.FilePath) (kind : String) : IO (Option α) :=
  req.document? α dir kind

end Certify.Data.Doc
