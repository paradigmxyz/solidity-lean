import events.gen.Events.Spec
import Certify.SpecConnect.SpecExport

/-! # The spec bundle from its JSON document: the same bundle as the exported module's -/

open Lean Certify.SpecConnect

#eval show IO Unit from do
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile ".lake/certify-spec-export-events.json"
    (Json.mkObj [("schema", "solar-certify"), ("version", "2.4"), ("kind", "spec_export"),
      ("body", Json.mkObj [("manifest", Json.mkObj [("source", "x.sol"), ("sourceSha256", String.ofList (List.replicate 64 '0')),
        ("compiler", "test"), ("options", Json.arr #[]), ("bytecodeSha256", "")]), ("trusted", Json.arr #[]), ("closure", Json.null),
      ("contracts", Json.arr #[Json.mkObj [("name", "Events"),
        ("bundle", toJson Certified.events.gen.Events.Spec.Events), ("facts", Json.arr #[]),
        ("ctor_refused", Json.null), ("ghost_refused", Json.arr #[]), ("ghost_sets", Json.arr #[]),
        ("ctor_ghost_sets", Json.arr #[]),
        ("ctor_ghost_sets_declared", false), ("ctor_export", Json.null)]])])]).compress

certify_spec_bundle Certify.Tests.eventsFromJson from ".lake/certify-spec-export-events.json"

/-- The bundle built from the JSON document is the exported module's, by the kernel. -/
theorem Certify.Tests.eventsFromJson_eq : Certify.Tests.eventsFromJson = Certified.events.gen.Events.Spec.Events := rfl
