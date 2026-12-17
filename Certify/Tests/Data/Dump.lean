import Certify.Data.Stage

/-! Test tool: reads the exported stage modules' constants (built from today's text) by evaluating
them, and writes them as the schema's documents (`stage` files, a `stage_manifest` and a
`certify_request`) for `#certify stage` to read back. Run: `lake env lean --run
Certify/Tests/Data/Dump.lean <config.json>`. -/

open Lean Certify.Data Certify.Schema Certify

instance : Inhabited SolarTV.MIR.Lowered.Module := ⟨⟨[], 0⟩⟩
instance : Inhabited SolarTV.EVM.Program.Program := ⟨⟨[]⟩⟩

structure Cfg where
  modules : Array String
  ns : String
  contract : String
  stages : Array (String × String × String × Nat × String)  -- file, def, kind, index, pass
  out : String
  reqDir : String
  deriving FromJson

unsafe def evalAs (env : Environment) (α : Type) [Inhabited α] (n : Name) : IO α :=
  IO.ofExcept (env.evalConst α {} n)

unsafe def main (args : List String) : IO UInt32 := do
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile args[0]!) >>= fromJson? (α := Cfg))
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (cfg.modules.map fun m => { module := m.toName }) {} (loadExts := true)
  let ns ← IO.ofExcept (parseDotted cfg.ns)
  let out : System.FilePath := cfg.out
  IO.FS.createDirAll out
  let mut entries : Array StageEntry := #[]
  let mut prev : Option String := none
  for (file, d, kind, index, pass) in cfg.stages do
    let prog ← if kind == "mir" then
        StageProgram.mir <$> evalAs env SolarTV.MIR.Lowered.Module (ns ++ d.toName)
      else if kind == "sched" then StageProgram.sched <$> evalAs env SolarTV.EVM.Program.Program (ns ++ d.toName)
      else StageProgram.evm <$> evalAs env SolarTV.EVM.Program.Program (ns ++ d.toName)
    let st : Stage := { contract := cfg.contract, index, pass, program := prog }
    let path := out / (file ++ ".json")
    writeDocument path "stage" (toJson st)
    let sha := Sha256.hexDigest (← IO.FS.readBinFile path)
    let e : StageEntry := { file := file ++ ".json", sha256 := sha, definition := d, kind, index, pass, passRun := 0, previous := prev }
    entries := entries.push e
    prev := some (file ++ ".json")
  let mns := ns ++ `Manifest
  let opt {α} [Inhabited α] (n : Name) : IO (Option α) :=
    if env.contains n then some <$> evalAs env α n else pure none
  let bytes : List Nat ← evalAs env (List Nat) (ns ++ `bytecode)
  let data : List Nat := (← opt (ns ++ `data)).getD []
  let hex : String ← evalAs env String (ns ++ `bytecodeHex)
  let sources : List (String × String) ← evalAs env _ (mns ++ `sources)
  let imms : List (Nat × Nat × Nat) := (← opt (mns ++ `immutables)).getD []
  let dents : List (String × Nat × Nat) := (← opt (mns ++ `data)).getD []
  let m : StageManifest := {
    contract := cfg.contract, ns := cfg.ns,
    sources := sources.map fun (p, s) => { path := p, sha256 := s },
    compiler := { version := ← evalAs env String (mns ++ `compiler), commit := none, treeClean := false,
                  binarySha256 := String.ofList (List.replicate 64 '0'), profile := "release" },
    arguments := ← evalAs env _ (mns ++ `arguments), evmVersion := ← evalAs env String (mns ++ `evmVersion),
    optimization := ← evalAs env String (mns ++ `optimization), stages := entries.toList,
    bytecode := { hex, sha256 := ← evalAs env String (mns ++ `bytecodeSha256), codeEnd := bytes.length },
    data := dents.map fun (k, o, s) => { key := k, offset := o, size := s },
    immutables := imms.map fun (i, s, b) => { id := i, start := s, bytes := b },
    remappings := [], sourceClosureSha256 := none }
  -- The manifest's own bytecode hex must be the Bytecode module's.
  unless hex == (← evalAs env String (mns ++ `bytecodeHex)) do throw <| IO.userError "bytecodeHex differs"
  let _ := data
  writeDocument (out / "stages.json") "stage_manifest" (toJson m)
  let msha := Sha256.hexDigest (← IO.FS.readBinFile (out / "stages.json"))
  let req := Json.mkObj [("name", "data"), ("contract", cfg.contract), ("module", "data"), ("tier", "compiled"),
    ("source", Json.mkObj [("path", "stages.json"), ("sha256", msha)]),
    ("documents", Json.arr #[Json.mkObj [("kind", "stage_manifest"), ("path", "stages.json"), ("sha256", msha)]]),
    ("constructor_args", Json.arr #[]), ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (400000 : Nat)), ("max_rec_depth", (1000000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null), ("routes", Json.arr #[]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)]
  writeDocument (out / "certify_request.json") "certify_request" req
  IO.println s!"dumped {cfg.stages.size} stages of {cfg.ns}"
  return 0
