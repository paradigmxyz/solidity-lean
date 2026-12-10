import Lean
import Certify.Command
import Certify.Backend.Output
import Certify.Backend.Match
import Certify.Backend.Statement
import Certify.Backend.Companion
import Certify.Audit.NonVacuity

/-!
# `#certify backend_certificate "<request>"` and `#certify backend_receipt "<request>"`

The composition of the driver's published statement with the backend proof of the same compile,
at the first lowered MIR, for any run:

* the driver's published theorem (`<module>.Final.final`) gives the source's result on every valid
  call (and, at the certified tier, that the exported specification allows and meets it), and its
  generic source check (`<module>.Lowering.check_stage0`, `checkValue_stage0`) the source stage into
  the first lowered MIR the driver exported (`stage0`);
* `<ns>.stage_match` (`backend_match`) proves that `stage0` and the backend's first lowered MIR give
  the same result on every call;
* the backend's `<ns>.full_composition` proves what EthLib's frame does on the exact runtime bytes
  from that MIR result, at every gas.

The propositions are `backend_statement`'s (`Certify.Backend.Statement`), declared apart from the
proofs, and their instances the run's `Backend.<Contract>Satisfiable` module's. `backend_certificate`
declares, in the namespace `<Contract>Certificate`: `runtime_bytes` (the backend's runtime is the
bytes the statement binds), `observe_of_view`, `completion_observe`, and `<main>`, which is
`spec_to_bytecode` (certified tier) or `source_to_bytecode` (compiled tier), of type
`<main>.Statement`, with its companion `<main>.satisfiable : <main>.Satisfiable`.
`backend_receipt` declares `Receipt` (the receipt's `Statement` stated again, equal to it: the
published statement, the byte binding, `stage_match` and `<main>.Statement`), the one proposition
the closure replay checks,
`receipt`, and its companion `satisfiable : Satisfiable`, which the replay replays beside it.

Both parts refuse unless the driver's published headline has its non-vacuity companion, linked and
checked (`Certify.Audit.NonVacuity.holds` on `<module>.Final`), and unless each proposition the part
publishes has its own (`Certify.Backend.proveCompanion`): the instance of that proposition's own
hypotheses (the message whose code is the exact runtime bytes, the gas within the limit, the call
the driver's statement covers, the composition's), linked to it, proved at a message built from a
call the driver's statement covers, and holding with the three axioms. The driver's companion
cannot stand in for these: it says nothing of the message, the code binding or the gas. A refusal
(`nonvacuity_missing`, `nonvacuity_failed`) comes before any checked row is recorded.

Every name is the driver's (from the request: run, module, contract, tier) or the backend's (its
adapter namespace, read from the environment as `backend_match` reads it, and the fork the
`backend_output` document names); the commands are elaborated as Lean syntax, so the kernel checks
each declaration in the module's environment.
-/

namespace Certify.Backend

open Lean Elab Command Meta Schema

set_option hygiene false in
/-- The declarations both tiers share: the oracle, a journal, the byte binding and the two lemmas
on the backend's MIR view. -/
def commonCommands (n : CertNames) : CommandElabM (Array Command) := do
  let F (s : Name) := mkId (n.final ++ s)
  return #[
    ← `(command| /-- The oracle the driver's source stage is stated under (any oracle suits the backend). -/
        abbrev oracle := SolidCore.Refinement.Shapes.oracle),
    ← `(command| /-- A journal for the backend's MIR view. -/
        def journal0 : Journal := { accounts := [], original := [], warmAddresses := [], warmSlots := [] }),
    ← `(command|
        /-- The backend's runtime bytes are the bytes the driver's statement binds. -/
        theorem runtime_bytes :
            runtime.data.toList.map (·.toNat) = $(F `runtimeBytes) :=
          @of_decide_eq_true _ (instDecidableEqList _ _) (by decide +kernel)),
    ← `(command| /-- Two MIR results with the same view are observed alike. -/
        theorem observe_of_view (call : SolarTV.Call) {r r' : SolarTV.Machine.Halt × SolarTV.Machine.State}
            (h : mirStateView r = mirStateView r') :
            SolarTV.Machine.observe call r.2 r.1 = SolarTV.Machine.observe call r'.2 r'.1 := by
          rcases r with ⟨a, s⟩
          rcases r' with ⟨b, t⟩
          simp only [mirStateView, Prod.mk.injEq] at h
          obtain ⟨hc, hs, -, hw⟩ := h
          have hl : SolarTV.Machine.logs s = SolarTV.Machine.logs t := by
            first | (unfold SolarTV.Machine.logs; rw [hw]) | simp [SolarTV.Machine.logs, hw]
          have ho : SolarTV.Machine.storageOf s = SolarTV.Machine.storageOf t := by
            first | (unfold SolarTV.Machine.storageOf; rw [hs]) | (funext slot; simp [SolarTV.Machine.storageOf, hs])
          cases a <;> cases b <;> simp_all [completion, SolarTV.Machine.observe]),
    ← `(command| /-- The backend's completion of a MIR result and its observable agree on status and data. -/
        theorem completion_observe (call : SolarTV.Call) (r : SolarTV.Machine.Halt × SolarTV.Machine.State) :
            ((completion r.1).1 = .success ↔ (SolarTV.Machine.observe call r.2 r.1).success = true) ∧
              (completion r.1).2.map BitVec.toNat = (SolarTV.Machine.observe call r.2 r.1).output := by
          rcases r with ⟨h, s⟩
          cases h <;> simp [completion, SolarTV.Machine.observe])]

set_option hygiene false in
/-- The certified tier's composition: `spec_to_bytecode : spec_to_bytecode.Statement`. -/
def certifiedCommands (n : CertNames) : CommandElabM (Array Command) := do
  let F (s : Name) := mkId (n.final ++ s)
  let L (s : Name) := mkId (n.lowering ++ s)
  return (← commonCommands n).push (← `(command|
    /-- **Specification to bytecode** (`spec_to_bytecode.Statement`). -/
    theorem spec_to_bytecode : spec_to_bytecode.Statement := by
      intro msg codeBound state substate storage limit gas children fits valid
      obtain ⟨-, ⟨-, -, hcert⟩, -⟩ := $(F `final)
      obtain ⟨c, hc, hca⟩ := hcert (fun _ h => by simp [spec, $(F `spec):ident] at h)
        ctx (by simp [spec, $(F `spec):ident])
      obtain ⟨obs, hrun, -⟩ := hca.translation.terminates _ valid
      obtain ⟨hcore, d, hd⟩ := $(L `deployed_of) hc
      have hchk := $(L `check_stage0)
      have hval := $(L `checkValue_stage0)
      rw [← hcore] at hchk hval
      have hstage := SolidCore.Refinement.Generic.stageAtValueWith oracle hd
        SolidCore.Refinement.Shapes.oracle_sourceEnvOk.ask hchk hval
      have h0 := hstage _ valid obs hrun
      obtain ⟨r0, hr0, hobs0⟩ := Option.map_eq_some_iff.mp h0
      have hmatch := stage_match msg oracle storage journal0
      rw [hr0, Option.map_some] at hmatch
      obtain ⟨r, hr, hview⟩ := Option.map_eq_some_iff.mp hmatch.symm
      have hobs : SolarTV.Machine.observe (callOf msg storage) r.2 r.1 = obs :=
        (observe_of_view _ hview).trans hobs0
      have hfull := full_composition msg codeBound state substate oracle storage journal0 limit gas
        children fits
      have hsrc : sourceResult msg oracle storage = some r := hr
      rw [meterSource, hsrc, Option.map_some] at hfull
      refine ⟨c, hc, hca, obs, hrun, _, hfull, ?_⟩
      obtain ⟨hs, ho⟩ := completion_observe (callOf msg storage) r
      rw [hobs] at hs ho
      by_cases h : gas < required (fees (environment msg))
      · simp [h]
      · simp only [h, ite_false, ↓reduceIte]
        exact ⟨hs, ho, by first | rfl | trivial⟩))

set_option hygiene false in
/-- The compiled tier's composition: `source_to_bytecode : source_to_bytecode.Statement`. -/
def compiledCommands (n : CertNames) : CommandElabM (Array Command) := do
  let F (s : Name) := mkId (n.final ++ s)
  let L (s : Name) := mkId (n.lowering ++ s)
  return (← commonCommands n).push (← `(command|
    /-- **Source to bytecode, through the backend proof** (`source_to_bytecode.Statement`). -/
    theorem source_to_bytecode : source_to_bytecode.Statement := by
      intro msg codeBound state substate storage limit gas children fits valid
      obtain ⟨-, c, hc, hcomp⟩ := $(F `final)
      obtain ⟨obs, hrun, -⟩ := hcomp.terminates _ valid
      obtain ⟨hcore, d, hd⟩ := $(L `deployed_of) hc
      have hchk := $(L `check_stage0)
      have hval := $(L `checkValue_stage0)
      rw [← hcore] at hchk hval
      have hstage := SolidCore.Refinement.Generic.stageAtValueWith oracle hd
        SolidCore.Refinement.Shapes.oracle_sourceEnvOk.ask hchk hval
      have h0 := hstage _ valid obs hrun
      obtain ⟨r0, hr0, hobs0⟩ := Option.map_eq_some_iff.mp h0
      have hmatch := stage_match msg oracle storage journal0
      rw [hr0, Option.map_some] at hmatch
      obtain ⟨r, hr, hview⟩ := Option.map_eq_some_iff.mp hmatch.symm
      have hobs : SolarTV.Machine.observe (callOf msg storage) r.2 r.1 = obs :=
        (observe_of_view _ hview).trans hobs0
      have hfull := full_composition msg codeBound state substate oracle storage journal0 limit gas
        children fits
      have hsrc : sourceResult msg oracle storage = some r := hr
      rw [meterSource, hsrc, Option.map_some] at hfull
      refine ⟨c, obs, hc, hrun, _, hfull, ?_⟩
      obtain ⟨hs, ho⟩ := completion_observe (callOf msg storage) r
      rw [hobs] at hs ho
      by_cases h : gas < required (fees (environment msg))
      · simp [h]
      · simp only [h, ite_false, ↓reduceIte]
        exact ⟨hs, ho, by first | rfl | trivial⟩))

set_option hygiene false in
/-- A call the driver's statement covers, its parts `d`, `v` and `s` (`hcv`), its value a word
(`hv`, from the valid call's `genericValid`, which the driver's valid calls are), and a message whose code is the exact runtime bytes and whose call it is (`msg`, `hcode`,
`hcall`): the tactic steps every companion's proof starts with. -/
def witnessSteps (n : CertNames) (tier : Tier) : CommandElabM (Array (TSyntax `tactic)) := do
  let F (s : Name) := mkId (n.final ++ s)
  let L (s : Name) := mkId (n.lowering ++ s)
  let fork := mkId n.fork
  let call ← if tier == .certified then
      `(tactic| obtain ⟨⟨d, v, s⟩, hcv⟩ : ∃ call, spec.Valid ctx call := by
          obtain ⟨-, ⟨-, -, hcert⟩, -⟩ := $(F `final)
          obtain ⟨_, -, hca⟩ := hcert (fun _ h => by simp [spec, $(F `spec):ident] at h)
            ctx (by simp [spec, $(F `spec):ident])
          exact hca.translation.inhabited)
    else
      `(tactic| obtain ⟨⟨d, v, s⟩, hcv⟩ :
          ∃ call, SolidCore.Refinement.Shapes.genericValid $(L `fns) $(L `storageLit) call := by
          obtain ⟨-, _, -, hcomp⟩ := $(F `final)
          exact hcomp.inhabited)
  return #[call,
    ← `(tactic| have hv : v < 2 ^ 256 := by
          have hg : SolidCore.Refinement.Shapes.genericValid $(L `fns) $(L `storageLit) ⟨d, v, s⟩ := hcv
          obtain ⟨_, _, _, hv', _, _, _, _, _, hc⟩ := Certify.Statement.Companion.genericValid_inst hg
          cases hc
          exact hv'),
    ← `(tactic| obtain ⟨msg, hcode, hcall⟩ :
          ∃ msg : Message $fork, msg.code = runtime ∧ callOf msg s = ⟨d, v, s⟩ :=
          ⟨{ (certify_inhabitant% (Message $fork)) with code := runtime, data := d, value := BitVec.ofNat 256 v },
            rfl, by
              have hval : (BitVec.ofNat 256 v).toNat = v := by
                rw [BitVec.toNat_ofNat]
                exact Nat.mod_eq_of_lt hv
              simp only [callOf, hval]⟩)]

set_option hygiene false in
/-- The proof of `<main>.Satisfiable`: the witness steps, then the composition at that message,
a fresh transaction state, the empty substate, the call's storage, no gas within a limit of 0, and the
runner of no child message (none has gas below 0), closed by `certify_backend_sat`. -/
def mainSatProof (n : CertNames) (tier : Tier) (main : Name) : CommandElabM Term := do
  let fork := mkId n.fork
  let satC := mkId (main ++ `Satisfiable)
  let mainT := mkId main
  let (s0, s1, s2) ← match ← witnessSteps n tier with
    | #[a, b, c] => pure (a, b, c)
    | _ => throwError "backend: the witness steps are three"
  let validTy ← if tier == .certified then `(spec.Valid ctx (callOf msg s))
    else `(SolidCore.Refinement.Shapes.genericValid $(mkId (n.lowering ++ `fns)) $(mkId (n.lowering ++ `storageLit)) (callOf msg s))
  `(by
      delta $satC:ident
      $s0:tactic
      $s1:tactic
      $s2:tactic
      have hvalid : $validTy := by rw [hcall]; exact hcv
      have fits : (0 : Nat) ≤ 0 := Nat.le_refl 0
      have hconc := $mainT msg hcode (certify_inhabitant% TransactionState) Substate.empty s 0 0
        (fun _ _ h => absurd h (Nat.not_lt_zero _)) fits hvalid
      certify_backend_sat [hcode, hvalid, fits, hconc]
        with [msg, (certify_inhabitant% TransactionState), Substate.empty, s, (0 : Nat),
          ((fun _ _ h => absurd h (Nat.not_lt_zero _)) : MessageRunner $fork Nat 0), fits])

set_option hygiene false in
/-- The receipt's declarations: `Receipt`, the proposition `backend_statement` declared as `Statement`,
stated again as its own value (the replay's statement digest is then the proposition's), and
`receipt`. -/
def receiptCommands (n : CertNames) (main : Name) : CommandElabM (Array Command) := do
  let F (s : Name) := mkId (n.final ++ s)
  let stageMatch := mkId (n.adapter ++ `stage_match)
  let mainT := mkId main
  return #[← receiptStatement n main `Receipt,
    ← `(command| theorem receipt : Receipt :=
          ⟨$(F `final), runtime_bytes, @$stageMatch, $mainT⟩)]

set_option hygiene false in
/-- The proof of the receipt's `Satisfiable`: the published statement's conjunct by the driver's
companion, the composition's by its own, and `stage_match`'s binders by a message, the oracle, no
storage and the journal. -/
def receiptSatProof (n : CertNames) (ns main : Name) : CommandElabM Term := do
  let F (s : Name) := mkId (n.final ++ s)
  let fork := mkId n.fork
  let satC := mkId (`_root_ ++ ns ++ `Satisfiable)
  let mainSat := mkId (main ++ `satisfiable)
  `(by
      delta $satC:ident
      certify_backend_sat [$(F `satisfiable), $mainSat]
        with [(certify_inhabitant% (Message $fork)), oracle, ([] : List (Nat × Nat)), journal0])

/-- Records a companion the part added, as the companion of `headline`. -/
def recordCompanion (n headline : Name) : PartM Unit := do
  let ax ← liftCoreM (axiomsOf n)
  PartM.record { name := n.toString, status := .checked, axioms := ax,
                 statement := some (n.getPrefix ++ `Satisfiable).toString, companionOf := some headline.toString }

/-- `ns.satisfiable` by `proof`, elaborated in the certificate's namespace `scope`, the companion of
`headline`; on a refusal its row (`refused`, with the class) is recorded and the part fails, before
any checked row. -/
def companionOrRefuse (scope ns adapter headline : Name) (proof : Term) : PartM Unit := do
  let r ← withScope (fun sc => { sc with currNamespace := scope, openDecls := certOpens adapter }) do
    proveCompanion ns proof
  if let .error (cls, why) := r then
    PartM.record { name := (ns ++ `satisfiable).toString, status := .refused, why := some why,
                   failureClass := some cls, companionOf := some headline.toString }
    throwError why

/-- The statement `backend_statement` declared, or the part is refused. -/
def requireDeclared (n : Name) (part : String) : PartM Unit := do
  unless (← getEnv).contains n do
    throwError "{part}: {n} is not declared (is the run's Backend.<Contract>Statement module imported?)"

/-- The `backend_certificate` part. -/
def backendCertificate : PartM Unit := do
  let c ← read
  let (names, adapter) ← certNames
  let ns := certNamespace c.req
  let some main := mainOf c.req.tier | throwError "backend_certificate: no composition for tier {repr c.req.tier}"
  requireDeclared (ns ++ main ++ `Statement) "backend_certificate"
  let cmds ← if c.req.tier == .certified then certifiedCommands names else compiledCommands names
  elabInCertScope ns adapter cmds
  -- The composition's own companion, before any checked row.
  companionOrRefuse ns (ns ++ main) adapter (ns ++ main) (← mainSatProof names c.req.tier main)
  for s in [`runtime_bytes, main] do
    recordTheorem (ns ++ s)
  recordCompanion (ns ++ main ++ `satisfiable) (ns ++ main)
  PartM.probe "namespace" (toJson ns.toString)

/-- The `backend_receipt` part. -/
def backendReceipt : PartM Unit := do
  let c ← read
  let (names, adapter) ← certNames
  let ns := certNamespace c.req
  let some main := mainOf c.req.tier | throwError "backend_receipt: no composition for tier {repr c.req.tier}"
  unless (← getEnv).contains (ns ++ main) do
    throwError "backend_receipt: {ns ++ main} is not declared (is backend_certificate's module imported?)"
  requireDeclared (ns ++ `Statement) "backend_receipt"
  elabInCertScope ns adapter (← receiptCommands names main)
  -- The replayed statement is the proposition the companion's instance is computed from.
  let some (.defnInfo r) := (← getEnv).find? (ns ++ `Receipt) | throwError "backend_receipt: no Receipt"
  let some (.defnInfo st) := (← getEnv).find? (ns ++ `Statement) | throwError "backend_receipt: no Statement"
  unless r.value == st.value do
    throwError "backend_receipt: {ns ++ `Receipt} is not the proposition {ns ++ `Statement} states"
  -- The receipt's own companion, before its checked row: the replay replays it beside the receipt.
  companionOrRefuse ns ns adapter (ns ++ `receipt) (← receiptSatProof names ns main)
  recordTheorem (ns ++ `receipt)
  recordCompanion (ns ++ `satisfiable) (ns ++ `receipt)
  PartM.probe "statement" (toJson (ns ++ `Receipt).toString)
  PartM.probe "companion" (toJson (ns ++ `satisfiable).toString)

syntax (name := certifyBackendCertificate) "certify_backend_certificate " str : command
syntax (name := certifyBackendReceipt) "certify_backend_receipt " str : command

elab_rules : command
  | `(certify_backend_certificate $r) => runPart "backend_certificate" r.getString (withSyncKernel backendCertificate)
  | `(certify_backend_receipt $r) => runPart "backend_receipt" r.getString (withSyncKernel backendReceipt)

macro_rules | `(#certify backend_certificate $r) => `(certify_backend_certificate $r)
macro_rules | `(#certify backend_receipt $r) => `(certify_backend_receipt $r)

end Certify.Backend
