import Proof.K.History.Stage.Policy
import Proof.EndToEnd.Published
import Proof.EndToEnd.Context
import Proof.EndToEnd.Soundness
import Proof.EndToEnd.Readback.Names
import Proof.K.History.Packages
import Proof.K.History.Replay

/-! The production game and the admission history. The opening identifies
the theorem slot by its address. All declarations used to interpret the
claim must come from one history, but unrelated exports need not satisfy
the consumer's axiom policy. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl Core.Admission TermAdmission TermAdmission.PublicRename
open Core.Families (Context)
open J0.Encoding (logOf)
open K.History (Assignment Layout Batch)
attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress
universe u

variable {key : OracleCircuit} {p : Equiv.Perm Block} {seen : Finset Block}
  {c : Claim} {e : K.Entry} {ids : Assignment} {ds : List Declaration} {Γ : Context}

/-- The consumer's actual tag-66 opening forces the slot to have a type
in the environment serving this export. -/
theorem StatementOpening.used (statement : StatementOpening p seen c e)
    (meaning : K.Judgment.EntryMeaning Γ (K.Judgment.references (logOf p seen) ids.slot)
      (logOf p seen) e) : ¬Fresh Γ (ids.slot e.address) := by
  obtain ⟨_, ty, _, info⟩ := statement.headers
  have opened : K.Slot.TypeOpening (logOf p seen) e.info (ofNat c.target.levelParams.length) ty :=
    ⟨66, List.replicate 6 0, [ty], info, rfl⟩
  exact fun fresh => fresh _ _ 0 (meaning.type opened)

/-- A subhistory for the permission check. The owner of the theorem
must be retained, possibly with another admitted proof. The opening
and the recorded history determine its translated header. The names
interpreted directly by the model must agree before the renaming. -/
structure Slice (ids : Assignment) (log : J0.Log) (ds : List Declaration)
    (c : Claim) (e : K.Entry) where
  kept : List Declaration
  context : Context
  projection : K.Projection ds kept
  admitted : Admits kept context
  retains : ∀ d ∈ ds, ∀ n, (ids.slot e.address, n) ∈ d.constants →
    ∃ other ∈ kept, K.Replay d other
  standard : StandardAxiomsOnly kept
  fixed : FixedAgreement ids log c e
  dependencies : ∀ names : Equiv.Perm ConLeche.Name,
    names ConLeche.eqName = ConLeche.eqName → LitFixed names →
    SharedNames log c ids.slot kept names →
    ∀ d, Encoder.Reachable c d → ∀ k ∈ d.constants,
      ∃ src ∈ ConLeche.constantsOf (translate kept), ConstantMatch names src k

theorem Slice.matching (slice : Slice ids (logOf p seen) ds c e)
    (ok : K.History.Admitted ids (logOf p seen) ds Γ) (used : ¬Fresh Γ (ids.slot e.address))
    (statement : StatementOpening p seen c e) (good : ¬J0.Bad (logOf p seen)) :
    ∃ names : Equiv.Perm ConLeche.Name, names ConLeche.eqName = ConLeche.eqName ∧
      LitFixed names ∧ MatchedAdmittedClaim names c := by
  obtain ⟨recorded, published⟩ := ok.project slice.projection slice.admitted used slice.retains
  obtain ⟨ρ, eq, fixed, target, shared⟩ := renaming_of_visible statement good slice.fixed
  refine ⟨ρ, eq, fixed, ?_⟩
  refine statement.matched_of_published good ids.distinct recorded slice.admitted slice.standard
    published ?_ (shared _ recorded) ?_
  · obtain ⟨_, _, _, _, _, _, _, _, run, addr, _⟩ := statement
    rw [target, addr, run.target_name good]
  · intro k mem
    obtain ⟨_, _, _, _, _, _, _, _, run, _⟩ := statement
    obtain ⟨d, member, has⟩ := List.mem_flatMap.mp mem
    exact slice.dependencies ρ eq fixed (shared _ recorded) d (run.context_iff.mp member) k has

/-- Remaining deterministic obligations for a fixed choice of addresses
and names. The local rule proofs are independent of the claim's syntax.
Projection to the authorized dependencies uses the consumer opening. -/
structure HistoryRules (key : OracleCircuit) (params : Array F) (log : J0.Log)
    (ids : Assignment) : Prop where
  retain : K.History.Retains key params ids log
  packages : Batch.PackageChecks key
  providers : K.History.Stage.SealTypes.checkInventory key = true
  named : Pins.Named params ids
  linked : Recursors.Linked log ids
  batches : ∀ b : Batch key params log, Batch.Backing key params log b.events →
    b.PointPolicy ids ∧ b.PackagePolicy ids

theorem published_of_schedule {params : Array F} {core : J0.Digest} {earlier : List J0.Digest}
    (layout : Layout key) (setup : K.History.Setup params (logOf p seen))
    (order : K.Schedule key params p seen (core :: earlier))
    (opening : K.Entry.Opens (logOf p seen) core e)
    (statement : StatementOpening p seen c e)
    (rules : HistoryRules key params (logOf p seen) ids) :
    ∃ ds Γ, K.History.Admitted ids (logOf p seen) ds Γ ∧ ¬Fresh Γ (ids.slot e.address) ∧
      ∀ d ∈ core :: earlier, K.History.Serves ids (logOf p seen) ds d := by
  have members := rules.packages.nested.members
  have arities := rules.packages.nested.arities
  obtain ⟨ds, Γ, history, serves⟩ := order.interpret layout.keys rules.retain.start
    (K.History.batchStep layout setup members arities fun b backing => by
      obtain ⟨policy, families⟩ := rules.batches b backing
      have inputs := b.inputs_of_policy ids layout setup rules.packages rules.providers
        rules.retain rules.named backing families
      have conditions := b.conditions_of_observed ids layout setup rules.packages
        rules.named rules.retain policy backing
      have install : b.Install ids := b.install_of_packages ids layout setup rules.packages backing
        rules.named rules.linked rules.retain conditions inputs
      exact ⟨conditions, install,
        b.exports_of_install layout setup members (J0.functional_logOf _ _) conditions install⟩)
  have entry := serves core List.mem_cons_self (List.suffix_refl _) history (K.History.agrees_self _)
  exact ⟨ds, Γ, history, statement.used (entry.read setup.good opening), serves⟩

theorem soundness_of_history (layout : Layout key)
    (interpret : ∀ {p : Equiv.Perm Block} {seen : Finset Block} {params : Array F}
      {core earlier c e}, K.History.Setup params (logOf p seen) →
      K.Schedule key params p seen (core :: earlier) →
      K.Entry.Opens (logOf p seen) core e → StatementOpening p seen c e →
      ∃ ids, HistoryRules key params (logOf p seen) ids ∧
        ∀ {ds Γ}, K.History.Admitted ids (logOf p seen) ds Γ →
          ¬Fresh Γ (ids.slot e.address) →
          (∀ d ∈ core :: earlier, K.History.Serves ids (logOf p seen) ds d) →
          Nonempty (Slice ids (logOf p seen) ds c e)) :
    Soundness.{u} (systemFor key) := by
  intro V _ a b
  apply game_bound a b
  intro p c seen accepted budget good
  obtain ⟨pub, perm, seen', core, _, prepared, clean, encoded, derived⟩ :=
    kernelEvidence_of_experiment (kernel_shapes_of_decode layout.keys.candidate) accepted budget good
  obtain ⟨e, opening, statement⟩ := statementOpening_of_encoded encoded
  obtain ⟨_, _, run, le⟩ := prepared.kernelRun
  have setup := K.History.Setup.of_run run le clean
  have header := K.ExportCore.setupLogged_of_mem_support run le
  change Derived key (pub.setup.params .K) perm seen' core at derived
  obtain ⟨_, order⟩ := (K.derived_iff_scheduled layout.keys layout.core clean header
    prepared.exportsLogged).mp derived
  obtain ⟨ids, rules, project⟩ := interpret setup order opening statement
  obtain ⟨_, _, history, used, serves⟩ := published_of_schedule layout setup order opening statement rules
  obtain ⟨slice⟩ := project history used serves
  obtain ⟨ρ, eq, fixed, matched⟩ := slice.matching history used statement clean
  exact matched.hasModel V eq fixed ρ.injective

end VLean.EndToEnd
