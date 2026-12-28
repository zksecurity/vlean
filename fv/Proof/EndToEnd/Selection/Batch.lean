import Proof.EndToEnd.Selection.Archive
import Proof.EndToEnd.Selection.Point

/-! Completing both histories for a batch. We install all of its
declarations in the source, then replay just the ones with a permitted
set in the target. An imported declaration is already present in the
target when the batch starts. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open K.History K.AxiomSets K.ExportCore

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds start kept : List Declaration} {Γ Δ : Context} {b : Batch key params log} {claim : Claim}
  {bound : List J0.Digest} {core : J0.Digest}

theorem backed {a : Air} {r : Frame} {out : List Event} {bus : Nat} {index : F} {route : Route}
    (env : SelectionSetup key params log ids) (checks : Checks key)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out b.events bus index core)
    (past : Available b ids bound Δ (2 ^ 28)) :
    K.Backed log (Selected ids log bound Δ) core := by
  obtain ⟨_,replay⟩ := env.setup.replay
  refine ⟨_, provider.core_hash (.of_replay layout_checked replay) b.logged, ?_⟩
  intro under u ty opening
  have air := (Source.local_of_type env.setup provider.listed opening).1
  exact past.all env.layout (Source.within_of_active b ids env.setup checks.sources member
    provider.active air under)

theorem rules (env : SelectionSetup key params log ids) (backing : Batch.Backing key params log b.events) :
    b.Conditions ids ∧ b.Install ids ∧ b.PackageExports ids := by
  obtain ⟨policy, families⟩ := env.rules.batches b backing
  have inputs := b.inputs_of_policy ids env.layout env.setup env.rules.packages env.rules.providers
    env.rules.retain env.rules.named backing families
  have conditions := b.conditions_of_observed ids env.layout env.setup env.rules.packages
    env.rules.named env.rules.retain policy backing
  have install : b.Install ids := b.install_of_packages ids env.layout env.setup env.rules.packages backing
    env.rules.named env.rules.linked env.rules.retain conditions inputs
  exact ⟨conditions, install, b.exports_of_install env.layout env.setup env.rules.packages.nested.members
    env.setup.functional conditions install⟩

/-- The non-point packages to replay at each rank. -/
def Rows (b : Batch key params log) (ids : Assignment) (bound : List J0.Digest) : Prop :=
  ∀ {ds Γ start Θ}, Admitted ids log ds Γ → Supplies ids log ds b.events → Inputs ids log ds start b.events →
    b.Earlier ids ds (2^28) → b.Members ids ds (2^28) →
    (∃ arity, b.Pending ids Γ arity) → Admits start Θ → Sources b ids bound ds start Θ →
    ∀ n < 2 ^ 28, LocalStep b ids bound ds start n (· ∈ [211,212,213,214,242])

theorem select (env : SelectionSetup key params log ids) (checks : Checks key)
    (backing : Batch.Backing key params log b.events) (rows : Rows b ids bound)
    (full : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (logged : K.AxiomSets.SetupLogged params log) (signed : Union.EmptySigned params)
    (allowed : ∀ a ∈ bound, K.AxiomSets.Permitted log claim a)
    (selected : Selection ds kept Δ) (inputs : Inputs ids log ds kept b.events)
    (archive : Archive key params log ids bound ds kept Δ)
    (prior : K.ImportsBacked log (Selected ids log bound Δ) b.events) :
    ∃ later Ξ more Θ, b.Trace ids ds later ∧ Admitted ids log later Ξ ∧
      List.IsSuffix kept more ∧ Selection later more Θ ∧ Available b ids bound Θ (2 ^ 28) ∧
      b.Earlier ids later (2 ^ 28) ∧ b.Members ids later (2 ^ 28) ∧
      Archive key params log ids bound later more Θ := by
  obtain ⟨policy, families⟩ := env.rules.batches b backing
  have packages := b.inputs_of_policy ids env.layout env.setup env.rules.packages env.rules.providers
    env.rules.retain env.rules.named backing families
  have conditions := b.conditions_of_observed ids env.layout env.setup env.rules.packages
    env.rules.named env.rules.retain policy backing
  obtain ⟨later, Ξ, trace, valid, earlier, members⟩ :=
    b.complete_with_trace ids env.layout env.setup env.rules.packages backing env.rules.named
      env.rules.linked env.rules.retain conditions packages full imports
  have supply : Supplies ids log later b.events := imports.extend trace.grows
  have first := selected.extend trace.grows
  have shifted : Inputs ids log later kept b.events := inputs.extend trace.grows (List.suffix_refl _)
  have pending := conditions.pending valid supply
  have origins := archive.sources backing inputs trace
  have localRows := rows valid supply shifted earlier members pending selected.admitted origins
  obtain ⟨more, Θ, extend, next, all⟩ := available
    (n := 2 ^ 28) (b := b) (bound := bound)
    (fun n lt => step_of_rows env checks first prior
      (point_step env checks valid supply earlier members pending logged signed allowed shifted)
      (localRows n lt)) first
  exact ⟨later, Ξ, more, Θ, trace, valid, extend, next, all, earlier, members,
    (origins.extend selected.admitted next.admitted extend).complete all⟩

end VLean.EndToEnd.Selection
