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

/-- At each rank, only local rows whose own sets fit the bound need
replaying. The ordinary point lemma supplies the first conjunct once
implicit pin availability is established. -/
def Rows (b : Batch key params log) (ids : Assignment) (bound : List J0.Digest) : Prop :=
  ∀ {ds Γ}, Admitted ids log ds Γ → Supplies ids log ds b.events →
    b.Earlier ids ds (2^28) → b.Members ids ds (2^28) →
    (∃ arity, b.Pending ids Γ arity) →
    ∀ n < 2 ^ 28, LocalStep b ids bound ds n (· ∈ [201,202,203,204]) ∧
                  LocalStep b ids bound ds n (· ∈ [211,212,213,214,242])

theorem select (env : SelectionSetup key params log ids) (checks : Checks key)
    (backing : Batch.Backing key params log b.events) (rows : Rows b ids bound)
    (full : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (selected : Selection ds kept Δ)
    (prior : K.ImportsBacked log (Selected ids log bound Δ) b.events) :
    ∃ later Ξ more Θ, List.IsSuffix ds later ∧ Admitted ids log later Ξ ∧
      List.IsSuffix kept more ∧ Selection later more Θ ∧ Available b ids bound Θ (2 ^ 28) := by
  obtain ⟨conditions, install, _⟩ := rules (b := b) env backing
  obtain ⟨past, ctx, grows, current, before⟩ :=
    b.earlier ids (limit := 2 ^ 28) env.layout env.setup conditions
      (b.packages_of_install env.rules.packages.nested.members install) full imports
  obtain ⟨later, Ξ, inc, valid, members⟩ :=
    install .full current (imports.extend grows) before
  have supply : Supplies ids log later b.events := imports.extend (grows.trans inc)
  have first := selected.extend (grows.trans inc)
  have localRows := rows valid supply (before.weaken inc) members (conditions.pending valid supply)
  obtain ⟨more, Θ, extend, next, all⟩ := available
    (n := 2 ^ 28) (b := b) (bound := bound)
    (fun n lt => step_of_rows env checks first prior (localRows n lt).1 (localRows n lt).2) first
  exact ⟨later, Ξ, more, Θ, grows.trans inc, valid, extend, next, all⟩

end VLean.EndToEnd.Selection
