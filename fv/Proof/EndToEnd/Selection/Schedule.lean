import Proof.EndToEnd.Selection.Exports

/-! Follow the same checked export order twice, once for all admitted
declarations and once for those selected by the consumer's bound.
Judgments are available again under the pins of each later selection.
Imported declarations in the bound have a type in that selection. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open J0.Encoding (logOf)
open K.History K.AxiomSets

variable {key : OracleCircuit} {params : Array F} {ids : Assignment}
  {p : Equiv.Perm Block} {seen : Finset Block} {cores : List J0.Digest}
  {bound : List J0.Digest}

theorem schedule {claim : Claim} (env : SelectionSetup key params (logOf p seen) ids) (checks : Checks key)
    (logged : K.AxiomSets.SetupLogged params (logOf p seen)) (signed : Union.EmptySigned params)
    (allowed : ∀ a ∈ bound, Permitted (logOf p seen) claim a)
    (order : K.Schedule key params p seen cores)
    (rows : ∀ b : Batch key params (logOf p seen), Batch.Backing key params (logOf p seen) b.events →
      Rows b ids bound) :
    ∃ ds Γ kept Δ, Admitted ids (logOf p seen) ds Γ ∧ Selection ds kept Δ ∧
      ∀ core ∈ cores, Serves ids (logOf p seen) ds core ∧
        Ready ids (logOf p seen) ds kept core ∧
        K.Backed (logOf p seen) (Selected ids (logOf p seen) bound Δ) core := by
  have step : BatchStep key params p seen ids := K.History.batchStep env.layout env.setup env.rules.packages.nested.members
    env.rules.packages.nested.arities (ids := ids) fun _ backing => rules env backing
  induction order with
  | empty => exact ⟨[], _, [], _, ⟨.empty, .empty, env.rules.retain.start⟩, empty _, by simp⟩
  | @next prior core w imp exp events trace route air r out bus idx order _ batch earlier opened member provider ih =>
    obtain ⟨ds, Γ, kept, Δ, valid, selected, served⟩ := ih
    have inputs : Supplies ids (logOf p seen) ds events :=
      supplies_of_batch env.layout.keys batch (fun i h => (served _ (earlier i h)).1)
    have replayable : Inputs ids (logOf p seen) ds kept events := by
      intro later Ξ inc ok more Θ sub selected target ag
      exact batch.imported env.layout.keys fun i h =>
        (served _ (earlier i h)).2.1 inc ok sub selected ag
    have small : K.ImportsBacked (logOf p seen) (Selected ids (logOf p seen) bound Δ) events :=
      batch.imported env.layout.keys (fun i h => (served _ (earlier i h)).2.2)
    obtain ⟨past, Ξ, inc, full, serve⟩ :=
      step valid batch order earlier inputs opened member provider
    obtain ⟨_,replay⟩ := env.setup.replay
    have sources := order.producers_of_imports env.layout.keys env.layout.stores
      (.of_replay K.ExportCore.layout_checked replay) batch earlier
    let b : Batch key params (logOf p seen) :=
      ⟨w, events, batch.expressionBatch env.layout.keys env.layout.stores, batch.logged, sources⟩
    have backing : Batch.Backing key params (logOf p seen) b.events :=
      Batch.backing_of_schedule env.layout env.setup batch order earlier
    obtain ⟨later, Ξ', more, Θ, grow, valid', add, selected', all, points, members⟩ :=
      select env checks backing (rows b backing) full (inputs.extend inc)
        logged signed allowed (selected.extend inc) (replayable.extend inc (List.suffix_refl _)) small
    refine ⟨later, Ξ', more, Θ, valid', selected', ?_⟩
    intro d mem
    rcases List.mem_cons.mp mem with rfl | old
    · have stepReady : Ready ids (logOf p seen) later more _ := ready_export (b := b) env logged backing member provider (serve.extend grow)
        (inputs.extend (inc.trans grow)) (replayable.extend (inc.trans grow) add)
        points members selected'.admitted all
      exact ⟨serve.extend grow, stepReady, backed env checks member provider all⟩
    · obtain ⟨ready, laterReady, e, opening, typed⟩ := served _ old
      exact ⟨ready.extend (inc.trans grow), laterReady.extend (inc.trans grow) add, e, opening,
        typed.extend selected.admitted selected'.admitted add⟩

theorem target {c : Claim} {e : K.Entry} {core : J0.Digest}
    (env : SelectionSetup key params (logOf p seen) ids) (checks : Checks key)
    (logged : K.AxiomSets.SetupLogged params (logOf p seen)) (signed : Union.EmptySigned params)
    (order : K.Schedule key params p seen (core :: cores))
    (opening : K.Entry.Opens (logOf p seen) core e) (statement : StatementOpening p seen c e)
    (rows : ∀ bound : List J0.Digest, bound.length ≤ 3 →
      (∀ a ∈ bound, Permitted (logOf p seen) c a) →
      ∀ b : Batch key params (logOf p seen), Batch.Backing key params (logOf p seen) b.events →
        Rows b ids bound) :
    ∃ ds Γ kept Δ, Admitted ids (logOf p seen) ds Γ ∧ Selection ds kept Δ ∧
      HasType Δ (ids.slot e.address) := by
  obtain ⟨bound, len, allowed, set, sorted⟩ := Source.statement_bound statement
  obtain ⟨ds, Γ, kept, Δ, full, selected, serves⟩ :=
    schedule env checks logged signed allowed order (rows bound len allowed)
  obtain ⟨_, ty, _, info⟩ := statement.headers
  have typed : K.Slot.TypeOpening (logOf p seen) e.info (ofNat c.target.levelParams.length) ty :=
    ⟨66, List.replicate 6 0, [ty], info, rfl⟩
  exact ⟨ds, Γ, kept, Δ, full, selected, (serves core List.mem_cons_self).2.2.read env.setup.good
    opening ⟨_, set, sorted, List.Subset.refl _⟩ typed⟩

end VLean.EndToEnd.Selection
