import Proof.K.History.Completed
import Proof.K.History.Members

/-! Every ordinary declaration of a batch has a rank below the final cut. A
history which covers that cut therefore serves its export. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl Core.Admission
open ExportCore (Route ActiveRow ProviderRow)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} (b : Batch key params log)
  {route : Route} {a : Air} {r : Frame} {out : List Event} {bus : Nat} {index : F}
  {core : J0.Digest}

theorem point_rank_lt (checks : MemberChecks key) (member : a ∈ key.circuit.airs)
    (active : ActiveRow route a params r out b.events) (selected : route.air ∈ [201,202,203,204]) :
    (Point.rank route.air r).val < 2 ^ 28 :=
  (Spans.point_bounds b.evaluated checks.spans
    (Completed.point_request checks.points member active selected)).2.2.2

/-- Serve an ordinary export from the declaration already in the history. -/
theorem point_at_end (layout : Layout key) (setup : Setup params log) (checks : MemberChecks key)
    (before : b.Earlier ids ds (2 ^ 28)) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out b.events bus index core)
    (selected : route.air ∈ [201,202,203,204]) : Serves ids log ds core := by
  intro later Γ inc run Δ ag
  obtain ⟨_, replay⟩ := setup.replay
  have seed := ExportCore.SetupLogged.of_replay ExportCore.layout_checked replay
  have early : b.Earlier ids later (2 ^ 28) := before.weaken inc
  obtain ⟨name, published⟩ := early.published run.reaches member provider.active selected
    (b.point_rank_lt checks member provider.active selected)
  have fields := Point.exported_fields published
  rw [Point.point_index member provider.active selected layout.points b.evaluated name] at fields
  refine ⟨_, provider.core_hash seed b.logged,
    declaration_agrees layout setup member provider.active b.logged ?_ run ag
      (Point.entryMeaning_of_point layout.points.theoremRow layout.terms member provider selected
        b.logged setup.good (b.store ids layout setup).external fields.1 fields.2)⟩
  simp at selected ⊢
  omega

end VLean.K.History.Batch
