import Proof.EndToEnd.Readback.Wrappers
import Proof.K.History.Installation
import Proof.TermAdmission.PublicSupport

/-! A fresh point is checked in the earlier environment before asking
whether it implements a reserved declaration. In particular every
constant used in the test has a type there. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Core.Admission TermAdmission
open EndToEnd.Pins (Index Named label wrappers)
open Slot.Reserved (addressPin pinDigests_of_replay)
open ExportCore (ActiveRow Route)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {ds : List Declaration} {Γ : Core.Families.Context} {q : Core.Admission.Point}

structure TypedPoint (Γ : Core.Families.Context) (q : Core.Admission.Point) : Prop where
  type : References (HasType Γ) q.type
  body : ∀ v, q.value.body? = some v → References (HasType Γ) v

theorem TypedPoint.of_step {auth : Core.Admission.Point → Prop}
    (step : PointStep auth Γ q (publishPoint Γ q)) : TypedPoint Γ q := by
  cases step with
  | admit _ _ closed _ formation body _ =>
    obtain ⟨_, checked, _⟩ := formation
    refine ⟨closedCheckReferences (Γ := Γ) (fun _ known => known) checked closed.1, ?_⟩
    intro v h
    obtain ⟨scope, _, check, _⟩ := body v h
    exact closedCheckReferences (Γ := Γ) (fun _ known => known) check scope.1

variable (b : Batch key params log) (ids : Assignment)

theorem typed_point (layout : Layout key) (setup : Setup params log) (checks : PackageChecks key)
    (named : Named params ids) (retain : Retains key params ids log)
    (backed : Backing key params log b.events)
    {route : Route} {a : Air} {r : Frame} {out : List Event}
    (mem : a ∈ key.circuit.airs) (live : ActiveRow route a params r out b.events)
    (selected : route.air ∈ [201,202,203,204]) (ok : Admitted ids log ds Γ)
    (imports : Supplies ids log ds b.events) (before : b.Earlier ids ds (Point.rank route.air r).val)
    (packages : b.Blocks ids Γ (Point.rank route.air r).val) :
    let q := (b.reading ids).point route.air r (ids.name (ids.slot (route.entry params r).address))
    Fresh Γ q.index → TypedPoint Γ q := by
  intro q fresh
  have observed := b.observed_of_evidence ids layout setup checks.interfaces checks.nested.arities
    checks.recFields.blocks.requests checks.nested.ranks ok (ok.evidence retain)
    (b.metadata_of_history ids layout setup checks named retain backed ok imports)
  have injective := b.local_injective ids layout setup checks.nested.identity
    (b.familyIds layout setup checks.nested.identity.names checks.interfaces)
  obtain ⟨Δ, rows, unused, replay⟩ := b.judgments_before ids layout setup ok imports before packages
    ⟨_, b.pending_of_observed ids injective observed⟩
  have binding := Point.binding_of_row layout.points b.evaluated layout.terms layout.addresses
    b.logged (b.store ids layout setup) mem live selected
    (ids.name (ids.slot (route.entry params r).address))
  have same : q.index = ids.slot (route.entry params r).address := binding.index
  rw [same] at fresh
  exact TypedPoint.of_step (auth := fun _ => True) (replay
    (live.pointStep layout.points b.evaluated mem selected rows (unused _ fresh) trivial))

end VLean.K.History.Batch
