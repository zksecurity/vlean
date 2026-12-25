import Proof.K.History.Evidence.Counts
import Proof.K.History.Quotient
import Proof.EndToEnd.Readback.Recursors.Assignment

/-! Carry the address evidence along the same history on which the
judgments are replayed. A point or quotient adds no family members. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Core.Admission
open Core.Families (Context)
open ExportCore (Route ActiveRow)

def Retains (ids : Assignment) (log : Log) : Prop :=
  ∀ ds Γ, ids.keep ds Γ ↔ Evidence ids log ds

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context}

theorem Evidence.transport {other : Assignment} (same : ids.slot = other.slot)
    (h : Evidence ids log ds) : Evidence other log ds := by
  have count : ∀ {i u}, CountAt ids log i u → CountAt other log i u := by
    unfold CountAt Assignment.address
    rw [same]
    exact fun h => h
  have block : ∀ {B}, BlockEvidence ids log B → BlockEvidence other log B := by
    intro B source
    refine ⟨?_, ?_, fun e mem => count (source.counts e mem)⟩
    · rw [← same]
      exact source.rooted
    · unfold Assignment.address
      rw [← same]
      exact source.pairs
  exact ⟨fun mem => block (h.ordinary mem),
    fun mem => ⟨block (h.nested mem).original, fun a hit => count ((h.nested mem).auxiliary a hit)⟩⟩

theorem assign_with_evidence (setup : Setup params log) :
    ∃ ids : Assignment, ids.slot = EndToEnd.Encoder.addressSlot ∧ Retains ids log ∧
      EndToEnd.Pins.Named params ids ∧ EndToEnd.Recursors.Linked log ids := by
  obtain ⟨ids, slot, _, named, linked⟩ :=
    EndToEnd.Recursors.assign setup (fun _ _ => True)
  exact ⟨{ ids with keep := fun ds _ => Evidence ids log ds }, slot,
    fun _ _ => ⟨Evidence.transport rfl, Evidence.transport rfl⟩, named, linked⟩

theorem Admitted.evidence (ok : Admitted ids log ds Γ) (retain : Retains ids log) :
    Evidence ids log ds :=
  (retain ds Γ).mp ok.invariant

theorem Retains.start (retain : Retains ids log) : ids.keep [] Core.Admission.empty :=
  (retain _ _).mpr Evidence.empty

namespace Batch
variable (b : Batch key params log) (ids : Assignment)

theorem quotient_conditions (retain : Retains ids log) : b.QuotientConditions ids := by
  constructor
  intro ds Γ i a r out _ _ ok _ _ _ q _
  exact (retain _ _).mpr ((ok.evidence retain).quotient q)

/-- The reserved declarations are checked at their actual point rows. -/
def PointPolicy : Prop :=
  ∀ {ds Γ} {route : Route} {a : Air} {r : Frame} {out : List Event},
    a ∈ key.circuit.airs → ActiveRow route a params r out b.events →
    route.air ∈ [201,202,203,204] →
    Admitted ids log ds Γ → Supplies ids log ds b.events →
    b.Earlier ids ds (Point.rank route.air r).val → b.Blocks ids Γ (Point.rank route.air r).val →
    let q := (b.reading ids).point route.air r (ids.name (ids.slot (route.entry params r).address))
    Fresh Γ q.index → q.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks ds) (canonical ds) q = true

theorem authorizes (retain : Retains ids log) (policy : b.PointPolicy ids) :
    b.Authorizes ids := by
  constructor
  intro ds Γ route a r out mem live selected ok imports earlier blocks q fresh
  exact ⟨policy mem live selected ok imports earlier blocks fresh,
    (retain _ _).mpr ((ok.evidence retain).point q)⟩

end Batch
end VLean.K.History
