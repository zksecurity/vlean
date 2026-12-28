import Proof.K.History.Reuse.Shapes
import Proof.K.History.Evidence.RuleHistory
import Proof.K.History.Evidence.Fields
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

def Retains (key : OracleCircuit) (params : Array F) (ids : Assignment) (log : Log) : Prop :=
  ∀ ds Γ, ids.keep ds Γ ↔ Evidence ids log ds ∧ Fields ids log ds ∧
    RuleHistory key params log ids ds ∧ Reuse.Placements key params log ids ds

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

namespace Fields

theorem empty : Fields ids log [] := by
  constructor <;> simp

theorem point (h : Fields ids log ds) (p) : Fields ids log (.point p :: ds) := by
  constructor
  · intro B mem
    exact h.ordinary ((List.mem_cons.mp mem).resolve_left (by simp))
  · intro q mem
    exact h.nested ((List.mem_cons.mp mem).resolve_left (by simp))

theorem quotient (h : Fields ids log ds) (p) : Fields ids log (.quotient p :: ds) := by
  constructor
  · intro B mem
    exact h.ordinary ((List.mem_cons.mp mem).resolve_left (by simp))
  · intro q mem
    exact h.nested ((List.mem_cons.mp mem).resolve_left (by simp))

theorem add_family (h : Fields ids log ds) {B} (row : FamilyFields ids log B) :
    Fields ids log (.family B :: ds) := by
  constructor
  · intro b mem
    rcases List.mem_cons.mp mem with eq|past
    · cases eq; exact row
    · exact h.ordinary past
  · intro q mem
    exact h.nested ((List.mem_cons.mp mem).resolve_left (by simp))

theorem add_nested (h : Fields ids log ds) {p} (row : NestedFields ids log p) :
    Fields ids log (.nested p :: ds) := by
  constructor
  · intro B mem
    exact h.ordinary ((List.mem_cons.mp mem).resolve_left (by simp))
  · intro q mem
    rcases List.mem_cons.mp mem with eq|past
    · cases eq; exact row
    · exact h.nested past

theorem transport {other : Assignment} (same : ids.slot = other.slot)
    (h : Fields ids log ds) : Fields other log ds := by
  cases ids; cases other
  dsimp only at same
  cases same
  exact ⟨fun mem => ⟨⟨(h.ordinary mem).former, (h.ordinary mem).ctor⟩, (h.ordinary mem).recursor⟩,
    fun mem => ⟨⟨(h.nested mem).former, (h.nested mem).ctor⟩, (h.nested mem).recursor⟩⟩

end Fields

theorem assign_with_evidence (key : OracleCircuit) (setup : Setup params log) :
    ∃ ids : Assignment, ids.slot = EndToEnd.Encoder.addressSlot ∧ Retains key params ids log ∧
      EndToEnd.Pins.Named params ids ∧ EndToEnd.Recursors.Linked log ids := by
  obtain ⟨ids, slot, _, named, linked⟩ :=
    EndToEnd.Recursors.assign setup (fun _ _ => True)
  let keep := fun ds (_ : Context) =>
    Evidence ids log ds ∧ Fields ids log ds ∧ RuleHistory key params log ids ds ∧ Reuse.Placements key params log ids ds
  exact ⟨{ ids with keep := keep }, slot,
    fun _ _ => ⟨And.imp (Evidence.transport rfl)
      (And.imp (Fields.transport rfl)
        (And.imp (RuleHistory.transport rfl) (Reuse.Placements.transport rfl))),
      And.imp (Evidence.transport rfl)
      (And.imp (Fields.transport rfl)
        (And.imp (RuleHistory.transport rfl) (Reuse.Placements.transport rfl)))⟩, named, linked⟩

theorem Admitted.evidence (ok : Admitted ids log ds Γ) (retain : Retains key params ids log) :
    Evidence ids log ds :=
  ((retain ds Γ).mp ok.invariant).1

theorem Admitted.fields (ok : Admitted ids log ds Γ) (retain : Retains key params ids log) :
    Fields ids log ds :=
  ((retain ds Γ).mp ok.invariant).2.1

theorem Admitted.rules (ok : Admitted ids log ds Γ) (retain : Retains key params ids log) :
    RuleHistory key params log ids ds :=
  ((retain ds Γ).mp ok.invariant).2.2.1

theorem Admitted.placements (ok : Admitted ids log ds Γ) (retain : Retains key params ids log) :
    Reuse.Placements key params log ids ds :=
  ((retain ds Γ).mp ok.invariant).2.2.2

theorem Retains.start (retain : Retains key params ids log) : ids.keep [] Core.Admission.empty :=
  (retain _ _).mpr ⟨Evidence.empty, Fields.empty, by simp [RuleHistory, Reuse.Placements]⟩

namespace Batch
variable (b : Batch key params log) (ids : Assignment)

theorem quotient_conditions (retain : Retains key params ids log) : b.QuotientConditions ids := by
  constructor
  intro ds Γ i a r out _ _ ok _ _ _ q _
  exact (retain _ _).mpr ⟨(ok.evidence retain).quotient q, (ok.fields retain).quotient q,
      (ok.rules retain).add trivial, (ok.placements retain).add trivial⟩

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

theorem authorizes (retain : Retains key params ids log) (policy : b.PointPolicy ids) :
    b.Authorizes ids := by
  constructor
  intro ds Γ route a r out mem live selected ok imports earlier blocks q fresh
  exact ⟨policy mem live selected ok imports earlier blocks fresh,
    (retain _ _).mpr ⟨(ok.evidence retain).point q, (ok.fields retain).point q,
      (ok.rules retain).add trivial, (ok.placements retain).add trivial⟩⟩

end Batch
end VLean.K.History
