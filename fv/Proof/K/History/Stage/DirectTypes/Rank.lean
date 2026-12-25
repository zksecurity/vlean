import Proof.K.History.Installation

/-! The slot record of a member has the rank at which its row publishes it.

A row that answers a request for coordinates names a slot and a rank. Its slot
record ends at the same rank, for each of the sixteen rows that publish a
member. So every member that the batch declares has a bound root at the last
rank of its record. -/
set_option autoImplicit false
namespace VLean.K.History.Stage
open Swirl J0 Expressions ExportCore
open Family.RuleFields (Published)
open Family.Relative (Bound)
open Family.DirectBatch (Rule IsRoute)
open Slot.FamilyIds (Coords Place places)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  {q id : F} {at_ : Coords} {p : Place} {a : Air} {r : Frame} {out : List Event} {j : Nat}

/-- The batch has a slot record for `id` with this last rank. -/
def Ends (events : List Event) (id last : F) : Prop :=
  ∃ (kind u ty v hasValue ax : F) (tail : List F),
    ((7, id :: kind :: u :: ty :: v :: hasValue :: ax :: last :: tail), (1 : F)) ∈ events

theorem Ends.eq {id last last' : F} (h : Ends b.events id last) (h' : Ends b.events id last') :
    last = last' := by
  obtain ⟨_, _, _, _, _, _, _, sent⟩ := h
  obtain ⟨_, _, _, _, _, _, _, sent'⟩ := h'
  have same := Slot.PointNames.slot_agrees b.evaluated sent sent'
  simp only [List.cons.injEq] at same
  exact same.2.2.2.2.2.2.1

/-- Each publishing row is the row of an export route. -/
private theorem route_of_place : ∀ p ∈ places, ∃ route ∈ routes,
    route.air = p.air ∧ route.gateCol = p.gate ∧ route.occurrence = p.slot := by decide

variable (layout : Layout key) (setup : Setup params log) (checks : Batch.PackageChecks key)
include layout setup checks

private theorem direct_ends (ids : Assignment) {t : Rule} {route : Route}
    (member : a ∈ key.circuit.airs) (active : ActiveRow route a params r out b.events)
    (own : IsRoute t route) : Ends b.events (cell r.cur route.occurrence) (t.lastRank r) := by
  have families : b.FamilyIds :=
    b.familyIds layout setup checks.nested.identity.names checks.interfaces
  have live := Family.DirectBatch.active_of_row checks.direct.direct b member active own
  obtain ⟨y⟩ := Family.DirectBatch.block_of_active layout setup checks.direct.direct ids live
  obtain ⟨_, _, _, _, _, _, _, _, sent⟩ := y.slot_of_mem
    (Family.DirectBatch.exported_slot layout setup checks.direct.direct families active.listed own live y rfl)
  exact ⟨_, _, _, _, _, _, _, sent⟩

/-- The record of a published member ends at the rank of the publication. -/
theorem ends_of_published (ids : Assignment) (h : Published key params b.events q id at_ p a r out)
    (place : Nested.Header.RowAt key b.w.publicValues b.w.traces p.air j a r) : Ends b.events id q := by
  obtain ⟨_, replay⟩ := setup.replay
  have sealed := checks.interfaces.sealed
  have live : cell r.cur p.gate = 1 := h.active.live
  obtain ⟨route, known, air, gate, slot⟩ := route_of_place p h.listed
  have active : ActiveRow route a params r out b.events :=
    ⟨known, h.airId.trans air.symm, h.accepted, h.included, gate ▸ live⟩
  have direct {t : Rule} (own : IsRoute t route) (rank : t.lastRank r = cell r.cur p.rank) :
      Ends b.events id q := by
    have found := direct_ends b layout setup checks ids h.member active own
    rwa [slot, h.slot, rank, h.rank] at found
  have empty (own : Family.Empty.IsRoute route) :=
    Family.Empty.slots_of_active
      (Family.Empty.active_of_row checks.direct.empty.row b.evaluated.bounds h.member active own)
  have nested (at242 : route.air = 242) (rank : Nested.Publication.rankOf route = p.rank) :
      Ends b.events id q := by
    obtain ⟨_, _, _, _, _, _, _, eq, issued, _⟩ := Nested.Publication.active_published b.evaluated
      checks.nested.publication layout.judgments.arrays layout.judgments.get b.logged replay h.member
      active at242
    obtain ⟨_, _, _, _, _, ⟨_, _, _, sent⟩, _⟩ := issued.entry
    rw [slot, h.slot, ← eq, rank, h.rank] at sent
    exact ⟨_, _, _, _, _, _, _, sent⟩
  have listed := h.listed
  have idEq := h.slot
  have rankEq := h.rank
  simp only [places, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have row := Family.Seal.row_of_selected b.evaluated sealed (m := Family.Seal.member)
      (by simp [Family.Seal.rows]) place live
    have sent := row.active.record (bus := 7) (start := 29) (width := 24) (by decide)
    have facts := Family.Seal.member_facts b.evaluated layout.judgments.levels row
    rw [← idEq, ← rankEq, ← facts.former_rank]
    exact ⟨_, _, _, _, _, _, _, sent⟩
  · have row := Family.Seal.row_of_selected b.evaluated sealed (m := Family.Seal.member)
      (by simp [Family.Seal.rows]) place live
    have sent := row.active.record (bus := 7) (start := 233) (width := 24) (by decide)
    have facts := Family.Seal.member_facts b.evaluated layout.judgments.levels row
    rw [← idEq, ← rankEq, ← facts.recursor_rank]
    exact ⟨_, _, _, _, _, _, _, sent⟩
  · have row := Family.Seal.row_of_selected b.evaluated sealed (m := Family.Seal.ctor)
      (by simp [Family.Seal.rows]) place live
    have sent := row.active.record (bus := 7) (start := 166) (width := 24) (by decide)
    rw [← idEq, ← rankEq, ← (Family.Seal.ctor_facts row).rank]
    exact ⟨_, _, _, _, _, _, _, sent⟩
  · have slots := empty ⟨air, gate⟩
    rw [← idEq, ← rankEq, show cell r.cur 68 = _ from slots.formerRank.symm]
    exact ⟨_, _, _, _, _, _, _, slots.former⟩
  · have slots := empty ⟨air, gate⟩
    rw [← idEq, ← rankEq, show cell r.cur 68 = _ from slots.recursorRank.symm]
    exact ⟨_, _, _, _, _, _, _, slots.recursor⟩
  iterate 2
    · exact direct (t := .direct) ⟨air, gate⟩ rfl
  iterate 2
    · exact direct (t := .prop) ⟨air, gate⟩ rfl
  · exact direct (t := .nullary) ⟨air, gate⟩ rfl
  · exact direct (t := .unary) ⟨air, gate⟩ rfl
  · exact direct (t := .field) ⟨air, gate⟩ rfl
  all_goals exact nested air (by simp only [Nested.Publication.rankOf, gate]; decide)

/-- **The rank of a declared member.** Its address opens to its coordinates and
to the root of the block at the last rank of its record. -/
theorem bound_of_slot (ids : Assignment) {kind u ty v hasValue ax last : F} {tail : List F}
    (sent : ((7, id :: kind :: u :: ty :: v :: hasValue :: ax :: last :: tail), (1 : F)) ∈ b.events)
    (member : kind ∈ ([4, 5, 6] : List F)) (own : last ≠ 0) :
    ∃ (at_ : Coords) (bound : Digest), Bound b.w.traces b.events log last id at_ bound := by
  obtain ⟨rank, at_, bound, _, h, _⟩ :=
    Family.MemberType.type_of_slot b layout setup checks.common.relative checks.memberTypes sent member own
  obtain ⟨_, _, _, _, _, published, place⟩ :=
    Family.Common.place_of_request b.evaluated checks.interfaces.inventory h.asked
  have same := Ends.eq b (ends_of_published b layout setup checks ids published place)
    ⟨_, _, _, _, _, _, _, sent⟩
  exact ⟨at_, bound, same ▸ h⟩

end VLean.K.History.Stage
