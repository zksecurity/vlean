import Proof.K.Family.MemberType.Rows
import Proof.K.Family.Common

/-! The address of a declared member opens to a digest of its type.

A slot with a nonzero rank is not an import. If its code is the code of an
inductive type, a constructor or a recursor, then a grouped row declares it and
gives its fields once. An interface row takes these fields, and the interface that
this row provides is the one that the address of the slot opens to. -/

set_option autoImplicit false
namespace VLean.K.Family.MemberType
open Swirl J0 Expressions ExportCore
open Judgment.Normal (Active)
open Slot.FamilyIds (Kind Coords Exposes kinds places checkRoutes buses bus_checked consumer_of_provided
  air_at place_public place_open grouped_of_code)
open Family.Seal (Row)
open Relative (Bound)
open private not_fact from Proof.K.Slot.Kind.Point

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event} {log : Log}
  {a : Air} {r : Frame} {route : Route}

/-- A grouped row that declares a member has an interface row for its slot. -/
theorem row_of_route (batch : Batch key params pvs heights traces events)
    (members : Slot.FamilyIds.checkInventory key = true) (sealed : Family.Seal.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (listed : route ∈ routes)
    (grouped : route.air ∈ [212, 213, 214, 242]) (mem : a ∈ key.circuit.airs) (airId : a.id = route.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur route.gateCol = 1) :
    ∃ x ∈ kinds, ∃ j s, Row key params pvs traces events x.rule j s ∧
      cell s.cur 2 = cell r.cur route.occurrence := by
  have table : checkRoutes = true := by decide
  obtain ⟨p, among, fits⟩ := List.any_eq_true.mp (List.all_eq_true.mp table route
    (List.mem_filter.mpr ⟨listed, List.contains_iff_mem.mpr grouped⟩))
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨⟨⟨air, _⟩, gate⟩, slot⟩, _⟩ := fits
  have contents := members
  simp only [Slot.FamilyIds.checkInventory, Slot.FamilyIds.checkCoordinates, Bool.and_eq_true,
    List.all_eq_true] at contents
  have content := contents.2.2 p among
  rw [air, ← airId, air_at batch mem, Option.any_some] at content
  have h : Active params events p.rule r :=
    Nested.Publication.active_of_row batch content accepted included (show cell r.cur p.gate = 1 from gate ▸ live)
  have isPublic := place_public among batch sealed privacy mem (airId.trans air.symm) accepted included h
  obtain ⟨sent, _, _⟩ := place_open batch privacy h isPublic
  have give := h.send (it := p.fieldsGive) (show _ ∈ p.reads by simp [Slot.FamilyIds.Place.reads])
  have on : cell r.cur p.gate = 1 := h.live
  have one : -((1 : F) * 1) = -1 := by decide
  simp only [emit, Slot.FamilyIds.Place.fieldsGive, Slot.FamilyIds.Place.coordinates, List.map_append,
    List.map_cons, List.map_nil, total, on, sent, one] at give
  obtain ⟨port, among, flow, s, uses⟩ :=
    consumer_of_provided batch (bus_checked members (bus := 133) (ports := Slot.FamilyIds.fields)
      (by simp [buses])) (by decide) (by decide) give
  rcases List.mem_append.mp among with among | among
  swap
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among
    exact nomatch flow
  obtain ⟨x, kind, rfl⟩ := List.mem_map.mp among
  obtain ⟨j, row⟩ := uses.row
  have text := uses.message
  simp only [Slot.FamilyIds.take, Kind.coordinates, List.map_cons, total,
    List.cons_append, List.nil_append, List.cons.injEq] at text
  exact ⟨x, kind, j, s, row, text.2.1.trans (congrArg (cell r.cur) slot)⟩

/-- The address of a declared member opens to its coordinates and its interface
root at a rank, and to an interface with a digest of its type at this rank. -/
theorem type_of_slot (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Relative.Checks key) (types : checkInventory key = true)
    {id kind u ty v hasValue ax q : F} {tail : List F}
    (sent : ((7, id :: kind :: u :: ty :: v :: hasValue :: ax :: q :: tail), (1 : F)) ∈ b.events)
    (member : kind ∈ ([4, 5, 6] : List F)) (own : q ≠ 0) :
    ∃ (rank : F) (at_ : Coords) (bound info : Digest), Bound b.w.traces b.events log rank id at_ bound ∧
      Exposes log (Address.read b.w.traces id) info ∧ Typed b.events log rank ty info := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments.declarations
  have code := b.code_of_slot layout setup sent
  obtain ⟨route, a, r, out, address, _, source⟩ := (Slot.owner_of_request b.evaluated inv.owner sent).source
    b.evaluated inv.sources replay b.logged setup.good b.producers
  rcases source with ⟨zero, _⟩ | ⟨_, src⟩
  · exact (own zero).elim
  rw [address] at code
  rw [← code] at member
  have grouped := grouped_of_code layout replay setup.good src.active src.member b.logged
    (not_fact src.listed) member
  obtain ⟨x, listed, j, s, row, slot⟩ := row_of_route b.evaluated checks.members checks.sealed layout.privacy
    src.active.listed grouped src.member src.airId src.accepted src.included src.live
  obtain rfl := slot.trans src.slot
  have exposed := RuleFields.kind_exposes b.evaluated checks.rules checks.members layout.judgments.get
    checks.sealed layout.privacy replay b.logged row.active
  have typed := kind_output_typed listed b.evaluated types checks.members b.logged row
  obtain rfl := (kind_type row.active).eq b.evaluated ⟨_, _, _, sent⟩
  have asked := row.active.request (bus := 132) (message := x.coordinates)
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [Kind.coordinates, List.map_cons, List.map_nil, total] at asked
  obtain ⟨bound, h⟩ := Relative.bound_of_request (at_ := (x.role, cell s.cur 26, cell s.cur 27))
    b.evaluated checks.rules checks.members checks.sealed layout.privacy replay b.logged asked
  exact ⟨_, _, bound, _, h, exposed, typed⟩

end VLean.K.Family.MemberType
