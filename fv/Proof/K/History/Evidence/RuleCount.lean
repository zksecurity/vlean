import Proof.K.History.Evidence.RuleTable
import Proof.K.Family.RecFields
import Proof.K.Family.RuleFields

/-! A declaration contributes its counts on bus 133. The interface row
uses the last count as the final index of the ordered rule chain. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions ExportCore
open Slot.FamilyIds
open Family.RuleFields (kind_exposes state_opens)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)

theorem countsRules (layout : Layout key) (setup : Setup params log)
    (checks : Family.RecFields.Checks key) (fields : Family.RuleFields.checkInventory key = true) :
    b.CountsRules := by
  intro q among role a r out mem airId accepted included live
  obtain ⟨_, replay⟩ := setup.replay
  have members := checks.members layout
  have contents := members.inventory
  simp only [Slot.FamilyIds.checkInventory, Slot.FamilyIds.checkCoordinates, Bool.and_eq_true,
    List.all_eq_true] at contents
  have content := contents.2.2 q among
  have cover := (Generated.decodeCircuitChecked_iff.mp
    (Generated.decodeCheckedKernel_iff.mp b.evaluated.decoded).1).2
  obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
  have index : i = q.air := (HeightLimit.covers_at cover at_).1.symm.trans airId
  rw [← index, at_, Option.any_some] at content
  have h : Judgment.Normal.Active params b.events q.rule r :=
    Nested.Publication.active_of_row b.evaluated content accepted included
      live
  have shown := Slot.FamilyIds.place_public among b.evaluated members.sealed members.privacy mem
    airId accepted included h
  obtain ⟨sent, _, _⟩ := Slot.FamilyIds.place_open b.evaluated members.privacy h shown
  -- The row provides the fields once, and some row at a known position provides them.
  have given := h.send (it := q.fieldsGive) (show _ ∈ q.reads by simp [Place.reads])
  simp only [emit, Place.fieldsGive, total, show cell r.cur q.gate = 1 from h.live, sent,
    Fin.one_mul] at given
  obtain ⟨port, listed, flow, s, uses⟩ :=
    consumer_of_provided b.evaluated (bus_checked members.inventory (bus := 133)
      (ports := Slot.FamilyIds.fields) (by simp [buses])) (by decide) (by decide) given
  rcases List.mem_append.mp listed with listed | listed
  swap
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    exact nomatch flow
  obtain ⟨x, known, rfl⟩ := List.mem_map.mp listed
  obtain ⟨_, row⟩ := uses.row
  have text := uses.message
  simp only [Slot.FamilyIds.take, Kind.coordinates, Place.coordinates, List.map_cons, total,
    List.cons_append, List.nil_append, List.cons.injEq] at text
  obtain ⟨_, slot, recs, _, _, data⟩ := text
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl
  · exact absurd (recs.trans role) (by decide)
  · exact absurd (recs.trans role) (by decide)
  have active : Judgment.Normal.Active params b.events recursor.rule s := row.active
  have exposed := kind_exposes b.evaluated fields members.inventory layout.judgments.get
    members.sealed layout.privacy replay b.logged active
  have end_ := active.request (bus := 135) (message := rulesTake) (by decide)
  simp only [rulesTake, List.map_append, List.map_cons, List.map_nil, total, Nested.Publication.digest_total] at end_
  obtain ⟨header, name, type, rules, size, opened⟩ :=
    state_opens b.evaluated members.inventory b.logged end_
  rw [← slot, ← data]
  exact ⟨_, exposed, header, name, type, rules, opened, size⟩

end VLean.K.History.Batch
