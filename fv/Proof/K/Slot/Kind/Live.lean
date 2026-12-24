import Proof.K.Slot.Kind.Package

/-! Any live slot has an origin. The origin itself reads the slot, so a
live row cannot avoid consistency checks by omitting other slot reads. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl J0 Expressions ExportCore Stores

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {route : Route} {id : F}

theorem SourceRow.unit_slot {bus : Nat} {rest : List F}
    (source : SourceRow key params events bus id rest route a r out) :
    ∃ fields, ((7, id :: fields), (1 : F)) ∈ events := by
  obtain ⟨it, mem, ties⟩ := source.tied
  unfold tiesSlot at ties
  split at ties
  · contradiction
  · rename_i ix fields msg
    simp only [Bool.and_eq_true, beq_iff_eq] at ties
    obtain ⟨⟨⟨busEq, rfl⟩, count⟩, _⟩ := ties
    have sent := source.included _ (L.row_emit source.accepted mem)
    simp only [emit, msg, busEq, List.map_cons, count, total, source.slot, source.live] at sent
    exact ⟨_, sent⟩

theorem unit_slot_of_read (batch : Batch key params pvs heights traces events)
    (inv : Judgment.DeclarationInventory key)
    {trace : Trace} {j : Nat} {fields : List F}
    (row : ReadAt traces .slot trace j id fields) :
    ((7, id :: fields), (1 : F)) ∈ events := by
  have someOwner : ∃ kind arity rank, Owner events id kind arity rank := by
    have h := row.fieldsEq
    rw [h] at row
    exact ⟨_, _, _, owner_of_read batch inv.owner row⟩
  obtain ⟨_, _, _, owner⟩ := someOwner
  have read : ∃ payload, ((7, id :: payload), (1 : F)) ∈ events := by
    rcases owner.origin with ⟨_, req⟩ | ⟨_, req⟩
    · obtain ⟨_, _, _, _, source⟩ := source_of_request batch inv.sources (.inr rfl) req
      exact source.unit_slot
    · obtain ⟨_, _, _, _, source⟩ := source_of_request batch inv.sources (.inl rfl) req
      exact source.unit_slot
  obtain ⟨payload, sent⟩ := read
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨s, _, _, eq, other⟩ := lookup_of_evaluate batch.decoded batch.stores
    batch.evaluation balance ext (by decide : 7 ∈ storeBuses) sent
  have same : Store.slot.bus = s.bus := eq.symm
  rwa [(row.unique batch.stores batch.evaluation batch.bounds same other).2.2.2]

end VLean.K.Slot
