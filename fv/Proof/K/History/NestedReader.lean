import Proof.K.History.SlotTests

/-! The declaration reader used for judgments also distinguishes slot
indices for nested comparisons. A slot absent from the store decodes to
a singleton. Replacing all such singletons by the same default does not
change any stored expression or expression array. -/

set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Stores Expressions
open AxiomSets.Expression (row_of_read)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  (b : Batch key params log) (ids : Assignment)

theorem local_injective (layout : Layout key) (setup : Setup params log)
    (checks : IdentityChecks key) (families : b.FamilyIds) :
    Function.Injective (b.localReader ids).slot := by
  intro i j eq
  have same : Address.read b.w.traces i = Address.read b.w.traces j := ids.distinct eq
  by_cases live : ∃ fields, ∃ t k, ReadAt b.w.traces .slot t k i fields
  · obtain ⟨fields, t, k, row⟩ := live
    have actual := Slot.unit_slot_of_read b.evaluated layout.judgments.declarations row
    rw [row.fieldsEq] at actual
    exact b.slot_eq_of_address layout setup checks families actual same
  · rw [Address.read, dite_eq_right live] at same
    by_cases other : ∃ fields, ∃ t k, ReadAt b.w.traces .slot t k j fields
    · obtain ⟨fields, t, k, row⟩ := other
      have actual := Slot.unit_slot_of_read b.evaluated layout.judgments.declarations row
      have len := b.address_length actual
      rw [← same] at len
      simp at len
    rw [Address.read, dite_eq_right other] at same
    exact (List.cons.inj same).1

noncomputable def defaultReader : Decoders :=
  {b.localReader ids with
    slot := fun i =>
      ids.slot (if (Address.read b.w.traces i).length = 8 then Address.read b.w.traces i else [])}

theorem default_slot {i : F} {fields : List F} (sent : ((7, i :: fields), (1 : F)) ∈ b.events) :
    (b.defaultReader ids).slot i = (b.localReader ids).slot i := by
  change ids.slot (if (Address.read b.w.traces i).length = 8 then Address.read b.w.traces i else []) = _
  rw [ite_eq_left (b.address_length sent)]
  rfl

private theorem slot_at_node (layout : Layout key) {id : F} {a : Array F}
    (atId : rowAt b.w.traces id = some a)
    (tag : (cell a 9).val = 3 ∨ (cell a 9).val = 8) :
    (b.defaultReader ids).slot (cell a 10) = (b.localReader ids).slot (cell a 10) := by
  have allocated : HasRow b.w.traces id a := by
    unfold rowAt at atId
    split at atId
    · rename_i h
      cases Option.some.inj atId
      exact Classical.choose_spec h
    · contradiction
  obtain ⟨arity, trace, j, fields, row, rfl⟩ := allocated
  have checked := b.evaluated.checkedRow layout.judgments.expressions row
  have sites := row_of_read b.evaluated layout.exprSlots row
  have kind : cell (frameAt trace #[] j).cur 9 = 3 ∨ cell (frameAt trace #[] j).cur 9 = 8 :=
    tag.imp Fin.ext Fin.ext
  fin_cases arity
  · have h := checked.kind0
    rcases kind with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  · have h := checked.kind1
    rcases kind with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  · have eq := kind.resolve_right (fun k => by
      have h := checked.kind2
      rw [k] at h
      exact absurd h (by decide))
    obtain ⟨_, _, _, _, _, _, sent⟩ := sites.slot
      (gate := Swirl.Expr.cur 62) (base := 63) (by decide) (checked.gate3.1 eq)
    exact b.default_slot ids sent
  · have eq := kind.resolve_left (fun k => by
      have h := checked.kind3
      rw [k] at h
      exact absurd h (by decide))
    obtain ⟨_, _, _, _, _, _, sent⟩ := sites.slot
      (gate := Swirl.Expr.cur 84) (base := 85) (by decide) (checked.gate8.1 eq)
    exact b.default_slot ids sent

theorem default_expr (layout : Layout key) (id : F) :
    readExpr (b.defaultReader ids) b.w.traces id = readExpr (b.localReader ids) b.w.traces id := by
  induction n : id.val using Nat.strong_induction_on generalizing id with
  | ind n ih =>
    have child :
        (fun i : F => if i.val < id.val then readExpr (b.defaultReader ids) b.w.traces i else .bvar 0) =
        (fun i : F => if i.val < id.val then readExpr (b.localReader ids) b.w.traces i else .bvar 0) := by
      funext i
      split
      · rename_i lt
        exact ih i.val (n ▸ lt) i rfl
      · rfl
    conv => lhs; rw [readExpr, child]
    conv => rhs; rw [readExpr]
    cases atId : rowAt b.w.traces id with
    | none => rfl
    | some a =>
      simp only [construct]
      split
      all_goals first
        | rfl
        | rw [b.slot_at_node ids layout atId (.inl (by assumption))]; rfl
        | rw [b.slot_at_node ids layout atId (.inr (by assumption))]

theorem default_array (layout : Layout key) (id : F) :
    Arrays.readArray (b.defaultReader ids) b.w.traces id = Arrays.readArray (b.localReader ids) b.w.traces id := by
  unfold Arrays.readArray
  rw [funext (b.default_expr ids layout)]

end VLean.K.History.Batch
