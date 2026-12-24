import Proof.K.History.SlotTests

/-! Complete the slot reader just on missing indices, using singletons
disjoint from all eight-limb addresses. This lets the nested rules that
compare arbitrary slot numbers use an injective reader without changing
the interpretation of any stored expression, including projections. -/

set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Stores Expressions
open AxiomSets.Expression (row_of_read)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  (b : Batch key params log) (ids : Assignment)

noncomputable def nestedSlot (i : F) : Nat :=
  ids.slot (if (Address.read b.w.traces i).length = 8 then Address.read b.w.traces i else [i])

noncomputable def nestedReader : Decoders :=
  {b.localReader ids with slot := b.nestedSlot ids}

theorem address_length {i : F} {fields : List F}
    (sent : ((7, i :: fields), (1 : F)) ∈ b.events) :
    (Address.read b.w.traces i).length = 8 := by
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  obtain ⟨s, _, _, bus, row⟩ := lookup_of_evaluate b.evaluated.decoded b.evaluated.stores
    b.evaluated.evaluation balance ext (by decide : 7 ∈ storeBuses) sent
  have slot : s = .slot := by cases s <;> simp [Store.bus] at bus ⊢
  subst s
  rw [Address.read_slot b.evaluated sent, row.fieldsEq]
  rfl

theorem nested_slot {i : F} {fields : List F} (sent : ((7, i :: fields), (1 : F)) ∈ b.events) :
    (b.nestedReader ids).slot i = (b.localReader ids).slot i := by
  change b.nestedSlot ids i = ids.slot (Address.read b.w.traces i)
  rw [nestedSlot, ite_eq_left (b.address_length sent)]

theorem nested_injective (layout : Layout key) (setup : Setup params log)
    (checks : IdentityChecks key) (families : b.FamilyIds) :
    Function.Injective (b.nestedReader ids).slot := by
  intro i j eq
  change b.nestedSlot ids i = b.nestedSlot ids j at eq
  unfold nestedSlot at eq
  have same := ids.distinct eq
  split at same <;> split at same
  · rename_i hi hj
    have nonempty : Address.read b.w.traces i ≠ [] :=
      fun h => by rw [h] at hi; contradiction
    rw [Address.read] at nonempty
    split at nonempty
    · rename_i h
      obtain ⟨fields, t, k, row⟩ := h
      have actual := Slot.unit_slot_of_read b.evaluated layout.judgments.declarations row
      rw [row.fieldsEq] at actual
      exact b.slot_eq_of_address layout setup checks families actual same
    · contradiction
  · rename_i hi _
    rw [same] at hi
    simp at hi
  · rename_i _ hj
    rw [← same] at hj
    simp at hj
  · exact (List.cons.inj same).1

private theorem slot_at_node (layout : Layout key) {id : F} {a : Array F}
    (atId : rowAt b.w.traces id = some a)
    (tag : (cell a 9).val = 3 ∨ (cell a 9).val = 8) :
    (b.nestedReader ids).slot (cell a 10) = (b.localReader ids).slot (cell a 10) := by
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
    exact b.nested_slot ids sent
  · have eq := kind.resolve_left (fun k => by
      have h := checked.kind3
      rw [k] at h
      exact absurd h (by decide))
    obtain ⟨_, _, _, _, _, _, sent⟩ := sites.slot
      (gate := Swirl.Expr.cur 84) (base := 85) (by decide) (checked.gate8.1 eq)
    exact b.nested_slot ids sent

theorem nested_expr (layout : Layout key) (id : F) :
    readExpr (b.nestedReader ids) b.w.traces id = readExpr (b.localReader ids) b.w.traces id := by
  induction n : id.val using Nat.strong_induction_on generalizing id with
  | ind n ih =>
    have child :
        (fun i : F => if i.val < id.val then readExpr (b.nestedReader ids) b.w.traces i else .bvar 0) =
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

theorem nested_array (layout : Layout key) (id : F) :
    Arrays.readArray (b.nestedReader ids) b.w.traces id = Arrays.readArray (b.localReader ids) b.w.traces id := by
  unfold Arrays.readArray
  rw [funext (b.nested_expr ids layout)]

end VLean.K.History.Batch
