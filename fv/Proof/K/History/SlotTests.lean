import Proof.K.Slot.QuotientNames
import Proof.K.History.Addresses
import Proof.K.History.Tables
import Proof.K.Nested.Membership
import Proof.K.Slot.PointNames

/-! A constant in an IndMember row always points to a live slot. If the
other index decodes to that same declaration, its address is nonempty,
so it too has a slot record. Public names identify point declarations and quotient parts. -/

set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Stores Expressions Nested
open scoped VLean.K.Nested.Occur

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  (b : Batch key params log) {i j code : F} {rest : List F}

theorem address_ne_nil (sent : ((7, i :: rest), (1 : F)) ∈ b.events) :
    Address.read b.w.traces i ≠ [] := by
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  obtain ⟨s, _, _, bus, row⟩ := lookup_of_evaluate b.evaluated.decoded b.evaluated.stores
    b.evaluated.evaluation balance ext (by decide : 7 ∈ storeBuses) sent
  have slot : s = .slot := by cases s <;> simp [Store.bus] at bus ⊢
  subst s
  rw [Address.read_slot b.evaluated sent, row.fieldsEq]
  exact List.cons_ne_nil _ _

theorem slot_of_address (layout : Layout key) (setup : Setup params log)
    (sent : ((7, i :: code :: rest), (1 : F)) ∈ b.events)
    (same : Address.read b.w.traces i = Address.read b.w.traces j) :
    ∃ tail, ((7, j :: code :: tail), (1 : F)) ∈ b.events := by
  have has := b.address_ne_nil sent
  rw [same, Address.read] at has
  split at has
  · rename_i h
    obtain ⟨fields, t, k, row⟩ := h
    have lookup := Slot.unit_slot_of_read b.evaluated layout.judgments.declarations row
    rw [row.fieldsEq] at lookup
    have eq := b.code_of_slot layout setup sent
    rw [same, b.code_of_slot layout setup lookup] at eq
    rw [← eq]
    exact ⟨_, lookup⟩
  · contradiction

structure IdentityChecks (key : OracleCircuit) : Prop where
  imports : Slot.PointNames.checkImports key = true
  names : Slot.PublicNames.checkInventory key = true
  quotients : Slot.QuotientNames.checkInventory key = true
  reserved : Slot.Reserved.checkInventory key = true

/-- Only records for inductive families remain to compare. -/
def FamilyIds : Prop :=
  ∀ {i j code : F} {xs ys : List F}, code ∈ ([4,5,6] : List F) →
    ((7, i :: code :: xs), (1 : F)) ∈ b.events →
    ((7, j :: code :: ys), (1 : F)) ∈ b.events →
    Address.read b.w.traces i = Address.read b.w.traces j → i = j

theorem slot_eq_of_address (layout : Layout key) (setup : Setup params log)
    (checks : IdentityChecks key) (families : b.FamilyIds)
    (sent : ((7, i :: code :: rest), (1 : F)) ∈ b.events)
    (same : Address.read b.w.traces i = Address.read b.w.traces j) :
    i = j := by
  obtain ⟨_, other⟩ := b.slot_of_address layout setup sent same
  by_cases point : code ∈ ([0,1,2,3] : List F)
  · exact Slot.PointNames.point_address_same_id b.evaluated layout setup checks.imports
      (Bool.and_eq_true_iff.mp layout.judgments.constants).2 layout.judgments.get checks.names
      b.logged b.producers sent other point point same
  · by_cases high : 6 < code.val
    · exact Slot.QuotientNames.same_id b.evaluated layout setup checks.quotients checks.reserved
        setup.reserved checks.names b.logged b.producers sent other high
    · apply families _ sent other same
      have bound : code.val < 7 := by omega
      have cases : ∀ i : Fin 7, (ofNat i.val : F) ∈ [0,1,2,3] ∨ (ofNat i.val : F) ∈ [4,5,6] := by
        decide
      have eq : ofNat code.val = code := Fin.ext (Nat.mod_eq_of_lt code.isLt)
      have choices := cases ⟨code.val, bound⟩
      simp only [eq] at choices
      exact choices.resolve_left point

theorem tested_slot (layout : Layout key) (setup : Setup params log)
    (ids : Assignment) {r : Frame}
    (live : Judgment.Normal.Active params b.events Occur.indMemberSnoc r) :
    ∃ kind fields, ((7, cell r.cur 65 :: kind :: fields), (1 : F)) ∈ b.events := by
  have store := numbered_store (d := b.localReader ids)
    ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays,
      (b.store ids layout setup).agrees⟩
  read_node 3 at 46 with store, live as entry
  have slot := live.column (col := 48) (rhs := .cur 65) (by decide)
  simp only [total] at slot
  rw [slot] at entry
  let keep := fun n : Nat => ∃ (i kind : F) (tail : List F),
    ((7, i :: kind :: tail), (1 : F)) ∈ b.events ∧ i.val = n
  have kept := kept_expr (d := numbered (b.localReader ids)) (keep := keep) b.evaluated
    layout.judgments.expressions layout.exprSlots (fun h => ⟨_, _, _, h, rfl⟩) (cell r.cur 46)
  rw [entry] at kept
  change keep (cell r.cur 65).val at kept
  obtain ⟨i, kind, tail, sent, eq⟩ := kept
  exact ⟨kind, tail, Fin.ext eq ▸ sent⟩

theorem slotTests (layout : Layout key) (setup : Setup params log)
    (checks : IdentityChecks key) (families : b.FamilyIds)
    (ids : Assignment) : Occur.SlotTests params b.events (b.localReader ids) := by
  intro r live eq
  obtain ⟨_, _, sent⟩ := b.tested_slot layout setup ids live
  exact b.slot_eq_of_address layout setup checks families sent (ids.distinct eq)

end VLean.K.History.Batch
