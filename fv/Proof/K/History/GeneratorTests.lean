import Proof.K.Nested.SlotEquality
import Proof.K.History.SlotTests
import Proof.K.Nested.Generator.Premises
import Proof.K.Nested.HeaderRest.Tables

/-! The two constructor columns compared in the generator scan come from
actual declaration records. No assertion about unused slot indices is needed. -/

set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Stores Expressions Nested

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} (b : Batch key params log)

theorem scanned_slot (checked : HeaderRest.checkInventory key = true)
    {i : F} (scan : Generator.Scanned b.events i) :
    ∃ kind fields, ((7, i :: kind :: fields), (1 : F)) ∈ b.events := by
  cases scan with
  | minor sent =>
    obtain ⟨m, among, _, r, row, msg⟩ := HeaderRest.provides_of_request b.evaluated checked
      (members := HeaderRest.bus230) (by simp [HeaderRest.buses]) (by decide : 230 ≠ 2) sent
    simp only [HeaderRest.bus230, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl <;>
      simp only [HeaderRest.slotMotive, HeaderRest.slotMinor, Header.member, List.map_cons,
        List.map_nil, total, List.cons.injEq, and_true] at msg <;>
      rw [← msg.2.2.2.2.2.2.2.2.1] <;>
      exact ⟨_, _, row.active.record (bus := 7) (start := 72) (width := 24) (by decide)⟩
  | generated sent =>
    obtain ⟨m, among, _, r, row, msg⟩ := HeaderRest.provides_of_request b.evaluated checked
      (members := HeaderRest.bus234) (by simp [HeaderRest.buses]) (by decide : 234 ≠ 2) sent
    simp only [HeaderRest.bus234, List.mem_singleton] at among
    subst m
    simp only [HeaderRest.genCtor, Header.member, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at msg
    rw [← msg.2.2.2.2.1]
    exact ⟨_, _, row.active.record (bus := 7) (start := 78) (width := 24) (by decide)⟩

theorem slotEquality (layout : Layout key) (setup : Setup params log) (checks : IdentityChecks key)
    (families : b.FamilyIds) (ids : Assignment) : SlotEquality b.events (b.localReader ids) :=
  fun sent eq => b.slot_eq_of_address layout setup checks families sent (ids.distinct eq)

theorem scanTests (layout : Layout key) (setup : Setup params log) (checks : IdentityChecks key)
    (families : b.FamilyIds) (ids : Assignment) (checked : HeaderRest.checkInventory key = true) :
    Generator.ScanTests b.events (b.localReader ids) := by
  intro i j scan eq
  obtain ⟨_, _, sent⟩ := b.scanned_slot checked scan
  exact b.slotEquality layout setup checks families ids sent eq

end VLean.K.History.Batch
