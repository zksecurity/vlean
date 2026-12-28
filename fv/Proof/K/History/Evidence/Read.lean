import Proof.K.History.Evidence.Columns
import Proof.K.Family.DataRank.Request
import Proof.K.Family.RecFields

/-! A slot already in the history reads the same data at every later
use, including imports and unused declarations in earlier batches. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions Core Core.Admission TermAdmission
open Core.Families (Context)
open Family
open FamilySoundness.NestedPublicContextFold (familyStep_published)
open Nested.Formation.Sources (former_published ctor_published)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {c : Nat} {kind : F}

theorem ctor_at_rank (ok : Admits ds Γ) {i np nf q : Nat}
    (h : Γ.2.ctorData i np nf q) (rank : Nat) : Γ.2.ctorData i np nf rank := by
  induction ok with
  | empty => contradiction
  | point _ _ step ih =>
    cases step
    exact ih h
  | @quotient _ _ _ d _ _ step ih =>
    cases step
    cases hp : d.part <;> simp only [publishQuotient, hp, publish] at h ⊢ <;> exact ih h
  | family _ _ _ _ step ih =>
    obtain ⟨rfl, _⟩ := familyStep_published step
    exact h.imp_left ih
  | nested _ _ _ step ih =>
    have pub := step.publication
    subst pub
    exact h.imp_left ih

namespace Batch

structure FieldChecks (key : OracleCircuit) : Prop where
  interfaces : Slot.FamilyIds.Checks key
  arities : Slot.checkImportArities key = true
  ranks : DataRank.checkInventory key = true
  members : DataFields.checkInventory key = true
  recursors : RecFields.Checks key

variable (b : Batch key params log) (layout : Layout key) (setup : Setup params log)
  (checks : FieldChecks key) (ok : Admitted ids log ds Γ) (fields : Fields ids log ds)
  {i np ni nc flag nf rank pre : F}
include layout setup checks ok fields

theorem indData_of_history
    (sent : ((84, [i, np, ni, nc, flag, rank]), (1 : F)) ∈ b.events)
    (typed : HasType Γ ((b.localReader ids).slot i)) :
    Γ.2.indData ((b.localReader ids).slot i) np.val ni.val nc.val flag.val := by
  obtain ⟨_, _, _, _, _, _, slot⟩ := DataRank.slot_of_indData b.evaluated checks.ranks sent
  obtain ⟨B, orig, m, hit, eq⟩ :=
    (b.column layout setup checks.interfaces checks.arities ok slot (by decide) typed).former rfl
  have data := (fields.memberFields orig).former m hit
  rw [eq] at data
  obtain ⟨p, n, k, f, old, pn, nn, kn, fn⟩ := data
  have new : DataFields.Describes log (ids.address ((b.localReader ids).slot i)) 84 [np, ni, nc, flag] := by
    change DataFields.Describes log (ids.address (ids.slot (Address.read b.w.traces i))) _ _
    rw [ids.address_slot]
    exact DataFields.indData_fields b layout setup checks.interfaces checks.members sent
  obtain ⟨u, same⟩ := old.eq setup.good new
  change [68, u, p, n, k, f, 0, 0] = [68, u, np, ni, nc, flag, 0, 0] at same
  simp only [List.cons.injEq, true_and, and_true] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  rw [pn, nn, kn, fn, ← eq]
  exact former_published ok.reaches orig hit

theorem ctorData_of_history
    (sent : ((85, [i, np, nf, rank]), (1 : F)) ∈ b.events)
    (typed : HasType Γ ((b.localReader ids).slot i)) :
    Γ.2.ctorData ((b.localReader ids).slot i) np.val nf.val rank.val := by
  obtain ⟨_, _, _, _, _, _, slot⟩ := DataRank.slot_of_ctorData b.evaluated checks.ranks sent
  obtain ⟨B, orig, m, hit, j, k, pos, eq⟩ :=
    (b.column layout setup checks.interfaces checks.arities ok slot (by decide) typed).ctor rfl
  have data := (fields.memberFields orig).ctor m hit k (List.mem_of_getElem? pos)
  rw [eq] at data
  obtain ⟨p, n, old, pn, nn⟩ := data
  have new : DataFields.Describes log (ids.address ((b.localReader ids).slot i)) 85 [np, nf] := by
    change DataFields.Describes log (ids.address (ids.slot (Address.read b.w.traces i))) _ _
    rw [ids.address_slot]
    exact DataFields.ctorData_fields b layout setup checks.interfaces checks.members sent
  obtain ⟨u, same⟩ := old.eq setup.good new
  change [69, u, p, n, 0, 0, 0, 0] = [69, u, np, nf, 0, 0, 0, 0] at same
  simp only [List.cons.injEq, true_and, and_true] at same
  obtain ⟨rfl, rfl⟩ := same
  rw [pn, nn, ← eq]
  exact ctor_at_rank ok.reaches (ctor_published ok.reaches orig hit pos).2 _

theorem recData_of_history
    (sent : ((81, [i, pre, ni, rank]), (1 : F)) ∈ b.events)
    (typed : HasType Γ ((b.localReader ids).slot i)) :
    Γ.1.recData ((b.localReader ids).slot i) pre.val ni.val rank.val := by
  obtain ⟨_, _, _, _, _, _, slot⟩ :=
    RecData.slot_of_recData b.evaluated checks.recursors.blocks.requests sent
  have record := (b.column layout setup checks.interfaces checks.arities ok slot
    (by decide) typed).recursor rfl
  obtain ⟨_, _, _, _, ⟨info, exposed, p, n, a, b', f, header, _, prefixEq, niEq, _⟩,
    ⟨d, mem, data⟩, _⟩ := record.header fields
  obtain ⟨info', _, _, _, _, later, current, sum⟩ :=
    b.recData_exposes layout setup checks.recursors sent
  change Slot.FamilyIds.Exposes log (ids.address (ids.slot (Address.read b.w.traces i))) info at exposed
  rw [ids.address_slot] at exposed
  cases exposed.eq setup.good later
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := header.unique setup.good current
  rw [sum, prefixEq, niEq]
  exact RecData.recData_of_records data ok.reaches mem

theorem recK_of_history
    (sent : ((83, [i, np, rank]), (1 : F)) ∈ b.events)
    (typed : HasType Γ ((b.localReader ids).slot i)) :
    Γ.2.recK ((b.localReader ids).slot i) np.val rank.val := by
  obtain ⟨_, _, _, _, _, _, slot⟩ :=
    RecData.slot_of_recK b.evaluated checks.recursors.blocks.requests sent
  have record := (b.column layout setup checks.interfaces checks.arities ok slot
    (by decide) typed).recursor rfl
  obtain ⟨_, _, _, k, ⟨info, exposed, p, n, a, b', f, header, pEq, _, _, bit⟩,
    _, data⟩ := record.header fields
  obtain ⟨info', _, _, _, later, current⟩ := b.recK_exposes layout setup checks.recursors sent
  change Slot.FamilyIds.Exposes log (ids.address (ids.slot (Address.read b.w.traces i))) info at exposed
  rw [ids.address_slot] at exposed
  cases exposed.eq setup.good later
  obtain ⟨rfl, _, _, _, rfl⟩ := header.unique setup.good current
  have on : k = true := by cases k <;> first | rfl | exact absurd bit (by decide)
  obtain ⟨d, mem, has⟩ := data on
  rw [pEq]
  exact RecData.recK_of_records has ok.reaches mem

end Batch
end VLean.K.History
