import Proof.EndToEnd.Selection.Nested.Names
import Proof.EndToEnd.Selection.Nested.Sources
import Proof.EndToEnd.Selection.Nested.Literals.Constructors

/-! The literal slots of a prefix, read again in the selected history. The
two histories use one assignment, which gives a name to at most one slot. A
literal type that the selection pays for therefore has the slot it has in the
prefix. The selection keeps the constructors of `Nat` with the family. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Admission TermAdmission
open Core.Families.Nested (PublicBlock)
open K.History (Assignment Admitted)

variable {ids : Assignment} {log : J0.Log} {prior kept : List Declaration} {Γ Δ : Context}
  {p : PublicBlock} {i j : Nat} {n : ConLeche.Name}

/-- Histories with a common assignment have the same slot for a name. -/
theorem same_slot (old : Admitted ids log prior Γ) (small : Admitted ids log kept Δ)
    (left : (i, n) ∈ historyEntries prior) (right : (j, n) ∈ historyEntries kept) : i = j :=
  ids.labels ((old.recorded.named left).trans (small.recorded.named right).symm)

/-- The constructor slots of `Nat` move to a history that declares `Nat`. -/
theorem nat_slots_move (old : Admitted ids log prior Γ) (small : Admitted ids log kept Δ)
    (shared : FamilyTransfer.Shared Γ Δ) (nat : (i, ConLeche.natName) ∈ historyEntries kept)
    (slots : NatSlots Γ.1) : NatSlots Δ.1 := by
  have move {b : Bool} : NatCtorSlot Γ.1 b → NatCtorSlot Δ.1 b := by
    rintro ⟨c, q, t, pin, read⟩
    obtain ⟨k, entry⟩ := ctors_of_nat small.reaches nat b
    obtain rfl := same_slot old small (ctor_in_history old.reaches pin ⟨_, _, _, read⟩) entry
    have both : HasType Γ c ∧ HasType Δ c :=
      ⟨⟨_, _, _, read⟩, (typeInHistory small.reaches c).mpr ⟨_, entry⟩⟩
    exact ⟨c, q, t, (shared.agree.natCtorAddress c both).trans pin,
      shared.agree.constType _ _ _ _ both read⟩
  exact slots.imp move move

/-- **The literal slots of the prefix are those of the selected history,
whenever the selected history pays for the literal.** -/
theorem literal_move (old : Admitted ids log prior Γ) (small : Admitted ids log kept Δ)
    (shared : FamilyTransfer.Shared Γ Δ) : LiteralMoves (AvailableName Δ p) Γ.1 Δ.1 where
  nat i t q available pin read slots := by
    obtain ⟨j, t', q', pin', read'⟩ := name_nat.mp available
    have entry := (pins_in_history small.reaches).1 pin'
    obtain rfl := same_slot old small ((pins_in_history old.reaches).1 pin) entry
    have both : HasType Γ i ∧ HasType Δ i := ⟨⟨_, _, _, read⟩, ⟨_, _, _, read'⟩⟩
    exact ⟨name_slot.mpr (.inl both.2), pin', shared.agree.constType _ _ _ _ both read,
      nat_slots_move old small shared entry slots⟩
  string i t q available pin read _ := by
    obtain ⟨⟨j, t', q', pin', read'⟩, slots⟩ := name_string.mp available
    obtain rfl := same_slot old small ((pins_in_history old.reaches).2 _ pin)
      ((pins_in_history small.reaches).2 _ pin')
    have both : HasType Γ i ∧ HasType Δ i := ⟨⟨_, _, _, read⟩, ⟨_, _, _, read'⟩⟩
    exact ⟨name_slot.mpr (.inl both.2), pin', shared.agree.constType _ _ _ _ both read, slots⟩

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.literal_move
