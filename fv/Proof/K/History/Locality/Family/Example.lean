import Proof.K.History.Locality.Family.Stages
import Proof.K.History.Locality.Witness
import Proof.Families.MutualPropExample
import Proof.TermAdmission.NatWitnessTrueFamily

/-! The premises of the family transfer are satisfiable by contexts that differ
outside the slice. For a step whose block lies in the slice, the premises at
the three stages follow from those before the block. -/

set_option autoImplicit false
namespace VLean.K.History.Locality.FamilyExample
open Core Core.Families Core.Families.Example
open CoreSoundness.Locality (Closed ImplicitPin Kept)
open TermAdmission (HasType)
open Closure (Receives MemberKept familyKept entryMember)

variable {K : Nat → Prop} {Γ Δ : Context} {roles : Roles} {ann : Nat → Option Nat} {b : Block}

/-- The premises at the three stages follow from those before the block. -/
theorem sliceOfBase {after : Context} (base : Transfer K Γ Δ) (receives : Receives K Γ b)
    (step : FamilyStep roles ann Γ b after) : FamilySlice K roles Γ Δ b := by
  exact ⟨receives, Stages.of_base base receives.entries (familyKept step receives)⟩

/-! ### Contexts that differ at slot 9 -/

def keep (c : Nat) : Prop := c ≠ 9
instance : DecidablePred keep := fun c => inferInstanceAs (Decidable (c ≠ 9))

/-- Slot 9 carries a kind, a class and an address, but no type. -/
def before : Context := ({ Admission.empty.1 with
    kind := fun c => if c = 9 then .recursorSlot else .other
    natOpClass := fun c => if c = 9 then 15 else 0
    natAddress := fun c => c == 9 }, Admission.empty.2)

/-- A context in which every slot has a type and is an inductive type. -/
def other : Context := ({ Admission.empty.1 with
    kind := fun _ => .definition
    constType := fun _ n t p => n = 0 ∧ t = .sort .zero ∧ p = 0 },
  { Admission.empty.2 with isInd := fun _ => true })

/-- The earlier context, except that slot 9 comes from `other`. -/
def target (Γ : Context) : Context := (splice Γ.1 other.1 keep, spliceTables Γ.2 other.2 keep)

theorem baseTransfer (types : ∀ c n t q, ¬Γ.1.constType c n t q) (values : ∀ c v q, ¬Γ.1.constValue c v q)
    (parents : ∀ k c j, ¬Γ.2.ctorOf k c j) (rules : ∀ r j nf k body, ¬Γ.2.recItem r j nf k body) :
    Transfer keep Γ (target Γ) where
  closed :=
    { type := fun _ _ _ _ _ h => (types _ _ _ _ h).elim
      value := fun _ _ _ _ h => (values _ _ _ h).elim
      pinned := fun _ _ _ _ _ h => (types _ _ _ _ h).elim
      family := fun _ _ _ h => (parents _ _ _ h).elim
      rhs := fun _ _ _ _ _ _ h => (rules _ _ _ _ _ h).elim }
  agree := Agreement.splice Γ.1 other.1 Γ.2 other.2 keep

/-- The block of `True` is checked with untyped observations at slot 9. The
target gives the slot another kind, class and address, and a type. -/
theorem trueStep :
    FamilySlice keep roles before (target before) TermAdmission.NatTrueFamily.block ∧
    (target before).1.kind 9 ≠ before.1.kind 9 ∧
    (target before).1.natOpClass 9 ≠ before.1.natOpClass 9 ∧
    (target before).1.natAddress 9 ≠ before.1.natAddress 9 ∧
    HasType (target before) 9 ∧ ¬HasType before 9 ∧
    FamilyStep roles ann (target before) TermAdmission.NatTrueFamily.block
      (published roles (target before) TermAdmission.NatTrueFamily.block) := by
  have step := TermAdmission.NatTrueFamily.familyStep before roles ann
  have slice : FamilySlice keep roles before (target before) TermAdmission.NatTrueFamily.block :=
    sliceOfBase (baseTransfer (fun _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun _ _ _ _ _ h => h)) ⟨fun _ ⟨_, _, _, h⟩ => h.elim, by unfold keep; decide⟩ step
  exact ⟨slice, by simp [target, splice, keep, before, other],
    by simp [target, splice, keep, before, other, Admission.empty],
    by simp [target, splice, keep, before, other, Admission.empty], ⟨0, .sort .zero, 0, rfl, rfl, rfl⟩,
    fun ⟨_, _, _, h⟩ => h, familyStep slice step⟩

/-- A recursive mutual block admitted after the empty history also forms before
a target that types slot 9. -/
theorem mutualStep :
    FamilySlice keep MutualProp.historyRoles Admission.empty (target Admission.empty)
      MutualProp.block ∧
    HasType (target Admission.empty) 9 ∧
    FamilyStep MutualProp.historyRoles MutualProp.historyAnnotations (target Admission.empty)
      MutualProp.block
      (published MutualProp.historyRoles (target Admission.empty) MutualProp.block) := by
  have step := MutualProp.step
  have slice : FamilySlice keep MutualProp.historyRoles Admission.empty (target Admission.empty)
      MutualProp.block :=
    sliceOfBase (baseTransfer (fun _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun _ _ _ _ _ h => h)) ⟨fun _ ⟨_, _, _, h⟩ => h.elim, by unfold keep; decide⟩ step
  exact ⟨slice, ⟨0, .sort .zero, 0, rfl, rfl, rfl⟩, familyStep slice step⟩

end VLean.K.History.Locality.FamilyExample
