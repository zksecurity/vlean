import Proof.EndToEnd.Selection.Nested.Context
import Proof.EndToEnd.Selection.Support
import Proof.EndToEnd.Selection.Literal.Terms

/-! Names available while replaying a nested declaration. An external
slot is typed in the selected history. A local slot belongs to the block.
The two literal cases also cover literals in the types of source entries. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families TermAdmission
open Core.Families.Nested (PublicBlock)
open Core.Families.Nested.PublicCheck (indexNames encode)
open CoreSoundness.Locality (Kept)
open Literal (NatPaid StringPaid Safe)

def AvailableName (Δ : Context) (p : PublicBlock) (c : ConLeche.Name) : Prop :=
  (∃ i, c = indexNames.constant i ∧ Scope (HasType Δ) p i) ∨
    (c = ConLeche.natName ∧ NatPaid Δ.1) ∨ (c = ConLeche.stringName ∧ StringPaid Δ.1)

variable {Δ : Context} {p : PublicBlock} {i : Nat}

@[simp] theorem name_slot : AvailableName Δ p (indexNames.constant i) ↔ Scope (HasType Δ) p i := by
  simp [AvailableName, indexNames, ConLeche.natName, ConLeche.stringName]

@[simp] theorem name_nat : AvailableName Δ p ConLeche.natName ↔ NatPaid Δ.1 := by
  simp [AvailableName, indexNames, ConLeche.natName, ConLeche.stringName]

@[simp] theorem name_string : AvailableName Δ p ConLeche.stringName ↔ StringPaid Δ.1 := by
  simp [AvailableName, indexNames, ConLeche.natName, ConLeche.stringName]

theorem fits_encode {e : VLean.Expr} {ps : List ConLeche.Name}
    (h : Kept (Scope (HasType Δ) p) e) (l : Safe Δ.1 e) :
    Fits (AvailableName Δ p) (encode ps e) := by
  unfold encode
  induction e <;> simp_all [CoreSoundness.term, CoreSoundness.declarationNames, Kept, Fits, Safe]

end VLean.EndToEnd.Selection.Nested
