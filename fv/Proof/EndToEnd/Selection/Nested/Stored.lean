import Proof.EndToEnd.Selection.Literal.History

/-! Literal support of the facts visible in a nested source table. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Admission TermAdmission
open K.History.Projection (own placed)
open Literal (Safe)
open private Stored stored from Proof.EndToEnd.Selection.Literal.History

variable {kept : List Declaration} {Δ : Context}

theorem safe_type (ok : Admits kept Δ) (i u : Nat) (t : VLean.Expr) (q : Nat)
    (read : Δ.1.constType i u t q) : Safe Δ.1 t := by
  obtain ⟨d,mem,h⟩ := ((placed ok).constType ..).mp read
  have safe := stored ok d mem
  cases d with
  | point d =>
    obtain bad | ⟨_,_,rfl⟩ := h
    · contradiction
    exact safe.1
  | quotient d =>
    cases part : d.part <;>
      simp only [own, publishQuotient, part, publish, empty, false_or] at h <;>
      obtain ⟨_,_,rfl⟩ := h <;> repeat' constructor
  | family b =>
    obtain bad | ⟨e,he,_,_,rfl⟩ := h
    · contradiction
    exact safe.1 e he
  | nested p =>
    rcases h with ((bad | ⟨e,he,_,_,rfl⟩) | ⟨_,a,ha,_,_,rfl⟩)
    · contradiction
    · exact safe.1 _ (List.mem_append_left _ (List.mem_map_of_mem he))
    · exact safe.1 _ (List.mem_append_right _ (List.mem_map_of_mem ha))

theorem safe_value (ok : Admits kept Δ) (i : Nat) (v : VLean.Expr) (q : Nat)
    (read : Δ.1.constValue i v q) : Safe Δ.1 v := by
  obtain ⟨d,mem,h⟩ := ((placed ok).constValue ..).mp read
  cases d with
  | family | nested => contradiction
  | quotient d =>
    cases part : d.part <;> simp [own, publishQuotient, part, publish, empty] at h
  | point d =>
    obtain bad | ⟨_,body⟩ := h
    · contradiction
    apply (Literal.point_safe ok mem).2
    cases hv : d.value <;> simp_all [PointValue.published?, PointValue.body?]

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.safe_type
#print axioms VLean.EndToEnd.Selection.Nested.safe_value
