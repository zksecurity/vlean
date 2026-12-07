import Spec.TermAdmission.Admitted
import Proof.TermAdmission.Publication

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

/-- Absence of a published type excludes old operand-independent literal pins
at an index. -/
def FreshPins (Γ : Context) : Prop := ∀ i, Fresh Γ i →
  Γ.1.natAddress i = false ∧ Γ.1.natCtorAddress i = none ∧ Γ.1.boolCtorAddress i = none

private theorem pointPins {Γ : Context} (prev : FreshPins Γ) {i ar t v k prim eager elim sp qp} :
    FreshPins (publish Γ i ar t v k prim eager elim sp qp) :=
  fun c h => prev c (fun _ _ _ old => h _ _ _ (.inl old))

theorem owned {xs : List Point} {Γ : Context} (h : Admits xs Γ) : OwnersTyped Γ ∧ FreshPins Γ := by
  induction h with
  | empty =>
    refine ⟨?_,fun _ _ => ⟨rfl,rfl,rfl⟩⟩
    constructor <;> intros <;> contradiction
  | point _ _ step ih =>
    cases step; exact ⟨publishOwners ih.1 _ _ _ _ _ _ _ _ _ _,pointPins ih.2⟩
end VLean.TermAdmission
