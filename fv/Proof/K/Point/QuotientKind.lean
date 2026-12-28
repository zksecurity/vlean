import Proof.K.Judgment.Quotient.Premises
import Proof.Families.NestedPublicContextFold

/-! A published Quot.mk address is always a constructor slot. This
observation follows from installation, including after later declarations. -/

set_option autoImplicit false
namespace VLean.K.Point
open Core Core.Families Core.Admission
open FamilySoundness.NestedPublicContextFold

open Judgment.Quotient (ReadsMkKind)

private theorem published_kinds {Γ : Context} (ok : ReadsMkKind Γ.1)
    (b : Block) (roles : Roles) : ReadsMkKind (published roles Γ b).1 := by
  intro i
  simp only [published, withTypes]
  cases b.entries.find? (fun e => e.constant.index == i) <;> simp
  exact ok i

private theorem auxiliary_kinds {Γ : Context} (ok : ReadsMkKind Γ.1)
    (p : Nested.PublicBlock) : ReadsMkKind (p.auxTypes Γ true).1 := by
  intro i
  simp only [Nested.PublicBlock.auxTypes]
  cases p.auxiliary.find? (fun e => e.constant.index == i) <;> simp
  exact ok i

theorem quotientKinds : ∀ {ds Γ}, Admits ds Γ → ReadsMkKind Γ.1
  | _, _, .empty => by intro i; simp [Core.Admission.empty]
  | _, _, @Admits.point _ _ _ d previous _ step => by
    cases step
    intro i
    by_cases same : i = d.index <;> simp [publishPoint, publish, same]
    exact quotientKinds previous i
  | _, _, @Admits.quotient _ _ _ d previous _ step => by
    cases step
    intro i
    cases h : d.part <;> by_cases same : i = d.index <;>
      simp [publishQuotient, h, publish, same] <;> exact quotientKinds previous i
  | _, _, .family previous _ _ _ step => by
    obtain ⟨rfl, _⟩ := familyStep_published step
    exact published_kinds (quotientKinds previous) _ _
  | _, _, @Admits.nested _ _ _ p _ _ previous _ _ step => by
    have pub := step.publication
    subst pub
    exact auxiliary_kinds (published_kinds (quotientKinds previous) _ _) p

end VLean.K.Point
