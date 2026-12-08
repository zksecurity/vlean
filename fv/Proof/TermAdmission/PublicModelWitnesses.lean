import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.PublicAxiomWitnesses
import Proof.TermAdmission.QuotientSoundWitness
import Proof.Families.MutualPropExample

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

/-- The nonstandard dependent axiom choices result in a public model. -/
theorem dependentAxiomPublicModel (V : Type _) [ConLeche.SetTheory V] :
    let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
    let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point h,.point P] ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate run.declarations)) := by
  obtain ⟨Γ,h,eq,coverage,ax⟩ := dependentAxiomHistory V
  exact ⟨Γ,h,eq,coveredSoundness V Γ h coverage ax⟩

theorem mutualFamilyWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ b.members.length = 2 ∧ b.recursive = true ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by
  let b := Core.Families.Example.MutualProp.block
  let run : Admitted _ := ⟨[.family b],Core.Families.Example.MutualProp.admitted⟩
  have coverage : ∀ d ∈ run.declarations, Covered d := by
    intro d mem
    change d ∈ [.family b] at mem
    obtain rfl := List.mem_singleton.mp mem
    apply Or.inl
    intro e he
    change e ∈ Core.Families.Example.MutualProp.block.entries at he
    rw [Core.Families.Example.MutualProp.entriesEq] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ax : AxiomHypothesis V run.declarations :=
    noAxioms_hypothesis V (by intro p mem; cases List.mem_singleton.mp mem)
  exact ⟨_,run,b,rfl,rfl,rfl,coverage,coveredSoundness V _ run coverage ax⟩

namespace QuotientSoundWitness

/-- The canonical quotient history has a public model without an axiom
choice. Its one family is the preinstalled equality basis. -/
theorem publicModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h6)) := by
  exact coveredSoundnessStandard V _ ⟨h6,history⟩ covered standardAxiomsOnly

end QuotientSoundWitness
end VLean.TermAdmission
