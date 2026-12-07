import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.PublicAxiomWitnesses
import Proof.TermAdmission.QuotientSoundWitness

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
  exact ⟨Γ,h,eq,soundness V Γ h coverage ax⟩

namespace QuotientSoundWitness

/-- The canonical quotient history has a public model without an axiom
choice. Its one family is the preinstalled equality basis. -/
theorem publicModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h6)) := by
  exact soundnessStandard V _ ⟨h6,history⟩ covered standardAxiomsOnly

end QuotientSoundWitness
end VLean.TermAdmission
