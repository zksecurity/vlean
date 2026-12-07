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
  refine ⟨Γ,h,eq,SmallBasis.publicModel_of_familyReads V h coverage ax ?_⟩
  intro _ _ _ _ b _ suffix
  have mem : Declaration.family b ∈ h.declarations := suffix.subset (.head _)
  rw [eq] at mem
  rcases List.mem_cons.mp mem with impossible | remaining
  · cases impossible
  · cases List.mem_singleton.mp remaining

namespace QuotientSoundWitness

/-- The canonical quotient history has a public model without an axiom
choice. Its one family is the preinstalled equality basis. -/
theorem publicModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h6)) := by
  apply SmallBasis.publicModel_of_standard_familyReads V ⟨h6,history⟩ covered standardAxiomsOnly
  intro _ _ _ _ b _ suffix _ ordinary
  have mem : Declaration.family b ∈ h6 := suffix.subset (.head _)
  change Declaration.family b ∈ [_,_,_,_,_,_] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with h | h | h | h | h | h <;> try cases h
  exact False.elim (ordinary _ (Families.formerEntry rfl) (by decide))

end QuotientSoundWitness
end VLean.TermAdmission
