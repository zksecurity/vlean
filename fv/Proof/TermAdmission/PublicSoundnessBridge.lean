import Proof.TermAdmission.PublicFamilyInstallation
import Proof.TermAdmission.PublicAxiomCorollaries

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche (SetTheory IsModel constantsOf)

theorem soundness (V : Type _) [SetTheory V] (Γ : Families.Context)
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (ax : AxiomHypothesis V h.declarations) :
    ∃ model, IsModel V model (· ∈ constantsOf (translate h.declarations)) := by
  have noNested : NoNested h.declarations := fun p hp => coverage (.nested p) hp
  obtain ⟨_,s,read⟩ := SmallBasis.buildPublicSequential h.reaches ax (fun p hp => coverage (.point p) hp)
    (fun a => SmallBasis.publicFamilyExtensions h.reaches (fun b hb => coverage (.family b) hb) a) noNested
  exact ⟨_,s.toPublic V h.reaches noNested read⟩

theorem soundnessStandard (V : Type _) [SetTheory V] (Γ : Families.Context)
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations) :
    ∃ model, IsModel V model (· ∈ constantsOf (translate h.declarations)) :=
  soundness V Γ h coverage (standardAxiomsOnly_hypothesis V standard)

theorem noUniversalType (V : Type _) [SetTheory V] (Γ : Families.Context)
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations)
    {c : ConLeche.ConstantInfo} (declared : c ∈ constantsOf (translate h.declarations)) :
    c.type ≠ .forallE (.sort .zero) (.bvar 0) := by
  obtain ⟨_,valid⟩ := soundnessStandard V Γ h coverage standard
  exact noUniversalRecord V valid declared

end VLean.TermAdmission
