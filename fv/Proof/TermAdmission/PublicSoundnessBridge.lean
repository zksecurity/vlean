import Proof.TermAdmission.PublicFamilyInstallation
import Proof.TermAdmission.PublicAxiomCorollaries

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission CoreSoundness
open ConLeche (SetTheory IsModel constantsOf)

theorem publicModel_of_familyReads (V : Type _) [SetTheory V] {Γ : Families.Context}
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (ax : AxiomHypothesis V h.declarations) (install : ∀ a, GeneralRecursivePublicStages V h.declarations a) :
    ∃ model, IsModel V model (· ∈ constantsOf (translate h.declarations)) := by
  have noNested : NoNested h.declarations := fun p hp => coverage (.nested p) hp
  obtain ⟨_,s,read⟩ := buildPublicSequential h.reaches ax (fun p hp => coverage (.point p) hp)
    (fun a => publicFamilyExtensions h.reaches (fun b hb => coverage (.family b) hb) a (install a)) noNested
  exact ⟨_,s.toPublic V h.reaches noNested read⟩

theorem publicModel_of_standard_familyReads (V : Type _) [SetTheory V] {Γ : Families.Context}
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations) (install : ∀ a, GeneralRecursivePublicStages V h.declarations a) :
    ∃ model, IsModel V model (· ∈ constantsOf (translate h.declarations)) :=
  publicModel_of_familyReads V h coverage (standardAxiomsOnly_hypothesis V standard) install

theorem noUniversalType_of_standard_familyReads (V : Type _) [SetTheory V] {Γ : Families.Context}
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations) (install : ∀ a, GeneralRecursivePublicStages V h.declarations a)
    {c : ConLeche.ConstantInfo} (declared : c ∈ constantsOf (translate h.declarations)) :
    c.type ≠ .forallE (.sort .zero) (.bvar 0) := by
  obtain ⟨_,valid⟩ := publicModel_of_standard_familyReads V h coverage standard install
  exact noUniversalRecord V valid declared

end VLean.TermAdmission.SmallBasis
