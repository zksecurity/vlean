import Proof.TermAdmission.PublicHistoryFold
import Proof.TermAdmission.PublicAxiomCorollaries

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission CoreSoundness
open ConLeche (SetTheory IsModel constantsOf)

/-- The only family-specific premise left by the record transport and the
public axiom fold: a semantic reading at each installed family recursor. -/
def PrefixFamilyReads (V : Type _) [SetTheory V] (xs : List Declaration) : Prop :=
  ∀ {prior before a} (s : HistoryModel V prior before (basisNames xs) a env),
    prior <:+ xs → Admits prior before →
    ∀ b, Declaration.family b ∈ prior → FamilyIotaReads s.model.normalize (basisNames xs) b

theorem publicModel_of_familyReads (V : Type _) [SetTheory V] {Γ : Families.Context}
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (ax : AxiomHypothesis V h.declarations) (reads : PrefixFamilyReads V h.declarations) :
    ∃ model, IsModel V model (· ∈ constantsOf (translate h.declarations)) := by
  obtain ⟨_,⟨s⟩⟩ := buildPublicSequential h.reaches ax
    (fun s suf prev => s.toPublic V prev (reads s suf prev))
    (fun p hp => coverage (.point p) hp)
    (familyExtensions h.reaches (fun b hb => coverage (.family b) hb))
  exact ⟨_,s.toPublic V h.reaches (reads s (List.suffix_refl _) h.reaches)⟩

theorem publicModel_of_standard_familyReads (V : Type _) [SetTheory V] {Γ : Families.Context}
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations) (reads : PrefixFamilyReads V h.declarations) :
    ∃ model, IsModel V model (· ∈ constantsOf (translate h.declarations)) :=
  publicModel_of_familyReads V h coverage (standardAxiomsOnly_hypothesis V standard) reads

theorem noUniversalType_of_standard_familyReads (V : Type _) [SetTheory V] {Γ : Families.Context}
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations) (reads : PrefixFamilyReads V h.declarations)
    {c : ConLeche.ConstantInfo} (declared : c ∈ constantsOf (translate h.declarations)) :
    c.type ≠ .forallE (.sort .zero) (.bvar 0) := by
  obtain ⟨_,valid⟩ := publicModel_of_standard_familyReads V h coverage standard reads
  exact noUniversalRecord V valid declared

end VLean.TermAdmission.SmallBasis
