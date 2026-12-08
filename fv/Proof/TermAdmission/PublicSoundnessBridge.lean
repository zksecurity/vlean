import Proof.TermAdmission.NatShiftLeftInstallation
import Proof.TermAdmission.PublicAxiomCorollaries

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche (SetTheory IsModel constantsOf)

private theorem coveredPointSupported {k : ConLeche.Name}
    (member : k ∈ SmallBasis.PointNames ++ [ConLeche.autoParamName] ++ StructuralNatNames ++ CertificateBackedNatNames) (off : k ≠ ConLeche.quotSoundName) :
    PointInstallName k ∨ (NatShiftLeftPrelude.environment.find? k).isSome := by
  simp only [SmallBasis.PointNames,StructuralNatNames,CertificateBackedNatNames,List.cons_append,List.nil_append,
    List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact (off rfl).elim | exact .inl (.wrapper (by decide)) | exact .inr rfl

theorem coveredSoundness (V : Type _) [SetTheory V] (Γ : Families.Context)
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (ax : AxiomHypothesis V h.declarations) :
    ∃ model, IsModel V model (· ∈ constantsOf (translate h.declarations)) := by
  have unprotected : NestedUnprotected h.declarations := fun p hp => coverage (.nested p) hp
  obtain ⟨_,s,read,nread⟩ := NatShiftLeftPrelude.buildPublicWithNested h.reaches ax
    (fun p hp prot off => coveredPointSupported (coverage (.point p) hp prot) off)
    (fun b hb => coverage (.family b) hb) unprotected
  exact ⟨_,s.toPublicNested V h.reaches unprotected read (fun p hp => (nread p hp).1) (fun p hp => (nread p hp).2)⟩

theorem coveredSoundnessStandard (V : Type _) [SetTheory V] (Γ : Families.Context)
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations) :
    ∃ model, IsModel V model (· ∈ constantsOf (translate h.declarations)) :=
  coveredSoundness V Γ h coverage (standardAxiomsOnly_hypothesis V standard)

theorem noUniversalType (V : Type _) [SetTheory V] (Γ : Families.Context)
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations)
    {c : ConLeche.ConstantInfo} (declared : c ∈ constantsOf (translate h.declarations)) :
    c.type ≠ .forallE (.sort .zero) (.bvar 0) := by
  obtain ⟨_,valid⟩ := coveredSoundnessStandard V Γ h coverage standard
  exact noUniversalRecord V valid declared

end VLean.TermAdmission
