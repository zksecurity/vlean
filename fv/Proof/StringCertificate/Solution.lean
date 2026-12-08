import Proof.TermAdmission.StringInstallation
import Proof.TermAdmission.PublicAxiomCorollaries

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

theorem soundnessStrings (V : Type _) [ConLeche.SetTheory V]
    (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, StringCovered d)
    (ax : AxiomHypothesis V h.declarations) (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  StringCertificate.soundnessWithCheckedPrelude V Γ h coverage ax accepted

theorem soundnessStringsStandard (V : Type _) [ConLeche.SetTheory V]
    (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, StringCovered d)
    (standard : StandardAxiomsOnly h.declarations) (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  soundnessStrings V Γ h coverage (standardAxiomsOnly_hypothesis V standard) accepted

end VLean.TermAdmission
