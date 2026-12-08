import Proof.TermAdmission.CertificateInstallation
import Proof.TermAdmission.PublicAxiomCorollaries
import Proof.TermAdmission.NatCertificateWitnesses

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Primitive

theorem soundnessCertified (V : Type _) [ConLeche.SetTheory V]
    (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, ArithmeticCovered d)
    (ax : AxiomHypothesis V h.declarations) (accepted : ArithmeticCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  CertificatePrelude.soundnessWithCheckedPrelude V Γ h coverage ax accepted

theorem soundnessCertifiedStandard (V : Type _) [ConLeche.SetTheory V]
    (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, ArithmeticCovered d)
    (standard : StandardAxiomsOnly h.declarations) (accepted : ArithmeticCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  soundnessCertified V Γ h coverage (standardAxiomsOnly_hypothesis V standard) accepted

theorem reservedNatDivWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natDivName ∧
      canonical h.declarations p.index = some ConLeche.natDivName ∧
      Γ.1.natOpClass p.index = 4 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 0)) (.natLit 0) :=
  NatCertificateWitnesses.divWitness

theorem reservedNatModWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natModName ∧
      canonical h.declarations p.index = some ConLeche.natModName ∧
      Γ.1.natOpClass p.index = 5 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 0) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 0)) (.natLit 1) :=
  NatCertificateWitnesses.modWitness

theorem reservedNatShiftRightWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natShiftRightName ∧
      canonical h.declarations p.index = some ConLeche.natShiftRightName ∧
      Γ.1.natOpClass p.index = 14 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 2) (.natLit 1)) (.natLit 1) :=
  NatCertificateWitnesses.shiftWitness

end VLean.TermAdmission
