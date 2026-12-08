import Proof.TermAdmission.NatDivisionStandard

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

theorem reservedNatDivStandardWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natDivName ∧
      canonical h.declarations p.index = some ConLeche.natDivName ∧
      Γ.1.natOpClass p.index = 4 ∧ ¬ Covered (.point p) ∧
      (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      StandardAxiomsOnly h.declarations ∧
      (ArithmeticCertificate.Accepted →
        ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))) :=
  NatDivisionStandard.witness V

end VLean.TermAdmission
