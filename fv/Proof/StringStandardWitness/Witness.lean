import Proof.TermAdmission.StringRealStandard

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

theorem reservedStringStandardWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (s c : Families.Block) (sm cm : Families.Member) (p : Point),
      Declaration.family s ∈ h.declarations ∧ Declaration.family c ∈ h.declarations ∧
      s.members = [sm] ∧ c.members = [cm] ∧
      sm.former.name = ConLeche.stringName ∧ cm.former.name = ConLeche.charName ∧
      canonical h.declarations sm.former.index = some ConLeche.stringName ∧
      canonical h.declarations cm.former.index = some ConLeche.charName ∧
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.stringOfListName ∧
      canonical h.declarations p.index = some ConLeche.stringOfListName ∧
      ¬ ArithmeticCovered (.point p) ∧ (∀ d ∈ h.declarations, StringCovered d) ∧
      StandardAxiomsOnly h.declarations ∧
      (StringCertificate.Accepted →
        ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))) :=
  StringRealStandard.witness V

end VLean.TermAdmission
