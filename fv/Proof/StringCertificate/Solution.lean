import Proof.TermAdmission.StringInstallation
import Proof.TermAdmission.PublicAxiomCorollaries
import Proof.TermAdmission.StringWitnessCharCompletion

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

set_option maxRecDepth 100000 in
theorem reservedCharWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member) (p : Point),
      Declaration.family b ∈ h.declarations ∧ Declaration.point p ∈ h.declarations ∧
      b.members = [m] ∧ m.former.name = ConLeche.charName ∧ p.name = ConLeche.charOfNatName ∧
      canonical h.declarations m.former.index = some ConLeche.charName ∧
      canonical h.declarations p.index = some ConLeche.charOfNatName ∧
      Γ.1.stringAddress m.former.index = some .charType ∧
      Γ.1.stringAddress p.index = some .charOfNat ∧
      (∀ d ∈ h.declarations, StringCovered d) := by
  open StringWitnessCharCompletion in
  exact ⟨_,⟨charOfNatPrior,reachesCharOfNat⟩,WitnessStringFamilies.block true,
    WitnessStringFamilies.member true,NatWitnessCharOfNat.ofNatPoint,(by repeat' first | exact .head _ | apply List.Mem.tail),.head _,
    rfl,rfl,rfl,names.1,names.2,rfl,rfl,covered⟩

end VLean.TermAdmission
