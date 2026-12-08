import Proof.TermAdmission.StringInstallation
import Proof.TermAdmission.PublicAxiomCorollaries
import Proof.TermAdmission.StringWitnessCharCompletion
import Proof.TermAdmission.StringWitnessFinal
import Proof.TermAdmission.CharStandard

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

theorem reservedCharStandardWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member),
      Declaration.family b ∈ h.declarations ∧ b.members = [m] ∧
      m.former.name = ConLeche.charName ∧
      canonical h.declarations m.former.index = some ConLeche.charName ∧
      Γ.1.stringAddress m.former.index = some .charType ∧
      ¬ ArithmeticCovered (.family b) ∧ (∀ d ∈ h.declarations, StringCovered d) ∧
      StandardAxiomsOnly h.declarations ∧
      (StringCertificate.Accepted →
        ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))) :=
  CharStandard.witness V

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

set_option maxRecDepth 100000 in
theorem reservedStringLiteralWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block)
      (m : Families.Member) (p : Point) (expanded : Expr),
      Declaration.family b ∈ h.declarations ∧ Declaration.point p ∈ h.declarations ∧
      b.members = [m] ∧ m.former.name = ConLeche.stringName ∧ p.name = ConLeche.stringOfListName ∧
      canonical h.declarations m.former.index = some ConLeche.stringName ∧
      canonical h.declarations p.index = some ConLeche.stringOfListName ∧
      Γ.1.stringAddress m.former.index = some .stringType ∧
      Γ.1.stringAddress p.index = some .ofList ∧
      (∀ d ∈ h.declarations, StringCovered d) ∧ ¬ ArithmeticCovered (.point p) ∧
      Core.Check Γ.1 Γ.2 (.strLit "λ") (.const m.former.index []) ∧
      Core.Infer Γ.1 Γ.2 (.strLit "λ") (.const m.former.index []) ∧
      Core.Recursive.StringExpansion (Core.Recursive.Full Γ.1 Γ.2) "λ" expanded ∧
      Core.DefEq Γ.1 Γ.2 (.strLit "λ") expanded true := by
  open StringWitnessFinal in
  have lit := StringWitnessSuffix.literalRows literals
  exact ⟨_,⟨finalPrior,reachesOfList⟩,StringWitnessSuffix.sf,
    WitnessStringFamilies.member false,StringWitness.ofListPoint,StringWitness.expanded,
    .tail _ (.tail _ (.tail _ (.head _))),.head _,
    rfl,rfl,rfl,names.1,names.2,rfl,rfl,covered,outside,lit⟩

end VLean.TermAdmission
