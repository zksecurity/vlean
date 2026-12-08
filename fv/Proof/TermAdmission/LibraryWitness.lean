/- The exact String closure with its exported proofs contains the exact Nat.div history: the
string chain extends `NatDivisionRealHistory.divPrior`. -/
import Proof.TermAdmission.StringRealStandard
import Proof.TermAdmission.PublicAxiomCorollaries

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace VLean.TermAdmission.LibraryWitness
open Core Core.Admission Core.Families
open StringRealFinal (finalPrior finalContext reachesOfList)

theorem divSuffix : NatDivisionRealHistory.divPrior <:+ finalPrior := by
  repeat' first
    | exact List.suffix_refl _
    | refine List.IsSuffix.trans ?_ (List.suffix_cons _ _)

theorem divMember : Declaration.point NatDivisionRealHistory.divPoint ∈ finalPrior :=
  divSuffix.subset (.head _)

theorem divCanonical :
    canonical finalPrior NatDivisionRealHistory.divPoint.index = some ConLeche.natDivName := by
  decide

theorem witness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (div ofList : Point) (s c : Families.Block)
      (sm cm : Families.Member),
      StandardAxiomsOnly h.declarations ∧ AxiomHypothesis V h.declarations ∧
      (∀ p : Point, Declaration.point p ∈ h.declarations → p.value ≠ .axiomDecl) ∧
      Declaration.point div ∈ h.declarations ∧ div.name = ConLeche.natDivName ∧
      canonical h.declarations div.index = some ConLeche.natDivName ∧
      Declaration.family c ∈ h.declarations ∧ c.members = [cm] ∧ cm.former.name = ConLeche.charName ∧
      canonical h.declarations cm.former.index = some ConLeche.charName ∧
      Declaration.family s ∈ h.declarations ∧ s.members = [sm] ∧ sm.former.name = ConLeche.stringName ∧
      canonical h.declarations sm.former.index = some ConLeche.stringName ∧
      Declaration.point ofList ∈ h.declarations ∧ ofList.name = ConLeche.stringOfListName ∧
      canonical h.declarations ofList.index = some ConLeche.stringOfListName := by
  exact ⟨finalContext,⟨finalPrior,reachesOfList⟩,NatDivisionRealHistory.divPoint,
    StringWitness.ofListPoint,WitnessStringFamilies.block false,WitnessStringFamilies.block true,
    WitnessStringFamilies.member false,WitnessStringFamilies.member true,
    StringRealStandard.standard,standardAxiomsOnly_hypothesis V StringRealStandard.standard,
    StringRealStandard.noObjectAxioms,divMember,by decide,divCanonical,
    (by repeat' first | exact .head _ | apply List.Mem.tail),rfl,rfl,by decide,
    .tail _ (.tail _ (.head _)),rfl,rfl,by decide,.head _,rfl,by decide⟩

end VLean.TermAdmission.LibraryWitness
