/- The exact String and Char blocks and String.ofList, with their exported
   proofs admitted from the empty context instead of supplied as axioms. -/
import Proof.TermAdmission.StringRealFinal
import Proof.TermAdmission.StringInstallation
import Proof.TermAdmission.PublicAxiomCorollaries
import Proof.TermAdmission.ExportedProofBodies

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace VLean.TermAdmission.StringRealStandard
open Core Core.Admission Core.Families
open StringRealFinal (finalPrior finalContext reachesOfList)
open StringWitness (ofListPoint)

private local instance (d : Declaration) : Decidable (Covered d) := by
  cases d <;> unfold Covered <;> infer_instance
private local instance (d : Declaration) : Decidable (ArithmeticCovered d) := by
  cases d <;> unfold ArithmeticCovered <;> infer_instance
private local instance (d : Declaration) : Decidable (StringCovered d) := by
  cases d <;> unfold StringCovered <;> infer_instance

theorem covered : ∀ d ∈ finalPrior, StringCovered d := by decide

theorem exportedTheoremBodies : ExportedProofBodies.theoremBodiesMatch finalPrior
    (ArithmeticCertificateData.declarations ++ StringCertificateData.declarations) = true := by decide

private def axiomFree : Declaration → Bool
  | .point ⟨_,_,_,_,.axiomDecl⟩ => false
  | _ => true

theorem noObjectAxioms (p : Point) (mem : Declaration.point p ∈ finalPrior) :
    p.value ≠ .axiomDecl := by
  have all : finalPrior.all axiomFree = true := by decide
  have h := List.all_eq_true.mp all _ mem
  intro eq
  cases p with
  | mk i name us type value =>
    change value = .axiomDecl at eq
    subst value
    cases h

theorem standard : StandardAxiomsOnly finalPrior := by
  intro later p prior hyp ax
  have mem : Declaration.point p ∈ finalPrior := hyp ▸ List.mem_append_right _ (.head _)
  exact (noObjectAxioms p mem ax).elim

theorem model (V : Type _) [ConLeche.SetTheory V] (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate finalPrior)) :=
  StringCertificate.soundnessWithCheckedPrelude V finalContext ⟨finalPrior,reachesOfList⟩ covered
    (standardAxiomsOnly_hypothesis V standard) accepted

theorem witness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (h : Admitted Γ) (s c : Block) (sm cm : Member) (p : Point),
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
  ⟨finalContext,⟨finalPrior,reachesOfList⟩,WitnessStringFamilies.block false,WitnessStringFamilies.block true,
    WitnessStringFamilies.member false,WitnessStringFamilies.member true,ofListPoint,
    .tail _ (.tail _ (.head _)),(by repeat' first | exact .head _ | apply List.Mem.tail),
    rfl,rfl,rfl,rfl,by decide,by decide,.head _,rfl,by decide,by decide,covered,
    standard,model V⟩

end VLean.TermAdmission.StringRealStandard
