/- Non-vacuity of the arithmetic certificate theorems with the exact Nat.div
   declaration and a checked proof closure, without object-language axioms. -/
import Proof.TermAdmission.NatDivisionRealHistory
import Proof.TermAdmission.CertificateInstallation
import Proof.TermAdmission.PublicAxiomCorollaries
import Proof.TermAdmission.ExportedProofBodies

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace VLean.TermAdmission.NatDivisionStandard
open Core Core.Admission Core.Families
open NatDivisionRealHistory (divPrior divContext divPoint reachesDiv)

private local instance (d : Declaration) : Decidable (Covered d) := by
  cases d <;> unfold Covered <;> infer_instance
private local instance (d : Declaration) : Decidable (ArithmeticCovered d) := by
  cases d <;> unfold ArithmeticCovered <;> infer_instance

theorem covered : ∀ d ∈ divPrior, ArithmeticCovered d := by decide

theorem exportedTheoremBodies : ExportedProofBodies.theoremBodiesMatch divPrior
    ArithmeticCertificateData.declarations = true := by decide

private def axiomFree : Declaration → Bool
  | .point ⟨_,_,_,_,.axiomDecl⟩ => false
  | _ => true

theorem noObjectAxioms (p : Point) (mem : Declaration.point p ∈ divPrior) :
    p.value ≠ .axiomDecl := by
  have all : divPrior.all axiomFree = true := by decide
  have h := List.all_eq_true.mp all _ mem
  intro eq
  cases p with
  | mk i name us type value =>
    change value = .axiomDecl at eq
    subst value
    cases h

theorem standard : StandardAxiomsOnly divPrior := by
  intro later p prior hyp ax
  have mem : Declaration.point p ∈ divPrior := hyp ▸ List.mem_append_right _ (.head _)
  exact (noObjectAxioms p mem ax).elim

theorem model (V : Type _) [ConLeche.SetTheory V] (accepted : ArithmeticCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate divPrior)) :=
  CertificatePrelude.soundnessWithCheckedPrelude V divContext ⟨divPrior,reachesDiv⟩ covered
    (standardAxiomsOnly_hypothesis V standard) accepted

theorem witness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natDivName ∧
      canonical h.declarations p.index = some ConLeche.natDivName ∧
      Γ.1.natOpClass p.index = 4 ∧ ¬ Covered (.point p) ∧
      (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      StandardAxiomsOnly h.declarations ∧
      (ArithmeticCertificate.Accepted →
        ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))) :=
  ⟨divContext,⟨divPrior,reachesDiv⟩,divPoint,.head _,rfl,by decide,rfl,by decide,covered,
    standard,model V⟩

end VLean.TermAdmission.NatDivisionStandard
