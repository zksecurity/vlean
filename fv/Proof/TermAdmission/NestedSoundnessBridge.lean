import Proof.TermAdmission.PublicFamilyInstallation

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission
open ConLeche (SetTheory IsModel constantsOf)

/-- Once a nested installer supplies the new history invariant and its
stored-rule readings, all existing public axioms and subsequent
context extensions work unchanged. The installer remains a proof-side goal. -/
theorem soundnessWithNestedInstaller (V : Type _) [SetTheory V] {Γ : Families.Context}
    (h : Admitted Γ) (points : ∀ p, Declaration.point p ∈ h.declarations → Covered (.point p))
    (families : ∀ b, Declaration.family b ∈ h.declarations → Covered (.family b))
    (unprotected : NestedUnprotected h.declarations)
    (nested : ∀ a, SmallBasis.PublicNestedExtensions V h.declarations a)
    (ax : AxiomHypothesis V h.declarations) :
    ∃ model, IsModel V model (· ∈ constantsOf (translate h.declarations)) := by
  obtain ⟨_,s,read,nread⟩ := SmallBasis.buildPublicSequentialWithNested h.reaches ax points
    (SmallBasis.publicFamilyExtensions h.reaches families) nested unprotected
  exact ⟨_,s.toPublicNested V h.reaches unprotected read (fun p h => (nread p h).1)
    (fun p h => (nread p h).2)⟩

end VLean.TermAdmission
