import Proof.TermAdmission.NestedRelaxedAuxiliary
/- Complete the arithmetic history induction with the authenticated family replay. -/
import Proof.ArithmeticCertificate.Coverage
import Proof.TermAdmission.CertificateDispatch
import Proof.TermAdmission.CertificateAndReplay

set_option autoImplicit false
namespace VLean.TermAdmission.CertificatePrelude
open Core Core.Admission Core.Families
open ConLeche ConLeche.Model
open SmallBasis StructuralShape

theorem familyExtensions {V : Type _} [SetTheory V] {xs final}
    (hist : Admits xs final) (coverage : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (a : Nat → List Nat → V) : PublicFamilyExtensionsAt V xs a environment := by
  apply publicFamilyExtensionsThroughBasis keepsBasis hist coverage a
  intro prior Γ Δ b suffix priorAdmits fresh new step plain s keeps tables
  exact ordinaryExtension hist a (fun _ _ h => h) (fun _ _ => rfl) (by decide)
    (extraKeys := []) (by simpa using onlyThese)
    (fun suffix priorAdmits fresh new step _ one k matched s keeps tables => by
      rcases k with andKey | bad
      · exact replayAndAt (fun _ _ h => h) (fun _ _ => rfl) hist suffix s priorAdmits fresh new step one andKey matched keeps tables
      · contradiction)
    suffix priorAdmits fresh new step plain s keeps tables

set_option maxRecDepth 100000 in
theorem buildPublicWithNested {V : Type _} [SetTheory V] {xs final} (hist : Admits xs final)
    (ax : AxiomHypothesis V xs) (accepted : ArithmeticCertificate.Accepted)
    (points : ∀ p, Core.Admission.Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames →
      p.name ≠ quotSoundName → PointInstallName p.name ∨ (environment.find? p.name).isSome)
    (families : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (unprotected : NestedUnprotected xs) :
    ∃ (a : Nat → List Nat → V)
      (s : HistoryModel V xs final (auxiliaryNames xs environment) a environment),
      s.Ready ∧ s.NestedReady := by
  obtain ⟨m,cover⟩ := modeled V accepted
  let base := CanonicalAuxiliary.ofChecks m cover authenticated
  exact buildPublicOnAuxiliaryWithNested hist ax m cover
    (base.publicPoints hist points (show environment.find? quotSoundName = none from rfl))
    (familyExtensions hist families)
    (fun a => publicNestedExtensionsAtThroughBasis hist unprotected environment (by decide) keepsBasis a)
    unprotected

set_option maxRecDepth 100000 in
theorem buildPublic {V : Type _} [SetTheory V] {xs final} (hist : Admits xs final)
    (ax : AxiomHypothesis V xs) (accepted : ArithmeticCertificate.Accepted)
    (points : ∀ p, Core.Admission.Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames →
      p.name ≠ quotSoundName → PointInstallName p.name ∨ (environment.find? p.name).isSome)
    (families : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (noNested : NoNested xs) :
    ∃ (a : Nat → List Nat → V)
      (s : HistoryModel V xs final (auxiliaryNames xs environment) a environment), s.Ready := by
  obtain ⟨m,cover⟩ := modeled V accepted
  let base := CanonicalAuxiliary.ofChecks m cover authenticated
  exact buildPublicOnAuxiliary hist ax m cover
    (base.publicPoints hist points (show environment.find? quotSoundName = none from rfl))
    (familyExtensions hist families) noNested

set_option maxRecDepth 100000 in
theorem supports {k : Name}
    (h : k ∈ SmallBasis.PointNames ++ [ConLeche.autoParamName] ++ StructuralNatNames ++ CertificateBackedNatNames ∨ k ∈ natDivModNames)
    (off : k ≠ quotSoundName) : PointInstallName k ∨ (environment.find? k).isSome := by
  simp only [SmallBasis.PointNames,StructuralNatNames,CertificateBackedNatNames,natDivModNames,List.cons_append,
    List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact (off rfl).elim | exact .inl (.wrapper (by decide)) | exact .inr rfl

theorem soundnessWithCheckedPrelude (V : Type _) [SetTheory V] (Γ : Context)
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, ArithmeticCovered d)
    (ax : AxiomHypothesis V h.declarations) (accepted : ArithmeticCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ constantsOf (translate h.declarations)) := by
  have unprotected : NestedUnprotected h.declarations := fun p hp => by
    simpa [ArithmeticCovered,Covered] using coverage (.nested p) hp
  obtain ⟨_,s,read,nread⟩ := buildPublicWithNested h.reaches ax accepted (fun p hp prot off => by
    rcases coverage (.point p) hp with covered | cert
    · exact supports (.inl (covered prot)) off
    · exact supports (.inr cert) off)
    (fun b hb => (coverage (.family b) hb).elim id False.elim) unprotected
  exact ⟨_,s.toPublicNested V h.reaches unprotected read (fun p hp => (nread p hp).1) (fun p hp => (nread p hp).2)⟩

end VLean.TermAdmission.CertificatePrelude
