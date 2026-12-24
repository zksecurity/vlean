import Proof.EndToEnd.Admission
import Proof.EndToEnd.Prelude.Run

/-! The model theory of `Admission` without the `Accepted` premise.

`Accepted` states that con-leche's cached checker accepts the bundled
certificate. The proofs use it only to get a model of the environment the
certificate installs. `Prelude.modeled` proves that model from the
specification's own checker, so the statements below need no premise about a
run. `Accepted` itself remains unproved here. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open Core.Admission TermAdmission TermAdmission.StringCertificate
open CoreSoundness SmallBasis StructuralShape
open ConLeche ConLeche.Model

open private keepsBasis from Proof.TermAdmission.StringInstallation

set_option maxRecDepth 100000 in
/-- `StringCertificate.buildPublicWithNested` without its premise. -/
theorem buildPublicWithNested {V : Type _} [SetTheory V] {xs final} (hist : Admits xs final)
    (ax : AxiomHypothesis V xs)
    (points : ∀ p, Core.Admission.Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames →
      p.name ≠ quotSoundName → PointInstallName p.name ∨ (environment.find? p.name).isSome)
    (families : ∀ b, Core.Admission.Declaration.family b ∈ xs → StringCovered (.family b))
    (unprotected : NestedUnprotected xs) :
    ∃ (a : Nat → List Nat → V)
      (s : HistoryModel V xs final (auxiliaryNames xs environment) a environment),
      s.Ready ∧ s.NestedReady := by
  obtain ⟨m, cover⟩ := Prelude.modeled V
  let base := CanonicalAuxiliary.ofChecks m cover authenticated
  exact buildPublicOnAuxiliaryWithNested hist ax m cover
    (base.publicPoints hist points (show environment.find? quotSoundName = .none from rfl))
    (familyExtensions hist families)
    (fun a => publicNestedExtensionsAtThroughBasis hist unprotected environment (by decide) keepsBasis a)
    unprotected

set_option maxRecDepth 100000 in
/-- `TermAdmission.soundness` without its premise. -/
theorem soundness (V : Type _) [SetTheory V] (Γ : Core.Families.Context)
    (h : Admitted Γ) (ax : AxiomHypothesis V h.declarations) :
    ∃ model, ConLeche.IsModel V model (· ∈ constantsOf (translate h.declarations)) := by
  have coverage : ∀ d ∈ h.declarations, StringCovered d := admits_stringCovered h.reaches
  have points (p : Point) (mem : Core.Admission.Declaration.point p ∈ h.declarations)
      (prot : p.name ∈ Reserved.protectedNames) (off : p.name ≠ quotSoundName) :
      PointInstallName p.name ∨ (environment.find? p.name).isSome := by
    have oldCopy : PointInstallName p.name ∨ (CertificatePrelude.environment.find? p.name).isSome →
        PointInstallName p.name ∨ (environment.find? p.name).isSome := by
      intro guarded
      rcases guarded with ok | stored
      · exact .inl ok
      · obtain ⟨ci, loc⟩ := Option.isSome_iff_exists.mp stored
        exact .inr (Option.isSome_iff_exists.mpr ⟨ci, keepsArithmetic.1 _ _ loc⟩)
    rcases coverage (.point p) mem with (old | cert) | extra
    · exact oldCopy (CertificatePrelude.supports (.inl (old prot)) off)
    · exact oldCopy (CertificatePrelude.supports (.inr cert) off)
    · rcases extra with eq | eq <;> rw [eq] <;> exact .inr rfl
  have unprotected : NestedUnprotected h.declarations := fun p hp => by
    simpa [StringCovered, ArithmeticCovered, Covered] using coverage (.nested p) hp
  obtain ⟨_, s, read, nread⟩ := buildPublicWithNested h.reaches ax points
    (fun b hb => coverage (.family b) hb) unprotected
  exact ⟨_, s.toPublicNested V h.reaches unprotected read
    (fun p hp => (nread p hp).1) (fun p hp => (nread p hp).2)⟩

/-- `TermAdmission.soundnessStandard` without its premise. -/
theorem soundnessStandard (V : Type _) [SetTheory V] (Γ : Core.Families.Context) (h : Admitted Γ)
    (standard : StandardAxiomsOnly h.declarations) :
    ∃ model, ConLeche.IsModel V model (· ∈ constantsOf (translate h.declarations)) :=
  soundness V Γ h (standardAxiomsOnly_hypothesis V standard)

end VLean.EndToEnd.Prelude

namespace VLean.EndToEnd

/-- An admitted claim has a model in every set theory. This is
`AdmittedClaim.hasModel` without its `Accepted` premise. -/
theorem AdmittedClaim.hasModel_closed {c : Claim} (admitted : AdmittedClaim c)
    (V : Type _) [ConLeche.SetTheory V] : HasModel V c := by
  obtain ⟨_, h, standard, target, context⟩ := admitted
  exact .of_subset target context (Prelude.soundnessStandard V _ h standard)

end VLean.EndToEnd
