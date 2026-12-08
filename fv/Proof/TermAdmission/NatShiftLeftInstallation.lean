import Proof.TermAdmission.NestedRelaxedAuxiliary
import Proof.TermAdmission.NatShiftLeftFamilyReplay
import Proof.TermAdmission.StructuralInstallation

set_option autoImplicit false
namespace VLean.TermAdmission.NatShiftLeftPrelude
open Core Core.Admission Core.Families
open ConLeche ConLeche.SetTheory ConLeche.Model
open SmallBasis StructuralShape

private def extraKeys : List Name := shiftClassPins.map ArithmeticClassPin.name
private def allKeys : List Name := StructuralPrelude.structureKeys ++ extraKeys

set_option maxRecDepth 100000 in
private theorem onlyThese : StructuralPrelude.noOtherFamilyCollisions environment allKeys = true := by decide

private theorem keepsBasis : Keeps SmallBasis.env environment :=
  fun k ci hit => keepsStructural.1 k ci (StructuralPrelude.keepsBasis k ci hit)

theorem familyExtensions {V : Type _} [SetTheory V] {xs final}
    (hist : Admits xs final) (coverage : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (a : Nat → List Nat → V) : PublicFamilyExtensionsAt V xs a environment := by
  apply publicFamilyExtensionsThroughBasis keepsBasis hist coverage a
  intro prior Γ Δ b suffix priorAdmits fresh new step plain s keeps tables
  rcases StructuralPrelude.structureCasesAt onlyThese hist suffix step plain with ⟨m,one,key,matched⟩ | fallback
  · rcases List.mem_append.mp key with structural | multiplication
    · obtain ⟨pin,_,eq⟩ := List.mem_map.mp structural
      exact StructuralShape.replayAt keepsStructural.1 keepsStructural.2 hist suffix s priorAdmits fresh new step
        plain one eq.symm matched keeps tables
    · obtain ⟨pin,mem,eq⟩ := List.mem_map.mp multiplication
      exact replayArithmeticClass (shiftClassRead mem) hist suffix s priorAdmits fresh new step
        plain one eq.symm matched keeps tables
  · exact finishStage s (ordinaryStageAt hist suffix s priorAdmits fresh step plain fallback)

set_option maxRecDepth 100000 in
theorem buildPublicWithNested {V : Type _} [SetTheory V] {xs final} (hist : Admits xs final)
    (ax : AxiomHypothesis V xs)
    (points : ∀ p, Core.Admission.Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames →
      p.name ≠ quotSoundName → PointInstallName p.name ∨ (environment.find? p.name).isSome)
    (families : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (unprotected : NestedUnprotected xs) :
    ∃ (a : Nat → List Nat → V)
      (s : HistoryModel V xs final (auxiliaryNames xs environment) a environment),
      s.Ready ∧ s.NestedReady := by
  obtain ⟨m,cover⟩ := modeled V
  let base := CanonicalAuxiliary.ofChecks m cover authenticated
  exact buildPublicOnAuxiliaryWithNested hist ax m cover
    (base.publicPoints hist points (show environment.find? quotSoundName = none from rfl))
    (familyExtensions hist families)
    (fun a => publicNestedExtensionsAtThroughBasis hist unprotected environment (by decide) keepsBasis a)
    unprotected

theorem buildPublic {V : Type _} [SetTheory V] {xs final} (hist : Admits xs final)
    (ax : AxiomHypothesis V xs)
    (points : ∀ p, Core.Admission.Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames →
      p.name ≠ quotSoundName → PointInstallName p.name ∨ (environment.find? p.name).isSome)
    (families : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (noNested : NoNested xs) :
    ∃ (a : Nat → List Nat → V)
      (s : HistoryModel V xs final (auxiliaryNames xs environment) a environment), s.Ready := by
  obtain ⟨m,cover⟩ := modeled V
  let base := CanonicalAuxiliary.ofChecks m cover authenticated
  exact buildPublicOnAuxiliary hist ax m cover
    (base.publicPoints hist points (show environment.find? quotSoundName = none from rfl))
    (familyExtensions hist families) noNested

end VLean.TermAdmission.NatShiftLeftPrelude
