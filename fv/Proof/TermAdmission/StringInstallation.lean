import Proof.TermAdmission.NestedRelaxedAuxiliary
/- The string auxiliary uses the arithmetic model induction. Only the new
singleton records and their actual source roles need a separate dispatch. -/
import Spec.StringCertificate.Coverage
import Proof.TermAdmission.CertificateInstallation
import Proof.TermAdmission.UTF8Elimination

set_option autoImplicit false
namespace VLean.TermAdmission.StringCertificate
open Core Core.Admission Core.Families CoreSoundness
open ConLeche ConLeche.Model
open SmallBasis StructuralShape CertificateSingleton

def extraKeys : List Name := ArithmeticClassPin.hpow.name :: newPins.map Pin.key

set_option maxRecDepth 100000 in
private theorem onlyThese :
    StructuralPrelude.noOtherFamilyCollisions environment (CertificatePrelude.allKeys ++ extraKeys) = true := by decide

private theorem keepsBasis : Keeps SmallBasis.env environment :=
  fun k ci hit => keepsArithmetic.1 k ci (CertificatePrelude.keepsBasis _ _ hit)

set_option maxRecDepth 100000 in
private theorem vacant : environment.find? .anonymous = none := by decide

private theorem protectedType {prior b m}
    (mem : m ∈ b.members) (matched : Reserved.blockMatches (canonical prior) b = true) :
    b.members = [m] := by
  cases members : b.members with
  | nil => simp [members] at mem
  | cons x tail =>
    cases tail with
    | nil => exact congrArg (fun x => [x]) (by simpa [members] using mem : m = x).symm
    | cons => simp [Reserved.blockMatches,members] at matched

private theorem replaySingleton {V : Type _} [SetTheory V] {xs prior final Γ Δ b a m} {p : Pin}
    (mem : p ∈ newPins) (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (auxiliaryNames xs environment) a environment)
    (history : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (one : b.members = [m]) (key : m.former.name = p.key)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (keeps : Keeps environment s.env) (tables : KeepsTables environment s.env) :
    ∃ ex : s.Extension (.family b :: prior) Δ,
      FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs environment) b := by
  apply replayFrom (fun _ _ h => h) (fun _ _ => rfl) (checked p mem) vacant hist suffix
    s history fresh new step one key matched keeps tables
  intro c src fk family _ h
  rcases h with rfl | rfl
  · simp [newPins] at mem
  · exact UTF8.notLarge s keeps one fk src family

theorem familyExtensions {V : Type _} [SetTheory V] {xs final}
    (hist : Admits xs final) (coverage : ∀ b, Core.Admission.Declaration.family b ∈ xs → StringCovered (.family b))
    (a : Nat → List Nat → V) : PublicFamilyExtensionsAt V xs a environment := by
  intro prior Γ Δ b suffix priorAdmits fresh new auth step s keeps tables
  by_cases plain : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames
  · apply CertificatePrelude.ordinaryExtension hist a keepsArithmetic.1 keepsArithmetic.2 vacant onlyThese
      _ suffix priorAdmits fresh new step plain s keeps tables
    intro prior Γ Δ b m suffix priorAdmits fresh new step plain one key matched s keeps tables
    rcases key with andKey | other
    · exact CertificatePrelude.replayAndAt keepsArithmetic.1 keepsArithmetic.2 hist suffix s priorAdmits fresh new
        step one andKey matched keeps tables
    · rcases List.mem_cons.mp other with hpow | singleton
      · exact replayArithmeticClass hpowReads hist suffix s priorAdmits fresh new step
          plain one hpow matched keeps tables
      · obtain ⟨p,hp,name⟩ := List.mem_map.mp singleton
        exact replaySingleton hp hist suffix s priorAdmits fresh new step one name.symm matched keeps tables
  obtain ⟨e,he,hp⟩ : ∃ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames :=
    Classical.byContradiction fun no => plain fun e he p => no ⟨e,he,p⟩
  have matched := auth e he hp
  rcases coverage b (suffix.subset (.head _)) with (old | bad) | extra
  · exact publicBasisFamilyStep keepsBasis hist suffix priorAdmits fresh new step matched plain old s keeps
  · contradiction
  · obtain ⟨m,mem,st | ch⟩ := extra
    · exact replaySingleton (p := .string) (by decide) hist suffix s priorAdmits fresh new step
        (protectedType mem matched) st matched keeps tables
    · exact replaySingleton (p := .char) (by decide) hist suffix s priorAdmits fresh new step
        (protectedType mem matched) ch matched keeps tables

set_option maxRecDepth 100000 in
theorem buildPublicWithNested {V : Type _} [SetTheory V] {xs final} (hist : Admits xs final)
    (ax : AxiomHypothesis V xs) (accepted : Accepted)
    (points : ∀ p, Core.Admission.Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames →
      p.name ≠ quotSoundName → PointInstallName p.name ∨ (environment.find? p.name).isSome)
    (families : ∀ b, Core.Admission.Declaration.family b ∈ xs → StringCovered (.family b))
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
theorem soundnessWithCheckedPrelude (V : Type _) [SetTheory V] (Γ : Context)
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, StringCovered d)
    (ax : AxiomHypothesis V h.declarations) (accepted : Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ constantsOf (translate h.declarations)) := by
  obtain ⟨m,cover⟩ := modeled V accepted
  let base := CanonicalAuxiliary.ofChecks m cover authenticated
  have points (p : Point) (mem : Core.Admission.Declaration.point p ∈ h.declarations)
      (prot : p.name ∈ Reserved.protectedNames) (off : p.name ≠ quotSoundName) :
      PointInstallName p.name ∨ (environment.find? p.name).isSome := by
    have oldCopy : PointInstallName p.name ∨ (CertificatePrelude.environment.find? p.name).isSome →
        PointInstallName p.name ∨ (environment.find? p.name).isSome := by
      intro guarded
      rcases guarded with ok | stored
      · exact .inl ok
      · obtain ⟨ci,loc⟩ := Option.isSome_iff_exists.mp stored
        exact .inr (Option.isSome_iff_exists.mpr ⟨ci,keepsArithmetic.1 _ _ loc⟩)
    rcases coverage (.point p) mem with (old | cert) | extra
    · exact oldCopy (CertificatePrelude.supports (.inl (old prot)) off)
    · exact oldCopy (CertificatePrelude.supports (.inr cert) off)
    · rcases extra with eq | eq <;> rw [eq] <;> exact .inr rfl
  have noNested : NoNested h.declarations := fun p hp => by
    simpa [StringCovered,ArithmeticCovered,Covered] using coverage (.nested p) hp
  obtain ⟨_,s,read⟩ := buildPublicOnAuxiliary h.reaches ax m cover
    (base.publicPoints h.reaches points (show environment.find? quotSoundName = none from rfl))
    (familyExtensions h.reaches (fun b hb => coverage (.family b) hb)) noNested
  exact ⟨_,s.toPublic V h.reaches noNested read⟩

end VLean.TermAdmission.StringCertificate
