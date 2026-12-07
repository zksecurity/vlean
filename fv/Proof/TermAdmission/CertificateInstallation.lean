/- Install the arithmetic auxiliary independently of history order.
Only exact authenticated family and point records may reuse its names. -/
import Proof.TermAdmission.CertificateSingletonReplay
import Proof.TermAdmission.CertificateIndexedReplay
import Proof.TermAdmission.StructuralInstallation
import Proof.TermAdmission.NatShiftLeftInstallation

set_option autoImplicit false
namespace VLean.TermAdmission.CertificatePrelude
open Core Core.Admission Core.Families
open ConLeche ConLeche.Model
open SmallBasis StructuralShape

private def classPins : List ArithmeticClassPin :=
  [.mul,.add,.sub,.div,.mod,.hmul,.hadd,.hsub,.hdiv,.hmod]

private def singletonPins : List CertificateSingleton.Pin :=
  [.le,.lt,.beq,.decidable,.psigma,.trueProp]

def indexedKeys : List Name := [falseName,.str .anonymous "HEq",natName.str "le"]

private def allKeys : List Name := StructuralPrelude.structureKeys ++ classPins.map ArithmeticClassPin.name ++
  singletonPins.map CertificateSingleton.Pin.key ++ indexedKeys

set_option maxRecDepth 100000 in
private theorem onlyThese : StructuralPrelude.noOtherFamilyCollisions environment allKeys = true := by decide

private theorem keepsStructural : Keeps StructuralPrelude.environment environment ∧
    KeepsTables StructuralPrelude.environment environment := by
  constructor
  · intro k ci found
    exact keepsShift.1 k ci (NatShiftLeftPrelude.keepsStructural.1 k ci found)
  · intro k present
    obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp present
    exact (keepsShift.2 k (Option.isSome_iff_exists.mpr ⟨_,NatShiftLeftPrelude.keepsStructural.1 k ci found⟩)).trans
      (NatShiftLeftPrelude.keepsStructural.2 k present)

private theorem keepsBasis : Keeps SmallBasis.env environment :=
  fun k ci hit => keepsStructural.1 k ci (StructuralPrelude.keepsBasis k ci hit)

/-- The three indexed or empty cases read their own generated recursors.
Everything else can use the two structure installers or fall back on the
general fresh-name family installation. -/
def IndexedReplay (V : Type _) [SetTheory V] (xs : List Core.Admission.Declaration)
    (a : Nat → List Nat → V) : Prop :=
  ∀ prior Γ Δ b m, (.family b :: prior) <:+ xs → Admits prior Γ →
    (∀ e ∈ b.entries, Fresh Γ e.constant.index) → NewNames prior (.family b) →
    FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ →
    (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) →
    b.members = [m] → m.former.name ∈ indexedKeys →
    Reserved.blockMatches (canonical prior) b = true →
    ∀ s : HistoryModel V prior Γ (auxiliaryNames xs environment) a environment,
      Keeps environment s.env → KeepsTables environment s.env →
      ∃ ex : s.Extension (.family b :: prior) Δ,
        FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs environment) b

private theorem indexedReplay {V : Type _} [SetTheory V] {xs final}
    (hist : Admits xs final) (a : Nat → List Nat → V) : IndexedReplay V xs a := by
  intro prior Γ Δ b m suffix earlier fresh new step ordinary one key matched s keep tableKeep
  let n := auxiliaryNames xs environment
  have pinned : PinnedNames (.family b :: prior) n := fun _ _ h known =>
    historyNamesOnPrefix hist suffix _ h (List.mem_append_left _ known)
  have read :
      (0 < m.numIndices ∨ m.ctors.length ≠ 1) ∧ FamilyReads b m n s.env ∧ MajorReplay b m n ∧
        ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n) := by
    simp only [indexedKeys,List.mem_cons,List.mem_nil_iff,or_false] at key
    rcases key with low | eq | le
    · have hp := FalseReplay.identity one low matched
      exact ⟨.inr (by simp [hp.ctors]),CertificateIndexed.False.replay hist suffix s fresh new step matched one low keep⟩
    · obtain ⟨_,_,_,_,_,raw⟩ := ReservedHEqShape.heqRawOfStep step (by simp [one]) eq new matched
      exact ⟨.inl (by rw [raw.indices]; decide),CertificateIndexed.HEq.replay hist suffix s fresh new step matched one eq keep⟩
    · obtain ⟨_,_,_,_,i⟩ := ReservedNatLeShape.leIdentity one le new matched (ReservedNatLeShape.canonicalInj earlier)
      exact ⟨.inr (by simp [i.ctors]),CertificateIndexed.NatLe.replay hist suffix s earlier fresh new step matched one le keep⟩
  obtain ⟨noTable,records,majors,rules⟩ := read
  exact finishFamilyReplay s earlier fresh new step ordinary one records (.inr noTable) majors pinned rules

theorem familyExtensions {V : Type _} [SetTheory V] {xs final}
    (hist : Admits xs final) (coverage : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (a : Nat → List Nat → V) : PublicFamilyExtensionsAt V xs a environment := by
  apply publicFamilyExtensionsThroughBasis keepsBasis hist coverage a
  intro prior Γ Δ b suffix priorAdmits fresh new step plain s keeps tables
  rcases StructuralPrelude.structureCasesAt onlyThese hist suffix step plain with ⟨m,one,key,matched⟩ | fallback
  · simp only [allKeys,List.mem_append] at key
    rcases key with ((structural | arithmetic) | singleton) | indexedKey
    · obtain ⟨pin,_,eq⟩ := List.mem_map.mp structural
      exact StructuralShape.replayAt keepsStructural.1 keepsStructural.2 hist suffix s priorAdmits fresh new step
        plain one eq.symm matched keeps tables
    · obtain ⟨pin,_,eq⟩ := List.mem_map.mp arithmetic
      exact replayArithmeticClass (classReads pin) hist suffix s priorAdmits fresh new step
        plain one eq.symm matched keeps tables
    · obtain ⟨pin,_,eq⟩ := List.mem_map.mp singleton
      exact CertificateSingleton.replay hist suffix s priorAdmits fresh new step plain one eq.symm matched keeps tables
    · exact indexedReplay hist a prior Γ Δ b m suffix priorAdmits fresh new step plain one indexedKey matched s keeps tables
  · exact finishStage s (ordinaryStageAt hist suffix s priorAdmits fresh step plain fallback)

set_option maxRecDepth 100000 in
theorem buildPublic {V : Type _} [SetTheory V] {xs final} (hist : Admits xs final)
    (ax : AxiomHypothesis V xs) (accepted : run = .ok environment)
    (points : ∀ p, Core.Admission.Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames →
      p.name ≠ quotSoundName → PointInstallName p.name ∨ (environment.find? p.name).isSome)
    (families : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b)) :
    ∃ (a : Nat → List Nat → V)
      (s : HistoryModel V xs final (auxiliaryNames xs environment) a environment), s.Ready := by
  obtain ⟨m,cover⟩ := modeled V accepted
  let base := CanonicalAuxiliary.ofChecks m cover authenticated
  exact buildPublicOnAuxiliary hist ax m cover
    (base.publicPoints hist points (show environment.find? quotSoundName = none from rfl))
    (familyExtensions hist families)

/-- The arithmetic extension needs only the indicated closed checker result.
This is proof-side until the permitted checker computation has a compatible
separate comparator challenge. -/
def ArithmeticCovered (d : Core.Admission.Declaration) : Prop :=
  Covered d ∨ match d with
  | .point p => p.name ∈ natDivModNames
  | _ => False

set_option maxRecDepth 100000 in
private theorem supports {k : Name}
    (h : k ∈ SmallBasis.PointNames ++ StructuralNatNames ++ CertificateBackedNatNames ∨ k ∈ natDivModNames)
    (off : k ≠ quotSoundName) : PointInstallName k ∨ (environment.find? k).isSome := by
  simp only [SmallBasis.PointNames,StructuralNatNames,CertificateBackedNatNames,natDivModNames,List.cons_append,
    List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact (off rfl).elim | exact .inl (.wrapper (by decide)) | exact .inr rfl

theorem soundnessWithCheckedPrelude (V : Type _) [SetTheory V] (Γ : Context)
    (h : Admitted Γ) (coverage : ∀ d ∈ h.declarations, ArithmeticCovered d)
    (ax : AxiomHypothesis V h.declarations) (accepted : run = .ok environment) :
    ∃ model, ConLeche.IsModel V model (· ∈ constantsOf (translate h.declarations)) := by
  obtain ⟨_,s,read⟩ := buildPublic h.reaches ax accepted (fun p hp prot off => by
    rcases coverage (.point p) hp with covered | cert
    · exact supports (.inl (covered prot)) off
    · exact supports (.inr cert) off)
    (fun b hb => (coverage (.family b) hb).elim id False.elim)
  exact ⟨_,s.toPublic V h.reaches read⟩

end VLean.TermAdmission.CertificatePrelude
