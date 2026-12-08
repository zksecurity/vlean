/- Install the arithmetic auxiliary independently of history order.
Only exact authenticated family and point records may reuse its names. -/
import Spec.ArithmeticCertificate.Coverage
import Proof.TermAdmission.CertificateSingletonReplay
import Proof.TermAdmission.CertificateIndexedReplay
import Proof.TermAdmission.CertificateOrReplay
import Proof.TermAdmission.StructuralInstallation
import Proof.TermAdmission.NatShiftLeftInstallation

set_option autoImplicit false
namespace VLean.TermAdmission.CertificatePrelude
open Core Core.Admission Core.Families
open ConLeche ConLeche.Model
open SmallBasis StructuralShape

private def classPins : List ArithmeticClassPin :=
  [.mul,.add,.sub,.div,.mod,.hmul,.hadd,.hsub,.hdiv,.hmod]

def indexedKeys : List Name := [falseName,.str .anonymous "HEq",natName.str "le",CertificateOr.key]

def allKeys : List Name := StructuralPrelude.structureKeys ++ classPins.map ArithmeticClassPin.name ++
  (CertificateSingleton.Pin.andProp :: CertificateSingleton.arithmeticPins).map CertificateSingleton.Pin.key ++ indexedKeys

set_option maxRecDepth 100000 in
private theorem onlyThese : StructuralPrelude.noOtherFamilyCollisions environment allKeys = true := by decide

theorem keepsStructural : Keeps StructuralPrelude.environment environment ∧
    KeepsTables StructuralPrelude.environment environment := by
  constructor
  · intro k ci found
    exact keepsShift.1 k ci (NatShiftLeftPrelude.keepsStructural.1 k ci found)
  · intro k present
    obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp present
    exact (keepsShift.2 k (Option.isSome_iff_exists.mpr ⟨_,NatShiftLeftPrelude.keepsStructural.1 k ci found⟩)).trans
      (NatShiftLeftPrelude.keepsStructural.2 k present)

theorem keepsBasis : Keeps SmallBasis.env environment :=
  fun k ci hit => keepsStructural.1 k ci (StructuralPrelude.keepsBasis k ci hit)

/-- The three indexed or empty cases read their own generated recursors.
Everything else can use the two structure installers or fall back on the
general fresh-name family installation. -/
def IndexedReplay (V : Type _) [SetTheory V] (xs : List Core.Admission.Declaration)
    (a : Nat → List Nat → V) (base : Env) : Prop :=
  ∀ prior Γ Δ b m, (.family b :: prior) <:+ xs → Admits prior Γ →
    (∀ e ∈ b.entries, Fresh Γ e.constant.index) → NewNames prior (.family b) →
    FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ →
    (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) →
    b.members = [m] → m.former.name ∈ indexedKeys →
    Reserved.blockMatches (canonical prior) b = true →
    ∀ s : HistoryModel V prior Γ (auxiliaryNames xs base) a base,
      Keeps base s.env → KeepsTables base s.env →
      ∃ ex : s.Extension (.family b :: prior) Δ,
        FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs base) b

private theorem indexedReplay {V : Type _} [SetTheory V] {xs final base}
    (copy : Keeps environment base) (vacant : base.find? .anonymous = none)
    (hist : Admits xs final) (a : Nat → List Nat → V) : IndexedReplay V xs a base := by
  intro prior Γ Δ b m suffix earlier fresh new step ordinary one key matched s keep tableKeep
  let n := auxiliaryNames xs base
  have pinned : PinnedNames (.family b :: prior) n := fun _ _ h known =>
    historyNamesOnPrefix hist suffix _ h (List.mem_append_left _ known)
  have read :
      (0 < m.numIndices ∨ m.ctors.length ≠ 1) ∧ FamilyReads b m n s.env ∧ MajorReplay b m n ∧
        ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n) := by
    simp only [indexedKeys,List.mem_cons,List.mem_nil_iff,or_false] at key
    rcases key with low | eq | le | orKey
    · have hp := FalseReplay.identity one low matched
      exact ⟨.inr (by simp [hp.ctors]),CertificateIndexed.False.replayAt hist suffix s fresh new step matched one low copy keep⟩
    · obtain ⟨_,_,_,_,_,raw⟩ := ReservedHEqShape.heqRawOfStep step (by simp [one]) eq new matched
      exact ⟨.inl (by rw [raw.indices]; decide),CertificateIndexed.HEq.replayAt hist suffix s fresh new step matched one eq copy keep⟩
    · obtain ⟨_,_,_,_,i⟩ := ReservedNatLeShape.leIdentity one le new matched (ReservedNatLeShape.canonicalInj earlier)
      exact ⟨.inr (by simp [i.ctors]),CertificateIndexed.NatLe.replayAt hist suffix s earlier fresh new step matched one le copy keep⟩
    · obtain ⟨noTable,h⟩ := CertificateOr.replayAt hist suffix s step matched one orKey copy keep vacant
      exact ⟨.inr noTable,h⟩
  obtain ⟨noTable,records,majors,rules⟩ := read
  exact finishFamilyReplay s earlier fresh new step ordinary one records (.inr noTable) majors pinned rules

/-- The arithmetic dispatch also works over a larger verified prelude.
Only its additional families need new replay proofs. -/
theorem ordinaryExtension {V : Type _} [SetTheory V] {xs final base extraKeys}
    (hist : Admits xs final) (a : Nat → List Nat → V)
    (copy : Keeps environment base) (copyTables : KeepsTables environment base)
    (vacant : base.find? .anonymous = none)
    (check : StructuralPrelude.noOtherFamilyCollisions base (allKeys ++ extraKeys) = true)
    (extra : ∀ {prior Γ Δ b m}, (.family b :: prior) <:+ xs → Admits prior Γ →
      (∀ e ∈ b.entries, Fresh Γ e.constant.index) → NewNames prior (.family b) →
      FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ →
      (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) →
      b.members = [m] → (m.former.name = CertificateSingleton.Pin.andProp.key ∨ m.former.name ∈ extraKeys) →
      Reserved.blockMatches (canonical prior) b = true →
      ∀ s : HistoryModel V prior Γ (auxiliaryNames xs base) a base,
        Keeps base s.env → KeepsTables base s.env →
        ∃ ex : s.Extension (.family b :: prior) Δ, FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs base) b)
    {prior Γ Δ b} (suffix : (.family b :: prior) <:+ xs) (priorAdmits : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (plain : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (s : HistoryModel V prior Γ (auxiliaryNames xs base) a base)
    (keeps : Keeps base s.env) (tables : KeepsTables base s.env) :
    ∃ ex : s.Extension (.family b :: prior) Δ, FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs base) b := by
  rcases StructuralPrelude.structureCasesAt check hist suffix step plain with ⟨m,one,key,matched⟩ | fallback
  · rcases List.mem_append.mp key with key | extraKey
    · simp only [allKeys,List.mem_append,List.map_cons,List.mem_cons] at key
      rcases key with ((structural | arithmetic) | andKey | singleton) | indexedKey
      · obtain ⟨pin,_,eq⟩ := List.mem_map.mp structural
        exact StructuralShape.replayAt (fun k ci hit => copy _ _ (keepsStructural.1 k ci hit))
          (fun k hit => (copyTables _ (Option.isSome_iff_exists.mpr
            (let ⟨ci,loc⟩ := Option.isSome_iff_exists.mp hit; ⟨ci,keepsStructural.1 _ _ loc⟩))).trans
            (keepsStructural.2 _ hit))
          hist suffix s priorAdmits fresh new step plain one eq.symm matched keeps tables
      · obtain ⟨pin,mem,eq⟩ := List.mem_map.mp arithmetic
        have off : pin ≠ .hpow := by rintro rfl; simp [classPins] at mem
        exact replayArithmeticClass ((classReads pin off).extend copy copyTables) hist suffix s priorAdmits fresh new step
          plain one eq.symm matched keeps tables
      · exact extra suffix priorAdmits fresh new step plain one (.inl andKey) matched s keeps tables
      · obtain ⟨pin,hp,eq⟩ := List.mem_map.mp singleton
        exact CertificateSingleton.replayAt hp copy copyTables hist suffix s priorAdmits fresh new step
          one eq.symm matched keeps tables
      · exact indexedReplay copy vacant hist a prior Γ Δ b m suffix priorAdmits fresh new step
          plain one indexedKey matched s keeps tables
    · exact extra suffix priorAdmits fresh new step plain one (.inr extraKey) matched s keeps tables
  · exact finishStage s (ordinaryStageAt hist suffix s priorAdmits fresh step plain fallback)

end VLean.TermAdmission.CertificatePrelude
