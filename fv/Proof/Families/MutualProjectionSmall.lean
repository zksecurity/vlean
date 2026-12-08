import Proof.Families.MutualBranchCandidate
import Proof.Families.MutualCandidateRead

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Every checked constructor of every member bounds its canonical fields at
every sized candidate of any index sorts and any universe assignment, once
the block's sort is not always zero. -/
theorem MutualFamily.candidateFieldsSmall {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (n : Names) (injective : Function.Injective n.constant)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false)
    (off : OffBase E m.M) (cover : LfpCover m []) (isorts : List (List ConLeche.Level)) :
    let d := BlockData.ofRun m.M (family.shape n) isorts
    (∃ η, d.w η ≠ 0) → ∀ φ ps, FitsS (d.params φ) ps → ∀ X,
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
      ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
        TeleIn (d.w φ) (d.fields φ i j ps (d.toLfp.holes φ ps X)) := by
  intro d positive φ ps fit X sized i j
  obtain ⟨branch⟩ := family.branchReadout n injective ctorClosed i j
  obtain ⟨reading⟩ := branch.candidate fixed closed ctorClosed injective isorts m ag owners scope fresh
    freshIndices noRole indexNames ordinary off cover φ ps X fit sized
  exact reading.smallFields injective (b.formerIndicesDistinct indexNames) family.paramsCount
    (translatedNoFvar _ (ctorClosed _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)).1)
    fit.length_eq j (List.getElem?_eq_getElem j.isLt) positive

/-- The Prop bound of the projection guard at the carrier of the recorded
mutual fixed point, for every member and constructor. -/
theorem MutualFamily.carrierFieldsSmall {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (n : Names) (injective : Function.Injective n.constant)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false)
    (off : OffBase E m.M) (cover : LfpCover m []) (isorts : List (List ConLeche.Level)) :
    let d := BlockData.ofRun m.M (family.shape n) isorts
    (∃ η, d.w η ≠ 0) → ∀ φ ps, FitsS (d.params φ) ps → d.w φ = 0 →
      ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
        TeleIn 0 (d.fields φ i j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps))) := by
  intro d positive φ ps fits zero i j
  have bound := family.candidateFieldsSmall fixed closed ctorClosed m n injective ag owners scope fresh
    freshIndices noRole indexNames ordinary off cover isorts positive φ ps fits (d.toLfp.carrier φ ps)
    (ConLeche.SetTheory.lfpTuple_mem _ _ _ _) i j
  rwa [zero] at bound

end VLean.Core.Families
