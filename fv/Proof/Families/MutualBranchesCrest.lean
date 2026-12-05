import Proof.Families.MutualBranchCandidate
import Proof.Families.MutualCallCrest
import Proof.Families.RecursiveBranchesCrest

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- The selected recursive rows of every constructor of every member give
the call condition for induction on the recorded least fixed point. Each
call lands in the hole of its own target member. -/
theorem mutualBranchesCrest {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) (n : Names)
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      MutualBranchReadout family n i j)
    (injective : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (closed : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false)
    (M : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (front : List V)
    (readings : let d := BlockData.ofRun M (family.shape n) isorts
      ∀ ps, FitsS (d.params φ) ps → ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) X,
        InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
        Nonempty (MutualCandidateReading (branches i j).readout.toMutualOpening M (family.normalized n)
          (family.shape n).resSort isorts φ ps X)) :
    let d := BlockData.ofRun M (family.shape n) isorts
    GenCallCrest (TgtCls.single d.toLfp φ (fun xs => xs.take b.numParams) (fun c => c) (fun _ _ => True))
      b.members.length d.toLfp φ (fun xs => xs.take b.numParams) (mutualBranchCalls branches M φ) front := by
  intro d Y sized below c hc live t atIndex j fs fits q atCall
  let i : Fin b.members.length := ⟨c,hc⟩
  have memAt := mutualBlock_memberAt b n (family.normalized n) (family.shape n).resSort i
  change blkMem (family.shape n) c = _ at memAt
  have valid : j < b.members[i].ctors.length := by
    have bound := fits.1
    change j < (blkMem (family.shape n) c).ctors.length at bound
    simpa only [memAt,List.length_map] using bound
  let k : Fin b.members[i].ctors.length := ⟨j,valid⟩
  let branch := branches i k
  have listed : q ∈ branch.generated M φ (front.take b.numParams) fs := by
    have unfolded := mutualBranchCalls_at branches M φ front i k fs
    change q ∈ mutualBranchCalls branches M φ front i k fs at atCall
    rwa [unfolded] at atCall
  obtain ⟨info,memberIn,rfl⟩ := List.mem_map.mp listed
  have aligned := branch.aligned info memberIn
  have fieldValid : info.position < b.members[i].ctors[k].numFields := by
    rw [← branch.readout.fieldCount]
    exact (List.getElem?_eq_some_iff.mp aligned.1).1
  have params : FitsS (d.params φ) (front.take b.numParams) := live.2
  obtain ⟨reading⟩ := readings _ params i k Y sized
  have landing := info.lands branch.readout.toMutualOpening injective distinct family.paramsCount rfl
    branch.readout.annotationAt rfl aligned.2.2 aligned.2.1 fieldValid (closed i k)
    M (family.normalized n) (family.shape n).resSort isorts φ (front.take b.numParams) fs Y
    params.length_eq reading sized j (List.getElem?_eq_getElem valid) fits.2.1
  have target : info.targetIndex < b.members.length := (List.getElem?_eq_some_iff.mp info.memberAt).1
  have kD : d.k = b.members.length := mutualBlockData_k M b n (family.normalized n) (family.shape n).resSort isorts
  refine ⟨?_,⟨trivial,live.2⟩,?_,info.position,landing.2.1,landing.2.2⟩
  · rw [landing.1]; exact target
  · change info.targetIndex < d.k
    rw [kD]; exact target

/-- The mutual certificate supplies its own call-landing rows; they are
not extra assumptions of the admission rule. -/
theorem MutualFamily.callCrest {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) (n : Names)
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      MutualBranchReadout family n i j)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (injective : Function.Injective n.constant)
    (isorts : List (List ConLeche.Level)) {E : ConLeche.Env} (m : EnvModel V E)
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
    (off : OffBase E m.M) (cover : LfpCover m []) (φ : ConLeche.Name → Nat) (front : List V) :
    let d := BlockData.ofRun m.M (family.shape n) isorts
    GenCallCrest (TgtCls.single d.toLfp φ (fun xs => xs.take b.numParams) (fun c => c) (fun _ _ => True))
      b.members.length d.toLfp φ (fun xs => xs.take b.numParams) (mutualBranchCalls branches m.M φ) front := by
  apply mutualBranchesCrest family n branches injective (b.formerIndicesDistinct indexNames)
    (fun i j => translatedNoFvar _ (ctorClosed _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)).1)
  dsimp only
  intro ps fit i j X sized
  exact (branches i j).candidate fixed closed ctorClosed injective isorts m ag owners scope fresh
    freshIndices noRole indexNames ordinary off cover φ ps X fit sized

end VLean.Core.Families
