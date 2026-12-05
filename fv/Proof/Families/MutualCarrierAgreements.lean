import Proof.Families.MutualCarrierStage
import Proof.Families.CarrierAgreements
import Proof.Families.StageAgreements

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- The stored former and constructor records supply every type fact
at the mutual carrier stage. -/
theorem MutualFamily.carrierAgreements {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) {E F : ConLeche.Env}
    (prior : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (keep : ∀ k ci, E.find? k = some ci → F.find? k = some ci)
    (tables : ∀ k, (E.find? k).isSome = true → F.findTable? k = E.findTable? k)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (formers : ∀ i : Fin b.members.length, F.find? (n.constant b.members[i].former.index) = some
      (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) i b.recursive)))
    (ctors : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      F.find? (n.constant b.members[i].ctors[j].index) = some
        (.ctorInfo (b.members[i].ctors[j].translate n (familyFormals b.numUniverses))
          b.numParams b.members[i].ctors[j].numFields (n.constant b.members[i].former.index))) :
    CoreSoundness.Agreements Γ.1 Γ.2 n F ∧
    (let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n F) ∧
    (let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n F) := by
  have ag := earlierAgreements prior owners keep tables
  have typed (es : List Entry) (sub : ∀ e ∈ es, e ∈ b.formers ++ b.constructors) :
      let G := withTypes Γ b roles es; CoreSoundness.Agreements G.1 G.2 n F := by
    have freshIndex (e) (he : e ∈ b.entries) : Admission.Fresh Γ e.constant.index := by
      intro u t q pub
      obtain ⟨_,hit,_⟩ := prior.environment.typeLookup _ _ _ _ pub
      rw [fresh e he] at hit; contradiction
    apply stagedAgreements ag owners (fun e h => List.mem_append_left _ (sub e h)) freshIndex ordinary
    intro e he
    rcases List.mem_append.mp (sub e he) with fe | ce
    · obtain ⟨⟨member,i⟩,hm,rfl⟩ := List.mem_map.mp fe
      obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
      exact ⟨_,formers ⟨i,hi⟩,
        by simp [ConLeche.ConstantInfo.toConstantVal,Constant.translate,familyFormals],familyFormalsDistinct _,rfl⟩
    · obtain ⟨⟨member,i⟩,hm,hc⟩ := List.mem_flatMap.mp ce
      obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
      obtain ⟨⟨c,j⟩,hj,rfl⟩ := List.mem_map.mp hc
      obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hj)
      exact ⟨_,ctors ⟨i,hi⟩ ⟨j,bound⟩,
        by simp [ConLeche.ConstantInfo.toConstantVal,Constant.translate,familyFormals],familyFormalsDistinct _,rfl⟩
  exact ⟨ag,typed _ (fun _ h => List.mem_append_left _ h),typed _ (fun _ => id)⟩

end VLean.Core.Families
