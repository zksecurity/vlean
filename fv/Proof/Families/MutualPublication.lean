import Proof.Families.MutualProjectionAgreements
import Proof.Families.MutualRecursorAgreements
import Proof.Families.HistoryLookups

set_option autoImplicit false
namespace VLean.Core.Families
open Admission CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- The stored mutual declarations and their structure tables provide all
observations published by the general family rule. -/
theorem MutualInstallation.publicationAgreements {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E F : ConLeche.Env} (inst : MutualInstallation family n E F) (s : MutualSource Γ b)
    (inj : Function.Injective n.constant) (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (wf : ConLeche.EnvWF F)
    (tables : ∀ member ∈ b.members, member.numIndices = 0 → HasStructureTable n F b member)
    (spineOf : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      (((blkCtor (family.shape n) i j).1.type).stripPis
        ((family.shape n).nP + (blkCtor (family.shape n) i j).2)).isSome = true)
    (prior : let A := withTypes Γ b roles b.entries; Agreements A.1 A.2 n F) :
    let A := published roles Γ b
    Agreements A.1 A.2 n F := by
  obtain ⟨projection,bodies,eta⟩ := inst.projectionAgreements s indexNames wf tables spineOf prior
  obtain ⟨recursor,domain,k⟩ := inst.recursorAgreements s inj indexNames prior
  have environment : EnvironmentAgreement (published roles Γ b).1 n F :=
    ⟨prior.environment.primitiveLookup,prior.environment.boolCtorLookup,prior.environment.natCtorLookup,
      prior.environment.stringLookup,prior.environment.stringHead,prior.environment.natLookup,
      prior.environment.typeLookup,prior.environment.definitionLookup⟩
  have qLift : QuotientLiftAgreement (published roles Γ b).1 n :=
    ⟨prior.quotientLift.liftLookup,prior.quotientLift.mkLookup⟩
  have qInd : QuotientIndAgreement (published roles Γ b).1 n := ⟨prior.quotientInd.indLookup⟩
  exact ⟨environment,projection,bodies,eta,recursor,domain,k,qLift,qInd⟩

/-- Every record installed for a mutual family is named by an entry of
the block. -/
theorem MutualFamily.recordOwners {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) (n : Names) :
    ∀ ci ∈ (mutualRecursorInfos b n).reverse ++ (family.ctorRecords n).reverse ++ (family.formerRecords n).reverse,
      ∃ e ∈ b.entries, ci.name = n.constant e.constant.index := by
  intro ci mem
  simp only [List.mem_append,List.mem_reverse] at mem
  rcases mem with (rec | ctor) | former
  · obtain ⟨member,hm,rfl⟩ := List.mem_map.mp rec
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hm
    exact ⟨_,by simpa only [Fin.getElem_fin] using b.recursorEntryAt ⟨i,hi⟩,rfl⟩
  · obtain ⟨⟨⟨c,hc⟩,⟨j,hj⟩⟩,_,rfl⟩ := List.mem_map.mp ctor
    have hcb : c < b.members.length := by rwa [family.shape_k] at hc
    have hjb : j < b.members[c].ctors.length := family.shape_ctorCount n hcb ▸ hj
    refine ⟨_,by simpa only [Fin.getElem_fin] using b.constructorEntryAt ⟨c,hcb⟩ ⟨j,hjb⟩,?_⟩
    change (blkCtor (family.shape n) c j).1.name = _
    rw [family.shape_ctor n hcb hjb]
    rfl
  · obtain ⟨⟨cv,i⟩,hm,rfl⟩ := List.mem_map.mp former
    obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    have hib : i < b.members.length := by simpa [mutualDeclared] using hi
    refine ⟨_,by simpa only [Fin.getElem_fin] using b.formerEntryAt ⟨i,hib⟩,?_⟩
    change cv.name = _
    rw [← eq]
    simp [mutualDeclared,Constant.translate]

/-- A fresh index after mutual publication was already fresh in the
prefix, and its environment lookup is unchanged. -/
theorem MutualInstallation.unpublished {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E F : ConLeche.Env} (inst : MutualInstallation family n E F)
    (inj : Function.Injective n.constant)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none) :
    (∀ k ci, E.find? k = some ci → F.find? k = some ci) ∧
      ∀ i, Fresh (published roles Γ b) i → Fresh Γ i ∧ F.find? (n.constant i) = E.find? (n.constant i) := by
  have extension : F.consts = ((mutualRecursorInfos b n).reverse ++ (family.ctorRecords n).reverse ++
      (family.formerRecords n).reverse) ++ E.consts := by
    simpa only [List.append_assoc] using inst.records
  have owners := family.recordOwners n
  exact publishedLookups (Γ := Γ) (roles := roles) inj extension owners (fun ci mem => by
    obtain ⟨e,he,eq⟩ := owners ci mem
    exact eq ▸ fresh e he)

end VLean.Core.Families
