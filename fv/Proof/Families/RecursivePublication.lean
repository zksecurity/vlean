import Proof.Families.RecursiveRecursorAgreements
import Proof.Families.RecursiveProjectionAgreements

set_option autoImplicit false
namespace VLean.Core.Families
open Admission CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- The stored recursive declarations and their structure table provide
all observations published by the general family rule. -/
theorem RecursiveInstallation.publicationAgreements {ann Γ b member roles} {o : RecursiveFrame roles ann Γ b member}
    {n : Names} {E F : ConLeche.Env} (inst : RecursiveInstallation o n E F)
    (source : SingleSource Γ b member) (family : RecursiveMember roles ann Γ b member)
    (inj : Function.Injective n.constant) (idx : SingleIndices member)
    (wf : ConLeche.EnvWF F) (tables : member.numIndices = 0 → HasStructureTable n F b member)
    (spineOf : ∀ j : Fin member.ctors.length,
      (((blkCtor (o.shape n) 0 j).1.type).stripPis
        ((o.shape n).nP + (blkCtor (o.shape n) 0 j).2)).isSome = true)
    (prior : let A := withTypes Γ b roles b.entries; Agreements A.1 A.2 n F) :
    let A := published roles Γ b
    Agreements A.1 A.2 n F := by
  obtain ⟨projection,bodies,eta⟩ := inst.projectionAgreements source wf family.recursive tables spineOf prior
  obtain ⟨recursor,domain,k⟩ := inst.recursorAgreements source family inj idx prior
  have environment : EnvironmentAgreement (published roles Γ b).1 n F :=
    ⟨prior.environment.primitiveLookup,prior.environment.boolCtorLookup,prior.environment.natCtorLookup,
      prior.environment.stringLookup,prior.environment.stringHead,prior.environment.natLookup,
      prior.environment.typeLookup,prior.environment.definitionLookup⟩
  have qLift : QuotientLiftAgreement (published roles Γ b).1 n :=
    ⟨prior.quotientLift.liftLookup,prior.quotientLift.mkLookup⟩
  have qInd : QuotientIndAgreement (published roles Γ b).1 n := ⟨prior.quotientInd.indLookup⟩
  exact ⟨environment,projection,bodies,eta,recursor,domain,k,qLift,qInd⟩

/-- A fresh index after recursive publication was already fresh in the
prefix and its environment lookup is unchanged. -/
theorem RecursiveInstallation.unpublished {ann Γ b member roles} {o : RecursiveFrame roles ann Γ b member}
    {n : Names} {E F : ConLeche.Env} (inst : RecursiveInstallation o n E F)
    (one : b.members = [member]) (inj : Function.Injective n.constant)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none) :
    (∀ k ci, E.find? k = some ci → F.find? k = some ci) ∧
      ∀ i, Fresh (published roles Γ b) i → Fresh Γ i ∧ F.find? (n.constant i) = E.find? (n.constant i) := by
  let records := (recursiveRecursorInfo b member n :: (o.ctorRecords n).reverse) ++ [o.formerInfo n]
  have extension : F.consts = records ++ E.consts := by
    simpa only [records,List.append_assoc,List.singleton_append] using inst.records
  have recordOwner (ci) (mem : ci ∈ records) : ∃ e ∈ b.entries, ci.name = n.constant e.constant.index := by
    rcases List.mem_append.mp mem with h | h
    · rcases List.mem_cons.mp h with rfl | ctor
      · exact ⟨_,recEntry one,rfl⟩
      · have atName := List.mem_map_of_mem (f := ConLeche.ConstantInfo.name) (List.mem_reverse.mp ctor)
        rw [o.ctorRecordNames n] at atName
        obtain ⟨c,hc,eq⟩ := List.mem_map.mp atName
        obtain ⟨j,atC⟩ := List.mem_iff_getElem?.mp hc
        exact ⟨_,List.mem_append_left _ (List.mem_append_right _ (ctorEntryAt one atC)),eq.symm⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨_,formerEntry one,rfl⟩
  exact publishedLookups (Γ := Γ) (roles := roles) inj extension recordOwner (fun ci mem => by
    obtain ⟨e,he,eq⟩ := recordOwner ci mem
    exact eq ▸ fresh e he)

end VLean.Core.Families
