import Proof.Families.MutualPublicationOrigins
import Proof.Families.MutualInstallationFacts
import Proof.Families.MutualCarrierStage
import Proof.Families.RecursiveProjectionAgreements

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

private theorem mutualProjProviders {Γ b roles} (s : MutualSource Γ b)
    (indexNames : (b.entries.map (·.constant.index)).Nodup) {n : Names} {F : ConLeche.Env}
    (tables : ∀ member ∈ b.members, member.numIndices = 0 → HasStructureTable n F b member)
    {c k p f q flag} (ind : (published roles Γ b).2.indData c p 0 1 flag)
    (link : (published roles Γ b).2.ctorOf k c 0) (ctor : (published roles Γ b).2.ctorData k p f q)
    (fresh : ¬ HasType Γ c) :
    ∃ a ∈ b.members, ∃ d t, a.ctors = [d] ∧ c = a.former.index ∧ k = d.index ∧ p = b.numParams ∧
      f = d.numFields ∧ flag = b.recursive.toNat ∧ a.numIndices = 0 ∧
      F.findTable? (n.constant c) = some t ∧ t.structName = n.constant c ∧ t.ctor = n.constant k ∧
      t.numParams = p ∧ t.numFields = f ∧ t.levelParams = familyFormals b.numUniverses ∧
      ConLeche.structProjBodies t.structName t.numParams t.numFields
        (d.translate n (familyFormals b.numUniverses)).type = some t.bodies := by
  obtain ⟨a,ha,rfl,rfl,zero,one,rflag⟩ := s.ind.current fresh ind
  obtain ⟨d,list⟩ := List.length_eq_one_iff.mp one.symm
  obtain ⟨a',ha',v,hv,ceq,rfl⟩ := s.link.2.current fresh link
  obtain rfl := b.formerUnique indexNames ha ha' ceq
  have same : v = d := by simpa [list] using hv.symm
  subst v
  have dIn : d ∈ a.ctors := by simp [list]
  obtain ⟨a'',ha'',v,hv,keq,_,nf⟩ := s.ctor.current (s.freshCtor ha dIn) ctor
  obtain ⟨_,rfl⟩ := b.ctorUnique indexNames ha dIn ha'' hv keq
  subst f
  obtain ⟨t,found,parent,ctorName,params,fields,levels,bs⟩ := tables a ha zero.symm d list
  exact ⟨a,ha,d,t,list,rfl,keq,rfl,rfl,rflag,zero.symm,found,parent,ctorName,params,fields,levels,bs⟩

/-- The stored mutual declarations and the structure tables of their
index-free single-constructor members provide the published projection,
projection-body and structure-eta observations. -/
theorem MutualInstallation.projectionAgreements {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E F : ConLeche.Env} (inst : MutualInstallation family n E F) (s : MutualSource Γ b)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (wf : ConLeche.EnvWF F)
    (tables : ∀ member ∈ b.members, member.numIndices = 0 → HasStructureTable n F b member)
    (spineOf : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      (((blkCtor (family.shape n) i j).1.type).stripPis
        ((family.shape n).nP + (blkCtor (family.shape n) i j).2)).isSome = true)
    (prior : let A := withTypes Γ b roles b.entries; CoreSoundness.Agreements A.1 A.2 n F) :
    let A := published roles Γ b
    ProjectionAgreement A.2.toDeclarations n F ∧ ProjectionBodiesAgree A.2.toDeclarations n F ∧
      StructureAgreement A.2.toDeclarations n F := by
  intro A
  refine ⟨⟨?_⟩,?_,⟨?_⟩⟩
  · intro c k p f q flag ind link ctor
    by_cases old : HasType Γ c
    · have l := s.link.2.previous old link
      exact prior.projection.tableLookup c k p f q flag (s.ind.previous old ind) l
        (s.ctor.previous (s.owners.ctorOf _ _ _ l).1 ctor)
    · obtain ⟨a,ha,d,t,list,rfl,rfl,rfl,rfl,_,_,hit,_,ctorName,np,nf,lps,_⟩ :=
        mutualProjProviders s indexNames tables ind link ctor old
      refine ⟨t,hit,ctorName,np,nf,?_⟩
      change t.levelParams.length = (published roles Γ b).2.universeCount a.former.index
      rw [b.formerUniverses indexNames roles Γ ha,lps]
      simp [familyFormals]
  · intro c k p f q flag link ind ctor t cv np nf T hit ct i hi us ps x len size cx cp a body res
    by_cases old : HasType Γ c
    · have l := s.link.2.previous old link
      exact prior.projectionBodies c k p f q flag l (s.ind.previous old ind)
        (s.ctor.previous (s.owners.ctorOf _ _ _ l).1 ctor) t cv np nf T hit ct i hi us ps x len size cx cp a body res
    · obtain ⟨member,hm,d,table,list,rfl,rfl,rfl,rfl,_,_,tableHit,parent,_,npT,nfT,levels,bodies⟩ :=
        mutualProjProviders s indexNames tables ind link ctor old
      obtain rfl := Option.some.inj (hit.symm.trans tableHit)
      obtain ⟨r,hr,rfl⟩ := List.getElem_of_mem hm
      let mi : Fin b.members.length := ⟨r,hr⟩
      let j : Fin b.members[mi].ctors.length := ⟨0,by simp [mi,list]⟩
      have atFin : b.members[mi].ctors[j] = d := by simp [mi,j,list]
      have stored := inst.ctors mi j
      rw [atFin] at stored
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (ct.symm.trans stored))
      have raw := spineOf mi j
      rw [family.shape_ctor n hr j.isLt] at raw
      have bound := (wf.consts _ (ConLeche.Env.find?_mem stored)).2.2.2.1
      apply storedField bodies _ bound (nfT ▸ hi) us ps x (size.trans npT.symm) cx cp
      · rw [levels,parent]; exact res
      · rw [npT,nfT]
        have atNat : b.members[r].ctors[j.val] = d := atFin
        rw [atNat] at raw
        exact raw
  · intro c p ind cv caps found
    by_cases old : HasType Γ c
    · exact prior.structureEta.etaFlag c p (s.ind.previous old ind) cv caps found
    · obtain ⟨a,ha,rfl,_,zero,one,flag⟩ := s.ind.current old ind
      obtain ⟨r,hr,rfl⟩ := List.getElem_of_mem ha
      have stored := inst.formers ⟨r,hr⟩
      simp only [Fin.getElem_fin] at stored
      obtain ⟨rfl,rfl⟩ := ConLeche.ConstantInfo.indInfo.inj (Option.some.inj (found.symm.trans stored))
      have eta := mutualBlock_eta b n (family.normalized n) (family.shape n).resSort ⟨r,hr⟩
      change (ConLeche.blockCapsAt (family.shape n) r b.recursive).eta = _ at eta
      rw [eta]
      have notRec : b.recursive = false := by
        cases h : b.recursive
        · rfl
        · rw [h] at flag; exact absurd flag (by decide)
      unfold Member.eta
      simp only [Fin.getElem_fin]
      rw [← zero,← one,notRec]
      rfl

end VLean.Core.Families
