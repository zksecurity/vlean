import Proof.Families.PlainInstallation
import Proof.Families.PublicationOrigins

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

private theorem projProviders {ann Γ b m roles} {o : FormerOpening ann Γ b m}
    (s : SingleSource Γ b m) {n : Names} {E F : ConLeche.Env} (inst : PlainInstallation o n E F)
    {c k p f q flag} (ind : (published roles Γ b).2.indData c p 0 1 flag)
    (link : (published roles Γ b).2.ctorOf k c 0) (ctor : (published roles Γ b).2.ctorData k p f q)
    (fresh : ¬ HasType Γ c) :
    ∃ d t, m.ctors = [d] ∧ c = m.former.index ∧ k = d.index ∧ p = b.numParams ∧ f = d.numFields ∧
      F.findTable? (n.constant c) = some t ∧ t.structName = n.constant c ∧ t.ctor = n.constant k ∧
      t.numParams = p ∧ t.numFields = f ∧ t.levelParams = familyFormals b.numUniverses ∧
      ConLeche.structProjBodies t.structName t.numParams t.numFields
        (d.translate n (familyFormals b.numUniverses)).type = some t.bodies := by
  obtain ⟨rfl,rfl,_,one,_⟩ := s.ind.current fresh ind
  obtain ⟨d,list⟩ := List.length_eq_one_iff.mp one.symm
  obtain ⟨v,hv,_,rfl⟩ := s.link.2.current fresh link
  have same : v = d := by simpa [list] using hv.symm
  subst v
  obtain ⟨v,hv,_,_,nf⟩ := s.ctor.current (s.freshCtor (by simp [list])) ctor
  have same : v = d := List.mem_singleton.mp (list ▸ hv)
  subst v
  subst f
  obtain ⟨t,found,parent,ctorName,params,fields,levels,bs⟩ := inst.projections d list
  exact ⟨d,t,list,rfl,rfl,rfl,rfl,found,parent,ctorName,params,fields,levels,bs⟩

theorem PlainInstallation.projectionAgreementsFromStored {ann Γ b m roles} {o : FormerOpening ann Γ b m}
    {n : Names} {E F : ConLeche.Env} (inst : PlainInstallation o n E F) (s : SingleSource Γ b m)
    (wf : ConLeche.EnvWF F) (indexFree : m.numIndices = 0)
    (spineOf : ∀ j : Fin m.ctors.length,
      (((blkCtor (o.blockShape n) 0 j).1.type).stripPis
        ((o.blockShape n).nP + (blkCtor (o.blockShape n) 0 j).2)).isSome = true)
    (prior : let A := withTypes Γ b roles b.entries; CoreSoundness.Agreements A.1 A.2 n F) :
    let A := published roles Γ b
    ProjectionAgreement A.2.toDeclarations n F ∧ ProjectionBodiesAgree A.2.toDeclarations n F ∧ StructureAgreement A.2.toDeclarations n F := by
  intro A
  refine ⟨⟨?_⟩,?_,⟨?_⟩⟩
  · intro c k p f q flag ind link ctor
    by_cases old : HasType Γ c
    · have l := s.link.2.previous old link
      exact prior.projection.tableLookup c k p f q flag (s.ind.previous old ind) l
        (s.ctor.previous (s.owners.ctorOf _ _ _ l).1 ctor)
    · obtain ⟨d,t,list,rfl,rfl,rfl,rfl,hit,_,ctorName,np,nf,lps,_⟩ := projProviders s inst ind link ctor old
      refine ⟨t,hit,ctorName,np,nf,?_⟩
      simp [A,published,withTypes,entriesSingle s.one,memberEntries,lps,familyFormals]
  · intro c k p f q flag link ind ctor t cv np nf T hit ct i hi us ps x len size cx cp a body res
    by_cases old : HasType Γ c
    · have l := s.link.2.previous old link
      exact prior.projectionBodies c k p f q flag l (s.ind.previous old ind)
        (s.ctor.previous (s.owners.ctorOf _ _ _ l).1 ctor) t cv np nf T hit ct i hi us ps x len size cx cp a body res
    · obtain ⟨d,table,list,rfl,rfl,rfl,rfl,tableHit,parent,_,npT,nfT,levels,bodies⟩ :=
        projProviders s inst ind link ctor old
      obtain rfl := Option.some.inj (hit.symm.trans tableHit)
      let j : Fin m.ctors.length := ⟨0,by simp [list]⟩
      have atD : m.ctors[j.val] = d := by simp [list,j]
      have stored := inst.constructor j
      have atFin : m.ctors[j] = d := atD
      rw [atFin] at stored
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (ct.symm.trans stored))
      have raw := spineOf j
      rw [o.ctorAt n j j.isLt] at raw
      have bound := (wf.consts _ (ConLeche.Env.find?_mem stored)).2.2.2.1
      apply storedField bodies _ bound (nfT ▸ hi) us ps x (size.trans npT.symm) cx cp
      · rw [levels,parent]; exact res
      · rw [npT,nfT]
        change ((d.translate n (familyFormals b.numUniverses)).type.stripPis (b.numParams + d.numFields)).isSome = true
        simpa only [Prod.fst,Prod.snd,atD,Option.isSome_some,FormerOpening.blockShape,singleBlock] using raw
  · intro c p ind cv caps found
    by_cases old : HasType Γ c
    · exact prior.structureEta.etaFlag c p (s.ind.previous old ind) cv caps found
    · obtain ⟨rfl,_,_,one,flag⟩ := s.ind.current old ind
      have nonrecursive : b.recursive = false := by
        cases h : b.recursive
        · rfl
        · rw [h] at flag
          contradiction
      rw [inst.former] at found
      obtain ⟨rfl,rfl⟩ := ConLeche.ConstantInfo.indInfo.inj (Option.some.inj found)
      rw [FormerOpening.blockShape,singleBlock_eta]
      simp [Member.eta,indexFree,one.symm,nonrecursive]

theorem PlainInstallation.projectionAgreementsFromSyntax {ann Γ b m roles} {o : FormerOpening ann Γ b m}
    {n : Names} {E F : ConLeche.Env} (inst : PlainInstallation o n E F) (s : SingleSource Γ b m)
    (wf : ConLeche.EnvWF F) (indexFree : m.numIndices = 0) (_nonrecursive : b.recursive = false)
    (syntaxOf : ∀ j : Fin m.ctors.length, Nonempty (ConstructorSyntax (o.blockShape n) 0 j))
    (prior : let A := withTypes Γ b roles b.entries; CoreSoundness.Agreements A.1 A.2 n F) :
    let A := published roles Γ b
    ProjectionAgreement A.2.toDeclarations n F ∧ ProjectionBodiesAgree A.2.toDeclarations n F ∧ StructureAgreement A.2.toDeclarations n F := by
  apply inst.projectionAgreementsFromStored s wf indexFree _ prior
  intro j
  obtain ⟨syn⟩ := syntaxOf j
  obtain ⟨_,strip⟩ := syn.storedResult
  rw [strip]; rfl

theorem PlainInstallation.projectionAgreements {ann Γ b m roles} {o : FormerOpening ann Γ b m}
    {n : Names} {E F : ConLeche.Env} (inst : PlainInstallation o n E F) (s : SingleSource Γ b m)
    (wf : ConLeche.EnvWF F) (family : PlainMember roles ann Γ b m) (inj : Function.Injective n.constant)
    (cc : ∀ c ∈ m.ctors, Closed b.numUniverses c.type)
    (prior : let A := withTypes Γ b roles b.entries; CoreSoundness.Agreements A.1 A.2 n F) :
    let A := published roles Γ b
    ProjectionAgreement A.2.toDeclarations n F ∧ ProjectionBodiesAgree A.2.toDeclarations n F ∧ StructureAgreement A.2.toDeclarations n F := by
  exact inst.projectionAgreementsFromSyntax s wf family.indexFree family.nonrecursive
    (fun j => family.constructorSyntax n inj
      (preparedFormer b n m.former.type o.params o.w) (preparedLevel b n o.w) cc j j.isLt) prior

end VLean.Core.Families
