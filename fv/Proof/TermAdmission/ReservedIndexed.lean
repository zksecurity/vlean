import Proof.Families.IndexedAgreements
import Proof.TermAdmission.ReservedStages

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

abbrev MajorReplay (b : Block) (m : Member) (n : Names) : Prop :=
  ∀ c : Constructor, ∀ {us : List ConLeche.Level} {args : List ConLeche.Expr} (major : ConLeche.Expr),
    args.length = b.recPrefix+m.numIndices →
    (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
    ∀ {dom body : ConLeche.Expr},
    ConLeche.piResidual (((m.recursor.translate n b.recFormals).type).instantiateLevelParams
      b.recFormals us) args = some (.forallE dom body) →
    ∃ vs, dom.getAppFn = .const (n.constant m.former.index) vs ∧
      ConLeche.recFireComparands (blockRule b n c) b.numParams b.recFormals us (familyFormals b.numUniverses)
        (args ++ [major]) b.recPrefix = (vs,dom.getAppArgs.take b.numParams)

theorem SingleSource.replayRecursors {Γ b m roles} {n : Names} {F : ConLeche.Env} {caps : ConLeche.IndCaps}
    (formerInfo : F.find? (n.constant m.former.index) = some (.indInfo (m.former.translate n (familyFormals b.numUniverses)) caps))
    (ctors : ∀ j : Fin m.ctors.length, F.find? (n.constant m.ctors[j].index) = some (.ctorInfo
      (m.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams m.ctors[j].numFields
      (n.constant m.former.index)))
    (recInfo : F.find? (n.constant m.recursor.index) = some (indexedRecursorInfo b m n))
    (s : SingleSource Γ b m)
    (inj : Function.Injective n.constant) (idx : SingleIndices m)
    (comparands : MajorReplay b m n)
    (prior : let A := withTypes Γ b roles b.entries; CoreSoundness.Agreements A.1 A.2 n F) :
    let A := published roles Γ b
    RecursorAgreement A.1 A.2 n F ∧ RecursorDomainAgreement A.1 A.2 n F ∧ RecursorKAgreement A.1 A.2 n F := by
  intro A
  have ct {j : Nat} {d : Constructor} (hj : m.ctors[j]? = some d) :
      F.find? (n.constant d.index) = some (.ctorInfo (d.translate n (familyFormals b.numUniverses))
        b.numParams d.numFields (n.constant m.former.index)) := by
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    exact ctors ⟨j,bound⟩
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_⟩,?_⟩
  · intro r p i q role data
    by_cases old : HasType Γ r
    · exact prior.recursor.recLookup r p i q role (s.recData.previous old data)
    · obtain ⟨rfl,rfl,rfl⟩ := s.recData.current old data
      exact ⟨_,_,_,recInfo⟩
  · intro k c j p f q role link data
    by_cases old : HasType Γ k
    · exact prior.recursor.ctorLookup k c j p f q role (s.link.1.previous old link) (s.ctor.previous old data)
    · obtain ⟨d,hj,rfl,rfl⟩ := s.link.1.current old link
      obtain ⟨_,_,_,rfl,_⟩ := s.ctor.current old data
      exact ⟨_,_,ct hj⟩
  · intro k c j link
    by_cases old : HasType Γ k
    · exact prior.recursor.familyLookup k c j (s.link.1.previous old link)
    · obtain ⟨_,_,rfl,_⟩ := s.link.1.current old link
      exact ⟨_,_,formerInfo⟩
  · intro r j f k rhs cv mi rp ik rs item hit
    by_cases old : HasType Γ r
    · have h := s.item.previous old item
      obtain ⟨rl,first,nf,body,levels⟩ := prior.recursor.itemLookup _ _ _ _ _ _ _ _ _ _ h hit
      exact ⟨rl,first,nf,body,fun c ord cc np nf cvT caps link =>
        levels c ord cc np nf cvT caps (s.link.1.previous (s.owners.recItem _ _ _ _ _ h).2 link)⟩
    · obtain ⟨d,hd,rfl,rfl,rfl,rfl⟩ := s.item.current old item
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj (Option.some.inj (hit.symm.trans recInfo))
      refine ⟨_,firstRule n inj idx (List.mem_of_getElem? hd),rfl,rfl,?_⟩
      intro c ord cc np nf cvT caps link ctor former us args
      obtain ⟨_,_,rfl,_⟩ := s.link.1.current (s.freshCtor (List.mem_of_getElem? hd)) link
      obtain ⟨rfl,rfl,rfl,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (ctor.symm.trans (ct hd)))
      obtain ⟨rfl,rfl⟩ := ConLeche.ConstantInfo.indInfo.inj (Option.some.inj (former.symm.trans formerInfo))
      rw [ConLeche.recFireComparands_fst_length]; rfl
  · intro r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl rec item link data hr hc fired
    by_cases old : HasType Γ r
    · have it := s.item.previous old item
      have hk := (s.owners.recItem _ _ _ _ _ it).2
      exact prior.recursorDomain.domain r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl
        (s.recData.previous old rec) it (s.link.1.previous hk link) (s.ctor.previous hk data) hr hc fired
    · obtain ⟨d,hd,rfl,rfl,rfl,rfl⟩ := s.item.current old item
      have hk := s.freshCtor (List.mem_of_getElem? hd)
      obtain ⟨_,_,rfl,_⟩ := s.link.1.current hk link
      obtain ⟨_,rfl,rfl⟩ := s.recData.current old rec
      obtain ⟨rfl,_,_,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj (Option.some.inj (hr.symm.trans recInfo))
      obtain ⟨rfl,rfl,rfl,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (hc.symm.trans (ct hd)))
      obtain rfl := Option.some.inj (fired.symm.trans (firstRule n inj idx (List.mem_of_getElem? hd)))
      intro us args major dom body lvls _ len bound res head
      obtain ⟨vs,former,equation⟩ := comparands d major len bound res
      rw [head] at former
      exact (ConLeche.Expr.const.inj former).2 ▸ equation
  · intro r p i q np rec flag cv ik rs hit
    by_cases old : HasType Γ r
    · exact prior.recursorK r p i q np (s.recData.previous old rec) (s.kFlag.previous old flag) cv ik rs hit
    · obtain ⟨rfl,k,_⟩ := s.kFlag.current old flag
      obtain ⟨_,_,_,rfl,_⟩ := ConLeche.ConstantInfo.recInfo.inj (Option.some.inj (hit.symm.trans recInfo))
      exact k


/-- The selected block has no one-constructor, unindexed structure. -/
theorem SingleSource.replayProjections {Γ b m roles} (s : SingleSource Γ b m)
    {n : Names} {F : ConLeche.Env}
    (noStructure : 0 < m.numIndices ∨ m.ctors.length ≠ 1)
    (prior : let A := withTypes Γ b roles b.entries; CoreSoundness.Agreements A.1 A.2 n F) :
    let A := published roles Γ b
    ProjectionAgreement A.2.toDeclarations n F ∧ ProjectionBodiesAgree A.2.toDeclarations n F ∧
      StructureAgreement A.2.toDeclarations n F := by
  intro A
  have impossible {c p flag} (old : ¬ HasType Γ c) (h : A.2.indData c p 0 1 flag) : False := by
    obtain ⟨_,_,idx,ct,_⟩ := s.ind.current old h
    rcases noStructure with pos | diff
    · omega
    · exact diff ct.symm
  refine ⟨⟨?_⟩,?_,⟨?_⟩⟩
  · intro c k p f q flag ind link ctor
    by_cases old : HasType Γ c
    · have l := s.link.2.previous old link
      exact prior.projection.tableLookup c k p f q flag (s.ind.previous old ind) l
        (s.ctor.previous (s.owners.ctorOf _ _ _ l).1 ctor)
    · exact (impossible old ind).elim
  · intro c k p f q flag link ind ctor
    by_cases old : HasType Γ c
    · have l := s.link.2.previous old link
      exact prior.projectionBodies c k p f q flag l (s.ind.previous old ind)
        (s.ctor.previous (s.owners.ctorOf _ _ _ l).1 ctor)
    · exact (impossible old ind).elim
  · intro c p ind
    by_cases old : HasType Γ c
    · exact prior.structureEta.etaFlag c p (s.ind.previous old ind)
    · exact (impossible old ind).elim

end VLean.Core.Families
