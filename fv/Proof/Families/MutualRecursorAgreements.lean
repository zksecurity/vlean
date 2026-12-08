import Proof.Families.MutualInstallationFacts
import Proof.Families.MutualComparands
import Proof.Families.MutualPublicationOrigins
import Proof.Families.RecursorAgreement

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- The constructors of one member have distinct indices. -/
theorem Block.memberCtorIndicesDistinct (b : Block) (indexNames : (b.entries.map (·.constant.index)).Nodup)
    {m : Member} (hm : m ∈ b.members) : (m.ctors.map (·.index)).Nodup := by
  obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem hm
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt same
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at same
  have ei := b.constructorEntryAt ⟨t,ht⟩ ⟨i,hi⟩
  have ej := b.constructorEntryAt ⟨t,ht⟩ ⟨j,hj⟩
  have eq := nodupMapInj indexNames ei ej same
  have := congrArg Entry.position eq
  simp at this
  omega

/-- The stored rules of a member's recursor select each constructor's own rule first. -/
theorem memberFirstRule {b : Block} {m : Member} (n : Names) (inj : Function.Injective n.constant)
    (distinct : (m.ctors.map (·.index)).Nodup) {d : Constructor} (mem : d ∈ m.ctors) :
    (m.ctors.map (blockRule b n)).find? (fun v => v.ctor == n.constant d.index) = some (blockRule b n d) := by
  apply Modular.find?_of_mem_nodupKey ConLeche.RecRule.ctor _ (List.mem_map_of_mem (f := blockRule b n) mem)
  have nd : ((m.ctors.map (·.index)).map n.constant).Nodup :=
    List.Pairwise.map n.constant (fun _ _ ne eq => ne (inj eq)) distinct
  simpa only [List.map_map,Function.comp_def,blockRule] using nd

/-- Every recursor fact of a published mutual block is read from the
installed records: each member's recursor, its constructors and its
former, with the comparands of its own major. -/
theorem MutualInstallation.recursorAgreements {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E F : ConLeche.Env} (inst : MutualInstallation family n E F) (s : MutualSource Γ b)
    (inj : Function.Injective n.constant) (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (prior : let A := withTypes Γ b roles b.entries; CoreSoundness.Agreements A.1 A.2 n F) :
    let A := published roles Γ b
    RecursorAgreement A.1 A.2 n F ∧ RecursorDomainAgreement A.1 A.2 n F ∧ RecursorKAgreement A.1 A.2 n F := by
  intro A
  have recAt {a : Member} (ha : a ∈ b.members) :
      F.find? (n.constant a.recursor.index) = some (recursiveRecursorInfo b a n) := by
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem ha
    exact inst.recursors ⟨t,ht⟩
  have formerAt {a : Member} (ha : a ∈ b.members) : ∃ cv caps,
      F.find? (n.constant a.former.index) = some (.indInfo cv caps) := by
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem ha
    exact ⟨_,_,inst.formers ⟨t,ht⟩⟩
  have ct {a : Member} (ha : a ∈ b.members) {j : Nat} {d : Constructor} (hj : a.ctors[j]? = some d) :
      F.find? (n.constant d.index) = some (.ctorInfo (d.translate n (familyFormals b.numUniverses))
        b.numParams d.numFields (n.constant a.former.index)) := by
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem ha
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    exact inst.ctors ⟨t,ht⟩ ⟨j,bound⟩
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_⟩,?_⟩
  · intro r p i q role data
    by_cases old : HasType Γ r
    · exact prior.recursor.recLookup r p i q role (s.recData.previous old data)
    · obtain ⟨a,ha,rfl,rfl,rfl⟩ := s.recData.current old data
      exact ⟨_,_,_,recAt ha⟩
  · intro k c j p f q role link data
    by_cases old : HasType Γ k
    · exact prior.recursor.ctorLookup k c j p f q role (s.link.1.previous old link) (s.ctor.previous old data)
    · obtain ⟨_,_,_,_,_,rfl,_⟩ := s.ctor.current old data
      obtain ⟨a,ha,d,hd,rfl,rfl⟩ := s.link.1.current old link
      exact ⟨_,_,ct ha hd⟩
  · intro k c j link
    by_cases old : HasType Γ k
    · exact prior.recursor.familyLookup k c j (s.link.1.previous old link)
    · obtain ⟨a,ha,_,_,rfl,_⟩ := s.link.1.current old link
      exact formerAt ha
  · intro r j f k rhs cv mi rp ik rs item hit
    by_cases old : HasType Γ r
    · have h := s.item.previous old item
      obtain ⟨rl,first,nf,body,levels⟩ := prior.recursor.itemLookup _ _ _ _ _ _ _ _ _ _ h hit
      exact ⟨rl,first,nf,body,fun c ord cc np nf cvT caps link =>
        levels c ord cc np nf cvT caps (s.link.1.previous (s.owners.recItem _ _ _ _ _ h).2 link)⟩
    · obtain ⟨a,ha,d,hd,rfl,rfl,rfl,rfl⟩ := s.item.current old item
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj (Option.some.inj (hit.symm.trans (recAt ha)))
      refine ⟨_,memberFirstRule n inj (b.memberCtorIndicesDistinct indexNames ha) (List.mem_of_getElem? hd),
        rfl,rfl,?_⟩
      intro c ord cc np nf cvT caps _ ctor former us args
      obtain ⟨rfl,rfl,rfl,parent⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (ctor.symm.trans (ct ha hd)))
      obtain rfl := inj parent
      obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem ha
      obtain ⟨rfl,rfl⟩ := ConLeche.ConstantInfo.indInfo.inj (Option.some.inj (former.symm.trans (inst.formers ⟨t,ht⟩)))
      rw [ConLeche.recFireComparands_fst_length]; rfl
  · intro r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl rec item link data hr hc fired
    by_cases old : HasType Γ r
    · have it := s.item.previous old item
      have hk := (s.owners.recItem _ _ _ _ _ it).2
      exact prior.recursorDomain.domain r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl
        (s.recData.previous old rec) it (s.link.1.previous hk link) (s.ctor.previous hk data) hr hc fired
    · obtain ⟨a,ha,d,hd,rfl,rfl,rfl,rfl⟩ := s.item.current old item
      obtain ⟨_,_,_,rfl,_⟩ := s.recData.current old rec
      obtain ⟨rfl,sizes,_,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj (Option.some.inj (hr.symm.trans (recAt ha)))
      obtain ⟨rfl,rfl,rfl,parent⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (hc.symm.trans (ct ha hd)))
      obtain rfl := inj parent
      obtain rfl := Option.some.inj (fired.symm.trans
        (memberFirstRule n inj (b.memberCtorIndicesDistinct indexNames ha) (List.mem_of_getElem? hd)))
      intro us args major dom body lvls _ len bound res head
      obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem ha
      obtain ⟨vs,former,equation⟩ := family.comparands ⟨t,ht⟩ n d major (len.trans sizes) bound res
      rw [head] at former
      exact (ConLeche.Expr.const.inj former).2 ▸ equation
  · intro r p i q np rec flag cv ik rs hit
    by_cases old : HasType Γ r
    · exact prior.recursorK r p i q np (s.recData.previous old rec) (s.kFlag.previous old flag) cv ik rs hit
    · obtain ⟨a,ha,rfl,k,_⟩ := s.kFlag.current old flag
      obtain ⟨_,_,_,rfl,_⟩ := ConLeche.ConstantInfo.recInfo.inj (Option.some.inj (hit.symm.trans (recAt ha)))
      exact k

end VLean.Core.Families
