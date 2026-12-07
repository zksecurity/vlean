import Proof.Families.RecursorRecord
import Proof.Families.CarrierStage
import Proof.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

theorem Block.recDistinct (b : Block) : b.recFormals.Nodup := by
  unfold recFormals
  split
  · apply List.nodup_cons.mpr
    refine ⟨?_,familyFormalsDistinct _⟩
    rintro h
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    exact nomatch eq
  · exact familyFormalsDistinct _

theorem singleEntries {b : Block} {member : Member} (one : b.members = [member]) {e : Entry}
    (mem : e ∈ b.entries) :
    e = ⟨member.former,.former 0,b.numUniverses⟩ ∨
    (∃ j : Fin member.ctors.length, e = ⟨member.ctors[j].toConstant,.ctor 0 j,b.numUniverses⟩) ∨
    e = ⟨member.recursor,.recursor 0,b.numUniverses+b.large.toNat⟩ := by
  rcases List.mem_append.mp mem with earlier | rec
  · rcases List.mem_append.mp earlier with former | ctor
    · exact Or.inl (by simpa [Block.formers,one,List.zipIdx] using former)
    · apply Or.inr ∘ Or.inl
      have es : b.constructors = member.ctors.zipIdx.map (fun (c,i) => (⟨c.toConstant,.ctor 0 i,b.numUniverses⟩ : Entry)) := by
        simp [Block.constructors,one,List.zipIdx]
      rw [es] at ctor
      obtain ⟨⟨c,i⟩,atC,rfl⟩ := List.mem_map.mp ctor
      have h := List.mk_mem_zipIdx_iff_getElem?.mp atC
      obtain ⟨bound,same⟩ := List.getElem?_eq_some_iff.mp h
      exact ⟨⟨i,bound⟩,by simp [same]⟩
  · exact Or.inr <| Or.inr (by simpa [Block.recursors,one,List.zipIdx] using rec)

/-- The three record lookups produced by the installer identify every entry
of the admitted block, with its published constructor order and recursor RHSs. -/
theorem FormerOpening.stores {ann Γ b member} (o : FormerOpening ann Γ b member)
    (one : b.members = [member]) (indexFree : member.numIndices = 0) (n : Names) {E : ConLeche.Env}
    (former : E.find? (n.constant member.former.index) = some (formerInfo o n))
    (constructor : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (recFound : E.find? (n.constant member.recursor.index) = some (recursorInfo b member n)) :
    StoresFamily n E b := by
  intro e he
  have arity : (familyFormals b.numUniverses).length = b.numUniverses := by simp [familyFormals]
  rcases singleEntries one he with rfl | ⟨j,rfl⟩ | rfl
  · refine ⟨_,former,familyFormalsDistinct _,arity,rfl,rfl,member,by simp [one],?_,?_,?_,?_,?_⟩
    · rw [blockCapsAt_all,one]; rfl
    · exact (blockCapsAt_tele ..).1
    · exact (blockCapsAt_tele ..).2
    · exact singleBlock_eta ..
    · rw [blockCapsAt_ctors]
      change (member.ctors.map _).map _ = _
      simp [List.map_map,Constant.translate,Function.comp_def]
  · exact ⟨_,constructor j,familyFormalsDistinct _,arity,rfl,rfl,member,member.ctors[j],by simp [one],
      List.getElem?_eq_getElem j.isLt,rfl,rfl,rfl⟩
  · refine ⟨_,recFound,b.recDistinct,b.recArity,rfl,rfl,member,by simp [one],rfl,by simp [indexFree],rfl,?_⟩
    simp [recursorInfo,blockRule,List.map_map,Function.comp_def,Constant.translate,ConLeche.ConstantInfo.toConstantVal]

end VLean.Core.Families
