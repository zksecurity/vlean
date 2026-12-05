import Proof.Families.MutualBlock

set_option autoImplicit false
namespace VLean.Core.Families

/-- Entries keep the member position throughout declaration order. -/
theorem Block.formerEntryAt (b : Block) (i : Fin b.members.length) :
    (⟨b.members[i].former,.former i,b.numUniverses⟩ : Entry) ∈ b.entries := by
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨(b.members[i],i),
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt),rfl⟩

theorem Block.constructorEntryAt (b : Block) (i : Fin b.members.length)
    (j : Fin b.members[i].ctors.length) :
    (⟨b.members[i].ctors[j].toConstant,.ctor i j,b.numUniverses⟩ : Entry) ∈ b.entries := by
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨(b.members[i],i),List.mk_mem_zipIdx_iff_getElem?.mpr
    (List.getElem?_eq_getElem i.isLt),?_⟩
  exact List.mem_map.mpr ⟨(b.members[i].ctors[j],j),
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem j.isLt),rfl⟩

theorem Block.recursorEntryAt (b : Block) (i : Fin b.members.length) :
    (⟨b.members[i].recursor,.recursor i,b.numUniverses+b.large.toNat⟩ : Entry) ∈ b.entries := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(b.members[i],i),
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt),rfl⟩

end VLean.Core.Families
