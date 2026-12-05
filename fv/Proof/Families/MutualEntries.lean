import Proof.Families.MutualBlock

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness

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

/-- The former entries contain exactly the members' formers, in order. -/
theorem Block.formerMap {α : Type _} (b : Block) (f : Constant → α) :
    b.formers.map (fun e => f e.constant) = b.members.map (fun m => f m.former) := by
  unfold Block.formers
  conv => rhs; rw [← List.zipIdx_map_fst 0 b.members]
  simp only [List.map_map]
  rfl

theorem Block.formerIndicesDistinct (b : Block)
    (distinct : (b.entries.map (·.constant.index)).Nodup) :
    (b.members.map (·.former.index)).Nodup := by
  simp only [Block.entries,List.map_append,List.nodup_append] at distinct
  have former := distinct.1.1
  rwa [b.formerMap (·.index)] at former

theorem Block.formerNamesDistinct (b : Block) (n : Names) (injective : Function.Injective n.constant)
    (distinct : (b.entries.map (·.constant.index)).Nodup) :
    (b.members.map fun member => n.constant member.former.index).Nodup := by
  have names : ((b.members.map (·.former.index)).map n.constant).Nodup :=
    (b.formerIndicesDistinct distinct).map n.constant (fun _ _ ne eq => ne (injective eq))
  simpa only [List.map_map,Function.comp_def] using names

end VLean.Core.Families
