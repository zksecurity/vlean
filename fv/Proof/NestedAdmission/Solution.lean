import Proof.Families.NestedRosePublicTyping

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested

open VLean.FamilySoundness.NestedRose

theorem nestedRoseWitness :
    ∃ (Γ : Context) (list : Block),
      Admits [.nested block,.family list] Γ ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      Γ.2.ctorOf 1 0 0 ∧
      Γ.2.recItem 6 0 1 5 nodeRhs ∧ Γ.2.recItem 7 0 0 1 nilRhs ∧ Γ.2.recItem 7 1 2 2 consRhs ∧
      Red Γ.1 Γ.2 auxCall nilBranch := by
  refine ⟨after,listBlock,PublicTyping.reaches,rfl,?_,?_,auxNilItem,?_,auxNilReduces⟩
  · exact .inl (.inr ⟨_,.head _,_,rfl,rfl,rfl⟩)
  · exact .inr ⟨_,.head _,_,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨_,.tail _ (.head _),_,rfl,rfl,rfl,rfl,rfl⟩

end VLean.TermAdmission
