import Proof.Families.NestedRosePublicTyping
import Proof.Families.NestedRosePublicReadings
import Proof.TermAdmission.NestedChecks
import Proof.Families.NestedRoseRawWitness

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested

open VLean.FamilySoundness.NestedRose

theorem nestedRoseWitness :
    ∃ (Γ : Context) (list : Block),
      StrengthenedAdmits [.nested block,.family list] Γ ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      Γ.2.ctorOf 1 0 0 ∧
      Γ.2.recItem 6 0 1 5 nodeRhs ∧ Γ.2.recItem 7 0 0 1 nilRhs ∧ Γ.2.recItem 7 1 2 2 consRhs ∧
      Red Γ.1 Γ.2 auxCall nilBranch := by
  refine ⟨after,listBlock,⟨PublicTyping.reaches,singleCopyNestedChecks PublicTyping.reaches ?_ ?_ ?_⟩,
    rfl,?_,?_,auxNilItem,?_,auxNilReduces⟩
  · intro p h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with eq | bad
    · obtain rfl := Declaration.nested.inj eq
      decide
    · cases bad
  · intro p h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with eq | bad
    · obtain rfl := Declaration.nested.inj eq
      exact publicReadings
    · cases bad
  · intro p h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with eq | bad
    · obtain rfl := Declaration.nested.inj eq
      exact publicMajors
    · cases bad
  · exact .inl (.inr ⟨_,.head _,_,rfl,rfl,rfl⟩)
  · exact .inr ⟨_,.head _,_,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨_,.tail _ (.head _),_,rfl,rfl,rfl,rfl,rfl⟩

theorem nestedRosePublicCertificate :
    ∃ (list : Block) (before after : Context)
      (src : PublicCheck.Sources before (sourceGroups [.family list]))
      (w : PublicCheck.RelaxedWitness),
      Admits [.family list] before ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      NewNames [.family list] (.nested block) ∧
      (∀ c ∈ block.constants, c.name ∉ Reserved.protectedNames) ∧
      PublicCheck.RelaxedCertificate (Reserved.roles (canonical [.family list]))
        (Reserved.annotations (canonical [.family list])) (sourceGroups [.family list])
        before block src w after := by
  refine ⟨listBlock,userBefore,_,roseSources,rw,
    UserListElimination.reachesFamily,rfl,?_,?_,rose_certificate_extension⟩
  · intro c hc d hd prev hp
    obtain rfl := List.mem_singleton.mp hd
    change c ∈ [_,_,_,_] at hc
    change prev ∈ [_,_,_,_] at hp
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc hp
    rcases hc with rfl | rfl | rfl | rfl <;>
      rcases hp with rfl | rfl | rfl | rfl <;> decide
  · decide

end VLean.TermAdmission
