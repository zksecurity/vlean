import Proof.Families.Equality
import Spec.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families
open Core.Families.Example

private abbrev indexedBlock := Equality.exampleBlock false
private abbrev indexedMember := Equality.exampleMember false

private theorem notProtected (e : Entry) (mem : e ∈ indexedBlock.entries) :
    e.constant.name ∉ Reserved.protectedNames := by
  change e ∈ [_,_,_] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide

theorem indexedFamilyWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.numIndices = 1 ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by
  let roles := Reserved.roles (canonical [])
  have reaches : Admits [.family indexedBlock] (published roles empty indexedBlock) :=
    .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames])
      (fun e he pin => (notProtected e he pin).elim)
      (Equality.exampleAdmission false roles (Reserved.annotations (canonical [])) empty)
  refine ⟨_,⟨_,reaches⟩,indexedBlock,indexedMember,rfl,rfl,rfl,?_,trivial⟩
  intro d mem
  obtain rfl : d = .family indexedBlock := List.mem_singleton.mp mem
  exact ⟨rfl,notProtected⟩

end VLean.TermAdmission
