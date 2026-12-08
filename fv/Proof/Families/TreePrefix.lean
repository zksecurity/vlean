import Proof.Families.TreeExample
import Proof.Families.Enumeration
import Spec.TermAdmission.Admitted

set_option autoImplicit false
namespace VLean.Core.Families.Example.FunctionTree
open CoreSoundness Core.Admission

private abbrev priorBlock := Example.Enumeration.block
private abbrev priorRoles := Reserved.roles (canonical [])
def priorContext : Context := published priorRoles empty priorBlock

/-- The function field's index type is an ordinary earlier enumeration,
reached through actual admission rather than a reserved Nat assumption. -/
theorem priorAdmitted : Admits [.family priorBlock] priorContext := by
  obtain ⟨m,cert,ix,names,recName,types,bodies⟩ := Example.Enumeration.admission (Reserved.annotations (canonical [])) empty
  have step : FamilyStep priorRoles (Reserved.annotations (canonical [])) empty priorBlock priorContext :=
    FamilyStep.plain m cert ix names recName types bodies
  refine Admits.family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames]) ?_ step
  intro e he
  change e ∈ [_,_,_,_] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    exact fun pin => (of_decide_eq_false (by decide) pin).elim

theorem priorTag : priorContext.1.constType 0 0 (.sort one) 0 :=
  .inr ⟨⟨Example.Enumeration.member.former,.former 0,0⟩,.head _,rfl,rfl,rfl⟩

theorem recursiveCertificate (roles : Roles) :
    RecursiveMember roles (fun _ => none) (withColumns priorContext block roles) block member :=
  certificate priorTag

theorem freshEntries : ∀ e ∈ block.entries, Fresh priorContext e.constant.index := by
  intro e he
  change e ∈ [⟨member.former,.former 0,0⟩,⟨ctor.toConstant,.ctor 0 0,0⟩,⟨member.recursor,.recursor 0,1⟩] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals
    intro n t q h
    rcases h with no | ⟨old,mem,eq,_,_⟩
    · exact no
    · change old ∈ [_,_,_,_] at mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> contradiction

end VLean.Core.Families.Example.FunctionTree
