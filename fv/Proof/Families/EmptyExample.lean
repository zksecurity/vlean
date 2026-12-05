import Spec.TermAdmission.Reserved
import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels

set_option autoImplicit false
namespace VLean.Core.Families.Example.Empty
open Core.Recursive (baseFull)

def typeSort := Level.succ .zero
def motiveLevel := Level.param 0
def former := Expr.const 0 []
def motiveType := Expr.pi former (.sort motiveLevel)
def motive := Expr.fvar 0 motiveType
def recTy := Expr.pi motiveType (.pi former (.app (.bvar 1) (.bvar 0)))
def name := ConLeche.Name.str .anonymous "EmptyChoice"
def member : Member := ⟨⟨0,name,.sort typeSort⟩,0,[],⟨1,.str name "rec",recTy⟩,false⟩
def block : Block := ⟨0,0,[member],false,true⟩
def roles := Admission.Reserved.roles (fun _ => none)
def annotations := Admission.Reserved.annotations (fun _ => none)

private theorem sortRecursor {Γ : Context} (decl : Core.Check Γ.1 Γ.2 former (.sort typeSort)) :
    ∃ u, Core.Check Γ.1 Γ.2 recTy (.sort u) := by
  have motiveSort := piCheck (Γ := Γ) (A := former) (B := .sort motiveLevel) decl
    (baseFull (.check_sort motiveLevel ⟨rfl,rfl⟩)) (w := .max typeSort (.succ motiveLevel)) (by familyImaxFact) rfl
  have checkMot : Core.Check Γ.1 Γ.2 motive motiveType :=
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body : Core.Check Γ.1 Γ.2 (.app motive (.fvar 1 former)) (.sort motiveLevel) :=
    appCheck (Γ := Γ) (B := .sort motiveLevel) checkMot
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have cod : Core.Check Γ.1 Γ.2 (.pi former (.app motive (.bvar 0))) (.sort motiveLevel) :=
    piCheck (Γ := Γ) (B := .app motive (.bvar 0)) decl body (.limax_one_l _ rfl) rfl
  exact ⟨_, piCheck (Γ := Γ) (A := motiveType) (B := .pi former (.app (.bvar 1) (.bvar 0)))
    motiveSort cod (w := .imax (.max typeSort (.succ motiveLevel)) motiveLevel) (by familyImaxFact) rfl⟩

theorem certificate : EmptyMember roles (withColumns Admission.empty block roles) block member := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨_,rfl⟩,rfl,?_⟩
  let Γ := withTypes (withColumns Admission.empty block roles) block roles block.entries
  have ty : Γ.1.constType 0 0 (.sort typeSort) 0 :=
    .inr ⟨⟨member.former,.former 0,0⟩,.head _,rfl,rfl,rfl⟩
  exact sortRecursor (baseFull (.check_const _ _ 0 _ _ _ rfl ty (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩))

theorem admission : FamilyStep roles annotations Admission.empty block (published roles Admission.empty block) :=
  .empty member certificate (by decide) (by decide) rfl (by
    intro e mem
    change e ∈ [_,_] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨rfl,rfl,by decide⟩)

end VLean.Core.Families.Example.Empty
