import Proof.Families.RecursiveTreeCanonical

set_option autoImplicit false
namespace VLean.Core.Families.Example.FunctionTreeAfter
open CoreSoundness Core.Admission

theorem stepWitness
    (step : FamilyStep treeRoles treeAnnotations priorContext block (published treeRoles priorContext block)) :
    ∃ (tagBlock : Block) (tagMember : Member) (left right : Constructor)
      (before : Context) (b : Block) (m : Member) (ctor : Constructor) (after : Context),
      Core.Admission.Admits [.family tagBlock] before ∧
      tagBlock.numUniverses = 0 ∧ tagBlock.numParams = 0 ∧ tagBlock.recursive = false ∧
      tagBlock.members = [tagMember] ∧ tagMember.numIndices = 0 ∧ tagMember.ctors = [left,right] ∧
      tagMember.former.name = ConLeche.Name.anonymous.str "Choice" ∧
      tagMember.former.type = .sort (.succ .zero) ∧ left.index ≠ right.index ∧
      left.numFields = 0 ∧ right.numFields = 0 ∧
      left.type = .const tagMember.former.index [] ∧ right.type = .const tagMember.former.index [] ∧
      (let prior : List Core.Admission.Declaration := [.family tagBlock]
       let roles := Core.Admission.Reserved.roles (Core.Admission.canonical prior)
       let annotations := Core.Admission.Reserved.annotations (Core.Admission.canonical prior)
       RecursiveMember roles annotations (withColumns before b roles) b m ∧
       FamilyStep roles annotations before b after) ∧
      Core.Admission.Admits [.family b,.family tagBlock] after ∧
      b.numUniverses = 0 ∧ b.numParams = 0 ∧ b.members = [m] ∧ m.numIndices = 0 ∧ m.ctors = [ctor] ∧
      m.former.name = ConLeche.Name.anonymous.str "FunctionTreeAfter" ∧
      ctor.numFields = 2 ∧
      ctor.type = .pi (.pi (.const tagMember.former.index []) (.const m.former.index []))
        (.pi (.const tagMember.former.index []) (.const m.former.index [])) ∧
      (
        let D := Expr.const tagMember.former.index []
        let T := Expr.const m.former.index []
        let N := Expr.const ctor.index []
        let R := Expr.const m.recursor.index [.param 0]
        let motiveTy := Expr.pi T (.sort (.param 0))
        let minorTy := Expr.pi (.pi D T) (.pi D
          (.pi (.pi D (.app (.bvar 3) (.app (.bvar 2) (.bvar 0))))
            (.app (.bvar 3) (apps N [.bvar 2,.bvar 1]))))
        m.former.type = .sort (.succ .zero) ∧
        m.recursor.type = .pi motiveTy (.pi minorTy (.pi T (.app (.bvar 2) (.bvar 0)))) ∧
        ctor.rhs = .lam motiveTy (.lam minorTy (.lam (.pi D T) (.lam D
          (apps (.bvar 2) [.bvar 1,.bvar 0,.lam D (apps R [.bvar 4,.bvar 3,.app (.bvar 2) (.bvar 0)])]))))) ∧
      after.1.recData m.recursor.index 2 0 0 ∧ after.2.ctorData ctor.index 0 2 0 ∧
      after.2.indData m.former.index 0 0 1 1 ∧
      after.2.recItem m.recursor.index 0 2 ctor.index ctor.rhs ∧
      (∀ p q, ¬ after.2.recK m.recursor.index p q) := by
  have noPrior (r p q : Nat) : ¬ priorContext.2.recK r p q := by
    intro h
    rcases h with old | ⟨m,hm,_,flag,_⟩
    · exact old.elim
    · obtain rfl := List.mem_singleton.mp hm
      contradiction
  refine ⟨Enumeration.block,Enumeration.member,Enumeration.leftCtor,Enumeration.rightCtor,
    priorContext,block,member,ctor,_,priorAdmitted,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,
    ⟨recursiveCertificate,step⟩,
    Admits.family priorAdmitted freshEntries newNames authentic step,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,canonicalDeclarations,?_,?_,?_,?_,?_⟩
  · exact .inr ⟨member,List.mem_singleton_self _,rfl,rfl,rfl⟩
  · exact .inr ⟨member,List.mem_singleton_self _,ctor,List.mem_singleton_self _,rfl,rfl,rfl⟩
  · exact .inr ⟨member,List.mem_singleton_self _,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨member,List.mem_singleton_self _,ctor,rfl,rfl,rfl,rfl,rfl⟩
  · intro p q h
    rcases h with old | ⟨m,hm,_,flag,_⟩
    · exact noPrior _ _ _ old
    · obtain rfl := List.mem_singleton.mp hm
      contradiction

end VLean.Core.Families.Example.FunctionTreeAfter
