import Spec.Rules.Admitted
import Proof.Families.Enumeration

set_option autoImplicit false
namespace VLean.TermAdmission.Enumeration
open Core Core.Admission Core.Families
open Core.Families.Example.Enumeration (block member leftCtor rightCtor)

private theorem ordinaryRoles (pos : Position) :
    Reserved.roles (canonical []) block pos = none := by
  cases h : Reserved.blockMatches (canonical []) block <;> cases pos with
  | former j | recursor j =>
    cases j <;> simp only [Reserved.roles,h] <;> rfl
  | ctor j k =>
    rcases j with _ | j
    · rcases k with _ | _ | k <;> simp only [Reserved.roles,h] <;> rfl
    · simp only [Reserved.roles,h]; rfl

private theorem admission : FamilyStep (Reserved.roles (canonical [])) (Reserved.annotations (canonical []))
    empty block (published (Reserved.roles (canonical [])) empty block) := by
  obtain ⟨m,f,ix,ns,rn,tys,bs⟩ := Example.Enumeration.admission (Reserved.annotations (canonical [])) empty
  have roles : Reserved.roles (canonical []) block = Example.Enumeration.roles block := funext ordinaryRoles
  have ctx (es : List Entry) : withTypes empty block (Reserved.roles (canonical [])) es =
      withTypes empty block Example.Enumeration.roles es := by simp only [withTypes,roles]
  apply FamilyStep.plain m _ ix ns rn tys bs
  exact ⟨f.single,f.nonrecursive,f.indexFree,f.formed,f.independent,by simpa only [ctx] using f.shape⟩

theorem witness :
    ∃ (Γ : Context) (h : Admitted Γ) (b : Block) (m : Member) (l r : Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [l,r] ∧ l.index ≠ r.index ∧
      Γ.2.recItem m.recursor.index 0 l.numFields l.index l.rhs ∧
      Γ.2.recItem m.recursor.index 1 r.numFields r.index r.rhs := by
  have reaches : Admits [.family block] (published (Reserved.roles (canonical [])) empty block) := by
    refine Admits.family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames]) ?_ admission
    intro e he
    change e ∈ [_,_,_,_] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact fun pin => (of_decide_eq_false (by decide) pin).elim
  exact ⟨_,⟨_,reaches⟩,block,member,leftCtor,rightCtor,rfl,rfl,rfl,by decide,
    .inr ⟨member,.head _,leftCtor,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨member,.head _,rightCtor,rfl,rfl,rfl,rfl,rfl⟩⟩

open Core.Families.Example.Enumeration (exampleBlock exampleAdmission)

theorem reservedBoolWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ canonical h.declarations 0 = some ConLeche.boolName ∧
      Γ.1.boolCtorAddress 1 = some false ∧ Γ.1.boolCtorAddress 2 = some true := by
  let b := exampleBlock true
  let roles := Reserved.roles (canonical [])
  have reaches : Admits [.family b] (published roles empty b) :=
    .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames]) (fun _ _ _ => by decide)
      (exampleAdmission true roles (Reserved.annotations (canonical [])) empty)
  exact ⟨_,⟨_,reaches⟩,b,rfl,by change canonical [.family (exampleBlock true)] 0 = _; decide,by decide,by decide⟩

end VLean.TermAdmission.Enumeration
