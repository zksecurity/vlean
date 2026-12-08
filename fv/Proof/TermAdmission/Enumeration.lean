import Spec.TermAdmission.Admitted
import Proof.Families.Enumeration

set_option autoImplicit false
namespace VLean.TermAdmission.Enumeration
open Core Core.Admission Core.Families
open Core.Families.Example.Enumeration (block member leftCtor rightCtor exampleBlock exampleAdmission exampleDirectAdmission)

def exampleContext (isBool : Bool) : Context :=
  published (Reserved.roles (canonical [])) empty (exampleBlock isBool)

theorem exampleStep (isBool : Bool) :
    FamilyStep (Reserved.roles (canonical [])) (Reserved.annotations (canonical []))
      empty (exampleBlock isBool) (exampleContext isBool) := by
  obtain ⟨m,f,ix,ns,rn,tys,bs⟩ :=
    exampleAdmission isBool (Reserved.roles (canonical [])) (Reserved.annotations (canonical [])) empty
  exact .nonrecursive m f.toIndexed ix ns rn tys bs

theorem unprotected (e : Entry) (he : e ∈ block.entries) :
    e.constant.name ∉ Reserved.protectedNames := by
  change e ∈ [_,_,_,_] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

theorem reachesChoice : Admits [.family block] (exampleContext false) :=
  .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames])
    (fun e he pin => (unprotected e he pin).elim) (exampleStep false)

theorem witness :
    ∃ (Γ : Context) (h : Admitted Γ) (b : Block) (m : Member) (l r : Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [l,r] ∧ l.index ≠ r.index ∧
      Γ.2.recItem m.recursor.index 0 l.numFields l.index l.rhs ∧
      Γ.2.recItem m.recursor.index 1 r.numFields r.index r.rhs := by
  exact ⟨_,⟨_,reachesChoice⟩,block,member,leftCtor,rightCtor,rfl,rfl,rfl,by decide,
    .inr ⟨member,.head _,leftCtor,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨member,.head _,rightCtor,rfl,rfl,rfl,rfl,rfl⟩⟩


theorem reservedBoolWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ canonical h.declarations 0 = some ConLeche.boolName ∧
      Γ.1.boolCtorAddress 1 = some false ∧ Γ.1.boolCtorAddress 2 = some true := by
  let b := exampleBlock true
  let roles := Reserved.roles (canonical [])
  have reaches : Admits [.family b] (published roles empty b) :=
    .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames]) (fun _ _ _ => by decide)
      (exampleDirectAdmission true roles (Reserved.annotations (canonical [])) empty)
  exact ⟨_,⟨_,reaches⟩,b,rfl,by change canonical [.family (exampleBlock true)] 0 = _; decide,by decide,by decide⟩

end VLean.TermAdmission.Enumeration
