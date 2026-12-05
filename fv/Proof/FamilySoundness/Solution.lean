import Proof.Families.EmptyExample
import Proof.Families.Enumeration
import Proof.Families.Equality
import Spec.TermAdmission.Reserved
import Spec.CoreSoundness.Agreements.Environment
import ConLeche.Kernel.Basis.Eq
import ConLeche.Semantics.BasisRules

set_option autoImplicit false
namespace VLean.FamilySoundness
open Core Core.Families CoreSoundness

open Core.Families.Example.Equality in
theorem indexedWitness :
    ∃ (b : Block) (m : Member) (c : Constructor) (Γ : Context) (n : Names),
      FamilyStep (Core.Admission.Reserved.roles (fun _ => none))
        (Core.Admission.Reserved.annotations (fun _ => none)) Core.Admission.empty b Γ ∧
      b.numUniverses = 1 ∧ b.numParams = 2 ∧ b.members = [m] ∧
      m.numIndices = 1 ∧ m.ctors = [c] ∧ c.numFields = 0 ∧
      m.former.name = ConLeche.eqName ∧ c.name = ConLeche.eqReflName ∧ m.recursor.name = ConLeche.eqName.str "rec" ∧
      (∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) ∧
      term (declarationNames n [ConLeche.uN]) id m.former.type = ConLeche.eqA.toConstantVal.type ∧
      term (declarationNames n [ConLeche.uN]) id c.type = ConLeche.eqReflA.toConstantVal.type ∧
      term (declarationNames n [ConLeche.u1N,ConLeche.uN]) id m.recursor.type = ConLeche.eqRecA.toConstantVal.type ∧
      term (declarationNames n [ConLeche.u1N,ConLeche.uN]) id c.rhs = ConLeche.Semantics.eqRecRule.rhs ∧
      Γ.2.recItem m.recursor.index 0 0 c.index c.rhs ∧ Γ.2.recK m.recursor.index 2 0 := by
  refine ⟨block,member,constructor,_,names,admission _ _ _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    change e ∈ [_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> rfl
  · exact canonicalTypes.1
  · exact canonicalTypes.2.1
  · exact canonicalTypes.2.2.1
  · exact canonicalTypes.2.2.2
  · exact .inr ⟨member,.head _,constructor,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨member,.head _,rfl,rfl,rfl⟩

open Core.Families.Example.Empty in
theorem emptyWitness :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    ∃ (b : Block) (m : Member) (Γ : Context),
      EmptyMember roles (withColumns Core.Admission.empty b roles) b m ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧
      Γ.1.recData m.recursor.index 1 0 0 ∧
      (∀ j f c rhs, ¬ Γ.2.recItem m.recursor.index j f c rhs) := by
  refine ⟨block,member,_,certificate,admission,?_,?_⟩
  · exact .inr ⟨member,.head _,rfl,rfl,rfl⟩
  · intro j f c rhs item
    rcases item with impossible | ⟨m,mem,d,hit,_⟩
    · exact impossible
    · obtain rfl : m = member := List.mem_singleton.mp mem
      cases j <;> contradiction

open Core.Families.Example.Enumeration in
theorem directEnumerationWitness :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    ∃ (b : Block) (m : Member) (Γ : Context) (left right : Constructor),
      DirectMember roles annotations (withColumns Core.Admission.empty b roles) b m ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧
      m.ctors = [left,right] ∧ left.index ≠ right.index ∧
      Γ.2.recItem m.recursor.index 0 0 left.index left.rhs ∧
      Γ.2.recItem m.recursor.index 1 0 right.index right.rhs := by
  intro roles annotations
  refine ⟨block,member,_,leftCtor,rightCtor,directCertificate annotations _,directAdmission annotations _,
    rfl,by decide,?_,?_⟩
  · exact .inr ⟨member,.head _,leftCtor,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨member,.head _,rightCtor,rfl,rfl,rfl,rfl,rfl⟩

end VLean.FamilySoundness
