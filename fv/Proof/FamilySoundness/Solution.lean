import Proof.Families.EmptyExample
import Proof.Families.Enumeration
import Proof.Families.Equality
import Proof.Families.NaturalExample
import Spec.Rules.Reserved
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

open Core.Families.Example.Natural in
theorem directRecursiveWitness :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    ∃ (b : Block) (m : Member) (Γ : Context) (n : Names) (z s : Constructor),
      DirectRecursiveMember roles annotations (withColumns Core.Admission.empty b roles) b m ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧
      b.members = [m] ∧ b.numUniverses = 0 ∧ b.numParams = 0 ∧ b.large = true ∧
      m.numIndices = 0 ∧ m.ctors = [z,s] ∧ z.numFields = 0 ∧ s.numFields = 1 ∧
      m.former.name = ConLeche.natName ∧ z.name = ConLeche.natZeroName ∧
      s.name = ConLeche.natSuccName ∧ m.recursor.name = ConLeche.natName.str "rec" ∧
      (∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) ∧
      term (declarationNames n []) id m.former.type = ConLeche.natA.toConstantVal.type ∧
      term (declarationNames n []) id z.type = ConLeche.natZeroA.toConstantVal.type ∧
      term (declarationNames n []) id s.type = ConLeche.natSuccA.toConstantVal.type ∧
      term (declarationNames n [ConLeche.uN]) id m.recursor.type = ConLeche.natRecA.toConstantVal.type ∧
      term (declarationNames n [ConLeche.uN]) id z.rhs = ConLeche.Semantics.natRecZeroRule.rhs ∧
      term (declarationNames n [ConLeche.uN]) id s.rhs = ConLeche.Semantics.natRecSuccRule.rhs ∧
      Γ.2.recItem m.recursor.index 0 0 z.index z.rhs ∧
      Γ.2.recItem m.recursor.index 1 1 s.index s.rhs ∧
      Γ.2.indData m.former.index 0 0 2 1 ∧
      Γ.1.recData m.recursor.index 3 0 0 ∧
      Γ.2.ctorData z.index 0 0 0 ∧ Γ.2.ctorData s.index 0 1 0 ∧
      (∀ p q, ¬ Γ.2.recK m.recursor.index p q) := by
  intro roles annotations
  have family := certificate annotations Core.Admission.empty roles
  have step : FamilyStep roles annotations Core.Admission.empty block (published roles Core.Admission.empty block) :=
    .directRecursive member family (by decide) (by decide) rfl typeBounds
  obtain ⟨ft,zt,st,rt,zr,sr⟩ := canonicalTypes
  refine ⟨block,member,_,names,zeroCtor,succCtor,family,step,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,namesMatch,ft,zt,st,rt,zr,sr,?_,?_,?_,?_,?_,?_,?_⟩
  · exact .inr ⟨member,.head _,zeroCtor,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨member,.head _,succCtor,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨member,.head _,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨member,.head _,rfl,rfl,rfl⟩
  · exact .inr ⟨member,.head _,zeroCtor,.head _,rfl,rfl,rfl⟩
  · exact .inr ⟨member,.head _,succCtor,.tail _ (.head _),rfl,rfl,rfl⟩
  · intro p q hit
    rcases hit with impossible | ⟨m,mem,_,k,_⟩
    · exact impossible
    · obtain rfl : m = member := List.mem_singleton.mp mem
      contradiction

end VLean.FamilySoundness
