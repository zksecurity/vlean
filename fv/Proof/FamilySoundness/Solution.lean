import Proof.Families.ListStepWitness
import Proof.Families.RecursiveTreeStepWitness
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

theorem recursiveListWitness :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    let u := ConLeche.Level.param ConLeche.uN
    let v := ConLeche.Level.param ConLeche.u1N
    let A := ConLeche.Expr.sort (.succ u)
    let L := ConLeche.Expr.const ConLeche.listName [u]
    let N := ConLeche.Expr.const ConLeche.listNilName [u]
    let C := ConLeche.Expr.const ConLeche.listConsName [u]
    let R := ConLeche.Expr.const (ConLeche.listName.str "rec") [v,u]
    let motive := ConLeche.Expr.forallE (.app L (.bvar 0)) (.sort v)
    let nilMinor := ConLeche.Expr.app (.bvar 0) (.app N (.bvar 1))
    let consMinor := ConLeche.Expr.forallE (.bvar 2) (.forallE (.app L (.bvar 3))
      (.forallE (.app (.bvar 3) (.bvar 0))
        (.app (.bvar 4) (ConLeche.Expr.mkAppN C [.bvar 5,.bvar 2,.bvar 1]))))
    let binders := [A,motive,nilMinor,consMinor]
    ∃ (b : Block) (m : Member) (nil cons : Constructor) (Γ : Context) (n : Names),
      RecursiveMember roles annotations (withColumns Core.Admission.empty b roles) b m ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧
      b.numUniverses = 1 ∧ b.numParams = 1 ∧ b.large = true ∧ b.members = [m] ∧
      m.numIndices = 0 ∧ m.ctors = [nil,cons] ∧ nil.numFields = 0 ∧ cons.numFields = 2 ∧
      m.former.name = ConLeche.listName ∧ nil.name = ConLeche.listNilName ∧ cons.name = ConLeche.listConsName ∧
      m.recursor.name = ConLeche.listName.str "rec" ∧
      (∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) ∧
      term (declarationNames n [ConLeche.uN]) id m.former.type = .forallE A A ∧
      term (declarationNames n [ConLeche.uN]) id nil.type = .forallE A (.app L (.bvar 0)) ∧
      term (declarationNames n [ConLeche.uN]) id cons.type = .forallE A
        (.forallE (.bvar 0) (.forallE (.app L (.bvar 1)) (.app L (.bvar 2)))) ∧
      term (declarationNames n [ConLeche.u1N,ConLeche.uN]) id m.recursor.type =
        binders.foldr ConLeche.Expr.forallE (.forallE (.app L (.bvar 3)) (.app (.bvar 3) (.bvar 0))) ∧
      term (declarationNames n [ConLeche.u1N,ConLeche.uN]) id nil.rhs =
        binders.foldr ConLeche.Expr.lam (.bvar 1) ∧
      term (declarationNames n [ConLeche.u1N,ConLeche.uN]) id cons.rhs =
        binders.foldr ConLeche.Expr.lam (.lam (.bvar 3) (.lam (.app L (.bvar 4))
          (ConLeche.Expr.mkAppN (.bvar 2) [.bvar 1,.bvar 0,
            ConLeche.Expr.mkAppN R [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 0]]))) ∧
      Γ.2.indData m.former.index 1 0 2 1 ∧ Γ.1.recData m.recursor.index 4 0 0 ∧
      Γ.2.ctorData nil.index 1 0 0 ∧ Γ.2.ctorData cons.index 1 2 0 ∧
      Γ.2.recItem m.recursor.index 0 0 nil.index nil.rhs ∧
      Γ.2.recItem m.recursor.index 1 2 cons.index cons.rhs ∧
      (∀ p q, ¬ Γ.2.recK m.recursor.index p q) := by
  exact Example.ListFamily.stepWitness (.recursive Example.ListFamily.member
    (Example.ListFamily.certificate (by decide)) (by decide) (by decide) rfl
    Example.ListFamily.typeBounds Example.ListFamily.ruleBounds)

theorem recursiveFunctionFieldWitness :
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
  exact Example.FunctionTreeAfter.stepWitness (.recursive Example.FunctionTreeAfter.member
    Example.FunctionTreeAfter.recursiveCertificate Example.FunctionTreeAfter.indexNames
    Example.FunctionTreeAfter.declNames Example.FunctionTreeAfter.recName
    Example.FunctionTreeAfter.types Example.FunctionTreeAfter.bodies)

end VLean.FamilySoundness
