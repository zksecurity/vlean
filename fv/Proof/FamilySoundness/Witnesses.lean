import Proof.Families.MutualPropWitness
import Proof.Families.MutualHistoryWitness
import Proof.Families.MutualCertificateWitness
import Proof.Families.ListStepWitness
import Proof.Families.RecursiveTreeStepWitness
import Proof.Families.EmptyExample
import Proof.Families.Enumeration
import Proof.Families.Equality
import Proof.Families.NaturalExample
import Spec.TermAdmission.Reserved
import Proof.CoreSoundness.Agreements.Environment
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

theorem mutualCertificateWitness :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    ∃ (b : Block) (L : MutualLayout) (t f : Member) (node nil cons : Constructor) (Γ : Context),
      MutualFamily roles annotations (withColumns Core.Admission.empty b roles) b L ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧
      Core.Admission.Admits [.family b] Γ ∧
      Γ.1.recData t.recursor.index 6 0 0 ∧ Γ.1.recData f.recursor.index 6 0 0 ∧
      Γ.2.indData t.former.index 1 0 1 1 ∧ Γ.2.indData f.former.index 1 0 2 1 ∧
      Γ.2.ctorData node.index 1 2 0 ∧ Γ.2.ctorData nil.index 1 0 0 ∧ Γ.2.ctorData cons.index 1 2 0 ∧
      Γ.2.recItem t.recursor.index 0 2 node.index node.rhs ∧
      Γ.2.recItem f.recursor.index 0 0 nil.index nil.rhs ∧
      Γ.2.recItem f.recursor.index 1 2 cons.index cons.rhs ∧
      b.numUniverses = 1 ∧ b.numParams = 1 ∧ b.members = [t,f] ∧
      b.large = true ∧ b.recursive = true ∧ t.numIndices = 0 ∧ f.numIndices = 0 ∧
      t.ctors = [node] ∧ f.ctors = [nil,cons] ∧ node.numFields = 2 ∧ nil.numFields = 0 ∧ cons.numFields = 2 ∧
      t.former.name = ConLeche.Name.anonymous.str "SampleTree" ∧
      f.former.name = ConLeche.Name.anonymous.str "SampleForest" ∧
      node.name = t.former.name.str "node" ∧ nil.name = f.former.name.str "nil" ∧
      cons.name = f.former.name.str "cons" ∧
      (b.entries.map (·.constant.index)).Nodup ∧ (b.entries.map (·.constant.name)).Nodup ∧
      (∀ m ∈ b.members, m.recursor.name = m.former.name.str "rec") ∧
      (∀ e ∈ b.entries, Closed e.universes e.constant.type) ∧
      (∀ m ∈ b.members, ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) ∧
      (
        let w := Level.param 0
        let v := Level.param 0
        let u := Level.param 1
        let Tw := Expr.const t.former.index [w]
        let Fw := Expr.const f.former.index [w]
        let T := Expr.const t.former.index [u]
        let F := Expr.const f.former.index [u]
        let N := Expr.const node.index [u]
        let Z := Expr.const nil.index [u]
        let C := Expr.const cons.index [u]
        let RT := Expr.const t.recursor.index [v,u]
        let RF := Expr.const f.recursor.index [v,u]
        let binderTypes := [Expr.sort (.succ u),
          .pi (.app T (.bvar 0)) (.sort v),
          .pi (.app F (.bvar 1)) (.sort v),
          .pi (.bvar 2) (.pi (.app F (.bvar 3)) (.pi (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 4) (apps N [.bvar 5,.bvar 2,.bvar 1])))),
          .app (.bvar 1) (.app Z (.bvar 3)),
          .pi (.app T (.bvar 4)) (.pi (.app F (.bvar 5))
            (.pi (.app (.bvar 5) (.bvar 1)) (.pi (.app (.bvar 5) (.bvar 1))
              (.app (.bvar 6) (apps C [.bvar 8,.bvar 3,.bvar 2])))))]
        let front := [Expr.bvar 7,.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]
        t.former.type = .pi (.sort (.succ w)) (.sort (.succ w)) ∧
        f.former.type = .pi (.sort (.succ w)) (.sort (.succ w)) ∧
        node.type = .pi (.sort (.succ w)) (.pi (.bvar 0) (.pi (.app Fw (.bvar 1)) (.app Tw (.bvar 2)))) ∧
        nil.type = .pi (.sort (.succ w)) (.app Fw (.bvar 0)) ∧
        cons.type = .pi (.sort (.succ w)) (.pi (.app Tw (.bvar 0)) (.pi (.app Fw (.bvar 1)) (.app Fw (.bvar 2)))) ∧
        t.recursor.type = binderTypes.foldr Expr.pi (.pi (.app T (.bvar 5)) (.app (.bvar 5) (.bvar 0))) ∧
        f.recursor.type = binderTypes.foldr Expr.pi (.pi (.app F (.bvar 5)) (.app (.bvar 4) (.bvar 0))) ∧
        node.rhs = binderTypes.foldr Expr.lam (.lam (.bvar 5) (.lam (.app F (.bvar 6))
          (apps (.bvar 4) [.bvar 1,.bvar 0,apps RF (front ++ [.bvar 0])])) ) ∧
        nil.rhs = binderTypes.foldr Expr.lam (.bvar 1) ∧
        cons.rhs = binderTypes.foldr Expr.lam (.lam (.app T (.bvar 5)) (.lam (.app F (.bvar 6))
          (apps (.bvar 2) [.bvar 1,.bvar 0,apps RT (front ++ [.bvar 1]),apps RF (front ++ [.bvar 0])])))) := by
  apply Example.TreeForest.publishedWitness
  exact .mutual Example.TreeForest.layout Example.TreeForest.historyCertificate
    Example.TreeForest.indexNames Example.TreeForest.declNames Example.TreeForest.recNames
    Example.TreeForest.typeBounds Example.TreeForest.ruleBounds

/-- A two-member mutual block in Prop is admitted without large elimination. -/
theorem mutualPropWitness :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    ∃ (b : Block) (L : MutualLayout) (a d : Member) (ca cd : Constructor) (Γ : Context),
      MutualFamily roles annotations (withColumns Core.Admission.empty b roles) b L ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧ Core.Admission.Admits [.family b] Γ ∧
      b.numUniverses = 0 ∧ b.numParams = 0 ∧ b.members = [a,d] ∧
      b.recursive = true ∧ b.large = false ∧ a.numIndices = 0 ∧ d.numIndices = 0 ∧
      a.ctors = [ca] ∧ d.ctors = [cd] ∧ ca.numFields = 1 ∧ cd.numFields = 1 ∧
      a.former.name = ConLeche.Name.anonymous.str "SampleMutualPropA" ∧
      d.former.name = ConLeche.Name.anonymous.str "SampleMutualPropB" ∧
      ca.name = a.former.name.str "intro" ∧ cd.name = d.former.name.str "intro" ∧
      a.recursor.name = a.former.name.str "rec" ∧ d.recursor.name = d.former.name.str "rec" ∧
      (b.entries.map (·.constant.index)).Nodup ∧ (b.entries.map (·.constant.name)).Nodup ∧
      (∀ e ∈ b.entries, Closed e.universes e.constant.type) ∧
      (∀ m ∈ b.members, ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) ∧
      Γ.1.recData a.recursor.index 4 0 0 ∧ Γ.1.recData d.recursor.index 4 0 0 ∧
      Γ.2.indData a.former.index 0 0 1 1 ∧ Γ.2.indData d.former.index 0 0 1 1 ∧
      Γ.2.ctorData ca.index 0 1 0 ∧ Γ.2.ctorData cd.index 0 1 0 ∧
      Γ.2.recItem a.recursor.index 0 1 ca.index ca.rhs ∧ Γ.2.recItem d.recursor.index 0 1 cd.index cd.rhs ∧
      (∀ p q, ¬ Γ.2.recK a.recursor.index p q) ∧ (∀ p q, ¬ Γ.2.recK d.recursor.index p q) ∧
      (let A := Expr.const a.former.index []
       let D := Expr.const d.former.index []
       let CA := Expr.const ca.index []
       let CD := Expr.const cd.index []
       let RA := Expr.const a.recursor.index []
       let RD := Expr.const d.recursor.index []
       let binderTypes := [
         Expr.pi A (.sort .zero), Expr.pi D (.sort .zero),
         Expr.pi D (.pi (.app (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.app CA (.bvar 1)))),
         Expr.pi A (.pi (.app (.bvar 3) (.bvar 0)) (.app (.bvar 3) (.app CD (.bvar 1))))]
       let front := [Expr.bvar 4,.bvar 3,.bvar 2,.bvar 1,.bvar 0]
       a.former.type = .sort .zero ∧ d.former.type = .sort .zero ∧
       ca.type = .pi D A ∧ cd.type = .pi A D ∧
       a.recursor.type = binderTypes.foldr Expr.pi (.pi A (.app (.bvar 4) (.bvar 0))) ∧
       d.recursor.type = binderTypes.foldr Expr.pi (.pi D (.app (.bvar 3) (.bvar 0))) ∧
       ca.rhs = binderTypes.foldr Expr.lam (.lam D (apps (.bvar 2) [.bvar 0,apps RD front])) ∧
       cd.rhs = binderTypes.foldr Expr.lam (.lam A (apps (.bvar 1) [.bvar 0,apps RA front]))) := by
  exact MutualPropCheck.mutualPropWitness

end VLean.FamilySoundness
