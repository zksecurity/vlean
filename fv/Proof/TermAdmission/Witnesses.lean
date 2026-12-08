import Proof.TermAdmission.ClassicalChoiceWitness
import Proof.TermAdmission.PublicIotaWitness
import Proof.TermAdmission.FalseWitness
import Proof.TermAdmission.PublicModelWitnesses
import Proof.TermAdmission.NaturalAxiomMajor
import Proof.TermAdmission.PublicModelCounterexample
import Proof.TermAdmission.AccLargeEliminationExample
import Proof.TermAdmission.BinaryTreeElimination
import Proof.TermAdmission.NaturalLiteralExample
import Proof.TermAdmission.NatAddWitnessCompletion
import Proof.TermAdmission.NatBleWitness
import Proof.TermAdmission.NatBeqWitness
import Proof.TermAdmission.NatMulWitness
import Proof.TermAdmission.NatPowWitness
import Proof.TermAdmission.NatSubWitness
import Proof.TermAdmission.NatShiftLeftWitness
import Proof.TermAdmission.ReservedList
import Proof.TermAdmission.PeanoLEExample
import Proof.TermAdmission.FunctionFieldElimination
import Proof.TermAdmission.UserListElimination
import Proof.TermAdmission.MixedDirectRecursive
import Proof.TermAdmission.QuotientLiftExample
import Proof.TermAdmission.EqualityAxiomMajor
import Proof.TermAdmission.LegacySoundness
import Proof.TermAdmission.BooleanElimination
import Proof.TermAdmission.EqualityElimination
import Proof.Families.IndexedHistory
import Proof.TermAdmission.EnumerationElimination
import Proof.TermAdmission.ReservedEquality
import Proof.TermAdmission.ReservedNatural
import Proof.TermAdmission.IndexedExample
import Proof.TermAdmission.PropFamily
import Proof.TermAdmission.ProtectedPoints
import Proof.TermAdmission.Enumeration
import Proof.TermAdmission.QuotientHistoryExample
import Proof.TermAdmission.UserRecursiveExample
import Proof.TermAdmission.Semantics
import Proof.CoreSoundness.RecursorConversion
import ConLeche.SetTheory.Derive.Univ
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

open ConLeche.Model
open ConLeche.SetTheory hiding empty

theorem dependentAxiomsModelWitness (V : Type _) [ConLeche.SetTheory V] :
    let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
    let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point h,.point P] ∧
      (∀ d ∈ run.declarations, Covered d) ∧
      AxiomHypothesis V run.declarations ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate run.declarations)) := by
  obtain ⟨Γ,h,eq,coverage,ax⟩ := dependentAxiomHistory V
  obtain ⟨_,h',eq',valid⟩ := dependentAxiomPublicModel V
  exact ⟨Γ,h,eq,coverage,ax,(eq'.trans eq.symm) ▸ valid⟩

theorem universalAxiomCounterexample (V : Type _) [ConLeche.SetTheory V] :
    let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point bad] ∧
      (∀ d ∈ run.declarations, Covered d) ∧
      ¬ AxiomHypothesis V run.declarations :=
  impossibleAxiomHistory V

theorem quotientSoundWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (run : Admitted Γ),
      (∀ d ∈ run.declarations, Covered d) ∧ StandardAxiomsOnly run.declarations ∧
      AxiomHypothesis V run.declarations ∧
      (∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate run.declarations))) ∧
      ∃ p, Declaration.point p ∈ run.declarations ∧
        p.name = ConLeche.quotSoundName ∧ p.value = .axiomDecl := by
  obtain ⟨Γ,h,eq,_,covered,standard,ax,_⟩ := QuotientSoundWitness.witness V
  exact ⟨Γ,h,covered,standard,ax,eq.symm ▸ QuotientSoundWitness.publicModel V,QuotientSoundWitness.sound,eq.symm ▸ (.head _),rfl,rfl⟩

theorem protectedPointWitness (k : ConLeche.Name)
    (supported : k ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
      .str .anonymous "semiOutParam", ConLeche.eagerReduceName]) :
    ∃ (w : Point) (Γ : Families.Context) (h : Admitted Γ),
      let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
      h.declarations = [.point alias,.point w] ∧ w.index = 0 ∧ w.name = k ∧ w.universes = 1 ∧
      canonical h.declarations 0 = some k ∧ Γ.1.eagerReduce 0 = decide (k = ConLeche.eagerReduceName) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 [.param 0]) q := ProtectedPoints.witness k supported

theorem quotientWitness (V : Type _) [ConLeche.SetTheory V] :
    let two : Level := .succ (.succ .zero)
    let carrier : Expr := .sort (.succ .zero)
    let relation : Expr := .app (.const 0 [two]) carrier
    let quotient : Expr := .app (.app (.const 3 [two]) carrier) relation
    let mkHead : Expr := .app (.app (.const 4 [two]) carrier) relation
    let rep : Expr := .app mkHead (.sort .zero)
    let eqOn (x y : Expr) := Expr.app (.app (.app (.const 0 [two]) quotient) x) y
    let motive : Expr := .lam quotient (eqOn (.bvar 0) (.bvar 0))
    let minor : Expr := .lam carrier (.app (.app (.const 1 [two]) quotient) (.app mkHead (.bvar 0)))
    let body : Expr := .app (.app (.app (.app (.app (.const 6 [two]) carrier) relation) motive) minor) rep
    let refl : Expr := .app (.app (.const 1 [two]) quotient) rep
    let d : Point := ⟨7,.str .anonymous "quotIndRefl",0,eqOn rep rep,.definition body⟩
    let decl (i : Nat) (k : Core.Admission.QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,3,4⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.quotient (decl 6 .ind),.quotient (decl 5 .lift),
        .quotient (decl 4 .ctor),.quotient (decl 3 .former),.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      canonical h.declarations 3 = some ConLeche.quotName ∧
      canonical h.declarations 4 = some ConLeche.quotMkName ∧
      canonical h.declarations 5 = some ConLeche.quotLiftName ∧
      canonical h.declarations 6 = some ConLeche.quotIndName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      AxiomHypothesis V h.declarations ∧
      Core.Red Γ.1 Γ.2 body refl ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by
  let h : Admitted QuotientHistoryExample.c5 := ⟨_,QuotientHistoryExample.history⟩
  have covers : ∀ x ∈ h.declarations, Covered x := by
    intro x mem
    change x ∈ [_,_,_,_,_,_] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun pin => (of_decide_eq_false (by decide) pin).elim
    · trivial
    · trivial
    · trivial
    · trivial
    · exact .inr (.inl ⟨rfl,Core.Families.Example.Equality.member,.head _,.inl rfl⟩)
  have ax : AxiomHypothesis V h.declarations := noAxioms_hypothesis V (by
    intro p mem
    change Declaration.point p ∈ [_,_,_,_,_,_] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with h | h | h | h | h | h <;> cases h
    exact fun impossible => PointValue.noConfusion impossible)
  exact ⟨_,h,_,rfl,rfl,rfl,rfl,rfl,rfl,covers,ax,QuotientHistoryExample.reduces,
    coveredSoundness V _ h covers ax⟩

theorem familyWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member) (l r : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [l,r] ∧ l.index ≠ r.index ∧
      Γ.2.recItem m.recursor.index 0 l.numFields l.index l.rhs ∧
      Γ.2.recItem m.recursor.index 1 r.numFields r.index r.rhs := Enumeration.witness

theorem reservedBoolWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ canonical h.declarations 0 = some ConLeche.boolName ∧
      Γ.1.boolCtorAddress 1 = some false ∧ Γ.1.boolCtorAddress 2 = some true :=
  Enumeration.reservedBoolWitness

theorem reservedEqEliminationWitness :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let eqE (α a b : Expr) := Expr.app (.app (.app (.const 0 [one]) α) a) b
    let statement := eqE prop point point
    let proof : Expr := .app (.app (.const 1 [one]) prop) point
    let motive : Expr := .lam prop (.lam (eqE prop point (.bvar 0)) statement)
    let body : Expr := .app (.app (.app (.app (.app (.app (.const 2 [.zero,one]) prop) point) motive) proof) point) proof
    let d : Point := ⟨3,.str .anonymous "eqK",0,statement,.theoremDecl body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Core.Red Γ.1 Γ.2 body proof := by
  refine ⟨_,⟨_,EqualityElimination.reaches⟩,_,rfl,rfl,?_,EqualityElimination.reduceBody⟩
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · exact .inr (.inl ⟨rfl,Core.Families.Example.Equality.member,.head _,.inl rfl⟩)

theorem reservedBoolEliminationWitness :
    let B : Expr := .const 0 []
    let low : Expr := .const 1 []
    let high : Expr := .const 2 []
    let motive : Expr := .lam B B
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) high) low) high
    let d : Point := ⟨4,.str .anonymous "select",0,B,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.boolName ∧
      canonical h.declarations 2 = some ConLeche.boolTrueName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Core.Red Γ.1 Γ.2 body low := by
  refine ⟨_,⟨_,BooleanElimination.reachesSelect⟩,_,rfl,rfl,rfl,?_,BooleanElimination.reduceCall⟩
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · exact .inr (.inl ⟨rfl,BooleanElimination.member,.head _,.inr rfl⟩)

theorem reservedBoolBothArmsWitness :
    let roles := Reserved.roles (canonical [])
    let annotations := Reserved.annotations (canonical [])
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member),
      h.declarations = [.family b] ∧ b.members = [m] ∧
      Γ = Families.published roles Core.Admission.empty b ∧
      canonical h.declarations 0 = some ConLeche.boolName ∧
      Γ.1.boolCtorAddress 1 = some false ∧ Γ.1.boolCtorAddress 2 = some true ∧
      Families.IndexedMember roles annotations (Families.withColumns Core.Admission.empty b roles) b m ∧
      Families.DirectMember roles annotations (Families.withColumns Core.Admission.empty b roles) b m ∧
      (∀ d ∈ h.declarations, Covered d) := by
  dsimp only
  let roles := Reserved.roles (canonical [])
  let ann := Reserved.annotations (canonical [])
  obtain ⟨m, plain, _⟩ :=
    Core.Families.Example.Enumeration.exampleAdmission true roles ann empty
  have picked : m = BooleanElimination.member := by
    have one := plain.single
    change [BooleanElimination.member] = [m] at one
    exact (List.singleton_inj.mp one).symm
  subst m
  refine ⟨_,⟨_,BooleanElimination.reachesBool⟩,_,_,rfl,rfl,rfl,rfl,rfl,rfl,plain.toIndexed,
    Core.Families.Example.Enumeration.exampleDirectCertificate true roles ann empty,?_⟩
  intro d hd
  obtain rfl : d = .family BooleanElimination.block := List.mem_singleton.mp hd
  exact .inr (.inl ⟨rfl,BooleanElimination.member,.head _,.inr rfl⟩)

theorem userRecursiveEliminationWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let major : Expr := .app S Z
    let typeOne : Expr := .sort (.succ .zero)
    let typeMotive : Expr := .lam N typeOne
    let typeMinor : Expr := .lam N (.lam typeOne N)
    let computed : Expr := .app (.app (.app (.app (.const 3 [.succ (.succ .zero)]) typeMotive) N) typeMinor) major
    let motive : Expr := .lam N N
    let pred : Expr := .lam N (.lam N (.bvar 1))
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) Z) pred) major
    let d : Point := ⟨4,.str .anonymous "pred",0,computed,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧ b.recursive = true ∧
      canonical h.declarations 0 = none ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Core.Red Γ.1 Γ.2 computed N ∧ Core.Red Γ.1 Γ.2 body Z := by
  refine ⟨_,⟨_,UserRecursive.reachesPred⟩,_,rfl,rfl,rfl,?_,UserRecursive.reduceTypeAfter,
    UserRecursive.reduceBody⟩
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · exact .inl UserRecursive.unprotected

theorem reservedEqKWitness (V : Type _) [ConLeche.SetTheory V] :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let eqE (α a b : Expr) := Expr.app (.app (.app (.const 0 [one]) α) a) b
    let statement := eqE prop point point
    let proof : Expr := .app (.app (.const 1 [one]) prop) point
    let motive : Expr := .lam prop (.lam (eqE prop point (.bvar 0)) statement)
    let major : Expr := .const 3 []
    let axiomPoint : Point := ⟨3,.str .anonymous "eqProof",0,statement,.axiomDecl⟩
    let body : Expr := .app (.app (.app (.app (.app (.app (.const 2 [.zero,one]) prop) point) motive) proof) point) major
    let d : Point := ⟨4,.str .anonymous "eqK",0,statement,.theoremDecl body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.point axiomPoint,.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      AxiomHypothesis V h.declarations ∧
      Γ.1.kind 3 = .axiomSlot ∧
      ∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .k body reduct ∧
      Core.Red Γ.1 Γ.2 reduct proof :=
  EqualityAxiomMajor.witness V

theorem quotientLiftHistoryWitness :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let carrier : Expr := .app (.app (.app (.const 0 [one]) prop) point) point
    let value : Expr := .app (.app (.const 1 [one]) prop) point
    let relation : Expr := .app (.const 0 [.zero]) carrier
    let rep : Expr := .app (.app (.app (.const 4 [.zero]) carrier) relation) value
    let fn : Expr := .lam carrier point
    let related : Expr := .app (.app relation (.bvar 1)) (.bvar 0)
    let respects : Expr := .lam carrier (.lam carrier (.lam related value))
    let body : Expr := .app (.app (.app (.app (.app (.app (.const 5 [.zero,one]) carrier)
      relation) prop) fn) respects) rep
    let decl (i : Nat) (k : QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,3,4⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations =
        [.quotient (decl 6 .ind),.quotient (decl 5 .lift),.quotient (decl 4 .ctor),
          .quotient (decl 3 .former),.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      canonical h.declarations 5 = some ConLeche.quotLiftName ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Core.Check Γ.1 Γ.2 value carrier ∧
      Core.Red Γ.1 Γ.2 body point :=
  QuotientLiftExample.witness

theorem mixedDirectRecursiveWitness :
    let familyType : Expr := .const 0 []
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (load next : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ b.recursive = true ∧
      m.former.index = 0 ∧ m.former.type = .sort (.succ .zero) ∧
      m.ctors = [load,next] ∧ load.numFields = 1 ∧ next.numFields = 1 ∧
      load.type = .pi (.sort .zero) familyType ∧ next.type = .pi familyType familyType ∧
      (∀ d ∈ h.declarations, Covered d) :=
  MixedDirectRecursive.mixedDirectRecursiveWitness

theorem userListEliminationWitness :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let listType : Expr := .app (.const 0 [.zero]) prop
    let nil : Expr := .app (.const 1 [.zero]) prop
    let cons : Expr := Families.apps (.const 2 [.zero]) [prop,point,nil]
    let motive : Expr := .lam listType (.sort one)
    let minor : Expr := .lam prop (.lam listType (.lam (.sort one) (.bvar 0)))
    let arguments : List Expr := [prop,motive,prop,minor]
    let recursor : Expr := .const 3 [.succ one,.zero]
    let computed : Expr := Families.apps recursor (arguments ++ [cons])
    let recursiveCall : Expr := Families.apps recursor (arguments ++ [nil])
    let declaration : Point := ⟨4,.str .anonymous "listFoldType",0,computed,.definition point⟩
    let listAt (i : Nat) : Expr := .app (.const 0 [.param 0]) (.bvar i)
    let parameter : Expr := .sort (.succ (.param 0))
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (nilCtor consCtor : Families.Constructor),
      h.declarations = [.point declaration,.family b] ∧ b.members = [m] ∧
      b.numParams = 1 ∧ b.numUniverses = 1 ∧ b.recursive = true ∧ b.large = true ∧
      m.numIndices = 0 ∧ m.former.index = 0 ∧ m.recursor.index = 3 ∧
      m.former.type = .pi parameter parameter ∧
      m.ctors = [nilCtor,consCtor] ∧ nilCtor.index = 1 ∧ consCtor.index = 2 ∧
      nilCtor.type = .pi parameter (listAt 0) ∧
      consCtor.type = .pi parameter (.pi (.bvar 0) (.pi (listAt 1) (listAt 2))) ∧
      (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 computed recursiveCall ∧ Core.Red Γ.1 Γ.2 recursiveCall prop :=
  UserListElimination.witness

theorem functionFieldEliminationWitness :
    let tag : Expr := .const 0 []
    let left : Expr := .const 1 []
    let tree : Expr := .const 4 []
    let fieldType : Expr := .pi tag tree
    let motive : Expr := .lam tree (.sort (.succ .zero))
    let minor : Expr := .lam fieldType (.lam tag
      (.lam (.pi tag (.sort (.succ .zero))) (.app (.bvar 0) (.bvar 1))))
    let recursor : Expr := .const 6 [.succ (.succ .zero)]
    let compute (f : Expr) := Families.apps recursor
      [motive,minor,Families.apps (.const 5 []) [f,left]]
    let recur (f : Expr) := Families.apps recursor [motive,minor,.app f left]
    let type : Expr := .pi fieldType (.pi (compute (.bvar 0)) (recur (.bvar 1)))
    let body : Expr := .lam fieldType (.lam (compute (.bvar 0)) (.bvar 0))
    let declaration : Point := ⟨7,.str .anonymous "treeFieldId",0,type,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (tagBlock b : Families.Block)
      (tagMember m : Families.Member) (tagLeft tagRight ctor : Families.Constructor),
      h.declarations = [.point declaration,.family b,.family tagBlock] ∧
      tagBlock.members = [tagMember] ∧ tagMember.ctors = [tagLeft,tagRight] ∧
      tagMember.former.index = 0 ∧ tagMember.former.type = .sort (.succ .zero) ∧
      tagLeft.index = 1 ∧ tagRight.index = 2 ∧ tagLeft.type = tag ∧ tagRight.type = tag ∧
      b.members = [m] ∧ m.ctors = [ctor] ∧ b.recursive = true ∧
      m.former.index = 4 ∧ m.former.type = .sort (.succ .zero) ∧
      m.recursor.index = 6 ∧ ctor.index = 5 ∧
      ctor.type = .pi fieldType (.pi tag tree) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (compute (.fvar 0 fieldType)) (recur (.fvar 0 fieldType)) :=
  FunctionFieldElimination.witness

theorem userRecursiveIndexedWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let le (a b : Expr) : Expr := .app (.app (.const 4 []) a) b
    let reflZ : Expr := .app (.const 5 []) Z
    let stepZZ : Expr := .app (.app (.app (.const 6 []) Z) Z) reflZ
    let motive : Expr := .lam N (.lam (le Z (.bvar 0)) (le Z Z))
    let stepMinor : Expr := .lam N (.lam (le Z (.bvar 0)) (.lam (le Z Z) (.bvar 0)))
    let body : Expr := Families.apps (.const 7 []) [Z,motive,reflZ,stepMinor,.app S Z,stepZZ]
    let d : Point := ⟨8,.str .anonymous "leRefl",0,le Z Z,.theoremDecl body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (peano b : Families.Block) (pm m : Families.Member)
      (zero succ refl step : Families.Constructor),
      h.declarations = [.point d,.family b,.family peano] ∧
      peano.recursive = true ∧ peano.members = [pm] ∧ pm.ctors = [zero,succ] ∧
      pm.former.index = 0 ∧ pm.former.type = .sort (.succ .zero) ∧
      zero.index = 1 ∧ zero.type = N ∧ succ.index = 2 ∧ succ.type = .pi N N ∧
      canonical h.declarations 0 = none ∧
      b.recursive = true ∧ b.numUniverses = 0 ∧ b.numParams = 1 ∧ b.large = false ∧
      b.members = [m] ∧ m.numIndices = 1 ∧ m.ctors = [refl,step] ∧
      m.former.index = 4 ∧ refl.index = 5 ∧ step.index = 6 ∧ m.recursor.index = 7 ∧
      refl.numFields = 0 ∧ step.numFields = 2 ∧
      m.former.type = .pi N (.pi N (.sort .zero)) ∧
      refl.type = .pi N (le (.bvar 0) (.bvar 0)) ∧
      step.type = .pi N (.pi N (.pi (le (.bvar 1) (.bvar 0)) (le (.bvar 2) (.app S (.bvar 1))))) ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      (∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .ordinary body reduct ∧
        Core.Red Γ.1 Γ.2 reduct reflZ) :=
  PeanoLEExample.witness

theorem reservedListWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (nil cons : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [nil,cons] ∧
      b.numParams = 1 ∧ b.numUniverses = 1 ∧ b.recursive = true ∧
      canonical h.declarations m.former.index = some ConLeche.listName ∧
      canonical h.declarations nil.index = some ConLeche.listNilName ∧
      canonical h.declarations cons.index = some ConLeche.listConsName ∧
      Γ.1.stringAddress nil.index = some .listNil ∧ Γ.1.stringAddress cons.index = some .listCons ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by
  obtain ⟨Γ,h,b,m,nil,cons,decls,members,ctors,params,universes,recursive,name,former,low,high,nilPin,consPin⟩ :=
    ReservedList.witness
  have covered : ∀ d ∈ h.declarations, Covered d := by
    rw [decls]
    intro d mem
    obtain rfl := List.mem_singleton.mp mem
    exact .inr (.inr ⟨recursive,m,members ▸ .head _,.inr name⟩)
  have standard : StandardAxiomsOnly h.declarations := by
    intro later p prior eq _
    have mem : Declaration.point p ∈ h.declarations := eq ▸ List.mem_append_right _ (.head _)
    rw [decls] at mem
    cases List.mem_singleton.mp mem
  exact ⟨Γ,h,b,m,nil,cons,decls,members,ctors,params,universes,recursive,former,low,high,nilPin,consPin,
    covered,coveredSoundnessStandard V Γ h covered standard⟩

theorem reservedNatAddWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natAddName ∧
      canonical h.declarations p.index = some ConLeche.natAddName ∧
      Γ.1.natOpClass p.index = 1 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 2) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by
  let h : Admitted NatAddWitness.addContext :=
    ⟨NatAddWitness.addPrior,NatAddWitness.reachesAdd NatAddWitness.goStep⟩
  exact ⟨_,h,NatAddPoint.addPoint,.head _,rfl,by decide,rfl,NatAddWitness.addCovered,
    NatAddPoint.reducesOneOne NatAddWitness.helperContext,NatAddWitness.addModel NatAddWitness.goStep⟩

/-- An admitted source history containing the protected Nat.ble, with literal reductions to both
Bool constructors and a model of its constants. -/
theorem reservedNatBleWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natBleName ∧
      canonical h.declarations p.index = some ConLeche.natBleName ∧
      Γ.1.natOpClass p.index = 9 ∧ Γ.1.boolCtorAddress 17 = some true ∧
      Γ.1.boolCtorAddress 16 = some false ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 2)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 0) (.natLit 0)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 1)) (.const 16 []) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  NatBleWitness.reservedNatBleWitness V

/-- The exact Nat.beq point in a covered history, with both Boolean results. -/
theorem reservedNatBeqWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natBeqName ∧
      canonical h.declarations p.index = some ConLeche.natBeqName ∧
      Γ.1.natOpClass p.index = 8 ∧ Γ.1.boolCtorAddress 17 = some true ∧
      Γ.1.boolCtorAddress 16 = some false ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 1)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 0) (.natLit 0)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 2)) (.const 16 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 1)) (.const 16 []) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  NatBeqWitness.reservedNatBeqWitness V

/-- The exact Nat.mul point in a covered history, reducing 1 * 1. -/
theorem reservedNatMulWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natMulName ∧
      canonical h.declarations p.index = some ConLeche.natMulName ∧
      Γ.1.natOpClass p.index = 3 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  NatMulWitness.reservedNatMulWitness V

/-- The exact Nat.pow point, reducing 2 to the zero power in a covered history. -/
theorem reservedNatPowWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natPowName ∧
      canonical h.declarations p.index = some ConLeche.natPowName ∧
      Γ.1.natOpClass p.index = 7 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 0)) (.natLit 1) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  NatPowWitness.reservedNatPowWitness V

/-- The exact Nat.sub point, with ordinary and truncated literal reductions. -/
theorem reservedNatSubWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natSubName ∧
      canonical h.declarations p.index = some ConLeche.natSubName ∧
      Γ.1.natOpClass p.index = 2 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 1)) (.natLit 1) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 2)) (.natLit 0) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  NatSubWitness.reservedNatSubWitness V

theorem reservedNatLiteralWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let motive : Expr := .lam N N
    let pred : Expr := .lam N (.lam N (.bvar 1))
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) Z) pred) (.natLit 2)
    let d : Point := ⟨4,.str .anonymous "predTwo",0,N,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      (∀ e ∈ h.declarations, Covered e) ∧
      Core.Check Γ.1 Γ.2 (.natLit 2) N ∧ Core.Recursive.Full Γ.1 Γ.2 (.infer (.natLit 2) N) ∧
      Core.Red Γ.1 Γ.2 (.natLit 0) Z ∧
      Core.Red Γ.1 Γ.2 (.natLit 2) (.app S (.natLit 1)) ∧
      Core.Red Γ.1 Γ.2 (.app S (.natLit 1)) (.natLit 2) ∧
      (∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .succ body reduct ∧
        Core.Red Γ.1 Γ.2 reduct (.natLit 1)) := by
  open NaturalLiteral in
  refine ⟨afterPred,⟨_,reachesPred⟩,_,rfl,?_,?_,?_,?_,
    checkLiteral columnsAfter 2 boundedTwo,inferLiteral columnsAfter 2 boundedTwo,
    zeroLaw columnsAfter,succLawTwo columnsAfter,packTwo columnsAfter,⟨_,usesIotaSucc,reduceFired⟩⟩
  · decide
  · decide
  · decide
  · intro e mem
    change e ∈ [.point predPoint,.family Core.Families.Example.Natural.block] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl
    · exact fun off => False.elim ((by decide : predPoint.name ∉ Reserved.protectedNames) off)
    · exact .inr (.inr ⟨rfl,Core.Families.Example.Natural.member,.head _,.inl rfl⟩)

/-- A single-constructor recursive Prop family can eliminate into Type.
The recursive field points to an earlier-accessibility proof for each
possible predecessor. The chosen relation is constantly false. -/
theorem nonLiteralSuccessorIotaWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let motive : Expr := .lam N N
    let pred : Expr := .lam N (.lam N (.bvar 1))
    let major : Expr := .app S (.natLit 1)
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) Z) pred) major
    let d : Point := ⟨4,.str .anonymous "predSuccOne",0,N,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      (∀ e ∈ h.declarations, Covered e) ∧
      (∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .succ body reduct ∧
        Core.Red Γ.1 Γ.2 reduct (.natLit 1)) :=
  NaturalAxiomMajor.nonLiteralSuccessorIotaWitness

theorem naturalAxiomWitness (V : Type _) [ConLeche.SetTheory V] :
    let N : Expr := .const 0 []
    let d : Point := ⟨4,.str .anonymous "n",0,N,.axiomDecl⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      (∀ e ∈ h.declarations, Covered e) ∧
      AxiomHypothesis V h.declarations :=
  NaturalAxiomMajor.naturalAxiomWitness V

theorem recursivePropLargeEliminationWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let prop : Expr := .sort .zero
    let one : Level := .succ .zero
    let falseProp : Expr := .pi prop (.bvar 0)
    let acc (i : Expr) := Expr.app (.const 4 []) i
    let fieldType : Expr := .pi N (.pi falseProp (acc (.bvar 1)))
    let field : Expr := .lam N (.lam falseProp (.app (.bvar 0) (acc (.bvar 1))))
    let motive : Expr := .lam N (.lam (acc (.bvar 0)) (.sort one))
    let minor : Expr := .lam N (.lam fieldType (.lam (.pi N (.pi falseProp (.sort one))) prop))
    let major : Expr := Families.apps (.const 5 []) [Z,field]
    let computed : Expr := Families.apps (.const 6 [.succ one]) [motive,minor,Z,major]
    let declaration : Point := ⟨7,.str .anonymous "accLarge",0,computed,.definition falseProp⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (peano b : Families.Block)
      (pm m : Families.Member) (zero succ ctor : Families.Constructor),
      h.declarations = [.point declaration,.family b,.family peano] ∧
      peano.recursive = true ∧ peano.members = [pm] ∧ pm.ctors = [zero,succ] ∧
      pm.former.index = 0 ∧ pm.former.type = .sort one ∧
      zero.index = 1 ∧ zero.type = N ∧ succ.index = 2 ∧ succ.type = .pi N N ∧
      b.numParams = 0 ∧ b.numUniverses = 0 ∧ b.recursive = true ∧ b.large = true ∧
      b.members = [m] ∧ m.ctors = [ctor] ∧ m.numIndices = 1 ∧ ctor.numFields = 2 ∧
      m.former.index = 4 ∧ ctor.index = 5 ∧ m.recursor.index = 6 ∧
      m.former.type = .pi N prop ∧ ctor.type = .pi N (.pi fieldType (acc (.bvar 1))) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 computed prop := AccLargeElimination.witness

/-- A binary tree's node equation supplies two recursive calls as the
domain and codomain of a computed function type used in admission. -/
theorem binaryTreeEliminationWitness :
    let tree : Expr := .const 0 []
    let leaf : Expr := .const 1 []
    let node (a b : Expr) := Families.apps (.const 2 []) [a,b]
    let prop : Expr := .sort .zero
    let one : Level := .succ .zero
    let motive : Expr := .lam tree (.sort one)
    let minor : Expr := .lam tree (.lam tree (.lam (.sort one) (.lam (.sort one) (.pi (.bvar 1) (.bvar 1)))))
    let call (major : Expr) := Families.apps (.const 3 [.succ one]) [motive,prop,minor,major]
    let right : Expr := node leaf leaf
    let computed : Expr := call (node leaf right)
    let declaration : Point := ⟨4,.str .anonymous "treeFoldType",0,computed,.definition
      (.lam prop (.lam prop (.bvar 1)))⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block)
      (m : Families.Member) (tip branch : Families.Constructor),
      h.declarations = [.point declaration,.family b] ∧
      b.numParams = 0 ∧ b.numUniverses = 0 ∧ b.recursive = true ∧ b.large = true ∧
      b.members = [m] ∧ m.ctors = [tip,branch] ∧ m.numIndices = 0 ∧
      m.former.index = 0 ∧ tip.index = 1 ∧ branch.index = 2 ∧ m.recursor.index = 3 ∧
      tip.numFields = 0 ∧ branch.numFields = 2 ∧
      m.former.type = .sort one ∧ tip.type = tree ∧ branch.type = .pi tree (.pi tree tree) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 computed (.pi (call leaf) (call right)) ∧
      Core.Red Γ.1 Γ.2 (call leaf) prop ∧
      Core.Red Γ.1 Γ.2 (call right) (.pi (call leaf) (call leaf)) := BinaryTreeElimination.witness

theorem reservedNatShiftLeftWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natShiftLeftName ∧
      canonical h.declarations p.index = some ConLeche.natShiftLeftName ∧
      Γ.1.natOpClass p.index = 13 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Primitive.app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 2) ∧
      Core.Red Γ.1 Γ.2 (Primitive.app₂ p.index (.natLit 0) (.natLit (2^48))) (.natLit 0) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  NatShiftWitness.reservedNatShiftLeftWitness V

end VLean.TermAdmission
