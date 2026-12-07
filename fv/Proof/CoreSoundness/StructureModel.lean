import Proof.CoreSoundness.FamilyInduction
import Proof.CoreSoundness.ProjectionTyping
import Spec.CoreSoundness.Agreements.Structure
import Spec.CoreSoundness.Agreements.Projection
import Proof.CoreSoundness.WitnessData.FamilyFacts
import Proof.CoreSoundness.QuotientLift
import ConLeche.Model.Fold
set_option autoImplicit false
namespace VLean.CoreSoundness.StructureModel
open ConLeche ConLeche.SetTheory ConLeche.SetModel ConLeche.Model ConLeche.Sem
def familyName : Name := .num .anonymous 10
def ctorName : Name := .num .anonymous 9
def fieldType : ConLeche.Expr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
def family : ConstantInfo := .indInfo ⟨familyName,[],.sort (.succ .zero)⟩ {eta := true}
def ctor : ConstantInfo := .ctorInfo ⟨ctorName,[],.forallE fieldType (.const familyName [])⟩ 0 1 familyName
def table : ProjTable := ⟨familyName,[],0,ctorName,1,#[fieldType]⟩
def decls := (Env.empty.consC family).consC ctor
def target : Env := ⟨decls.consts,[table]⟩

private theorem fieldTy {V : Type _} [SetTheory V] (M : Name → List Nat → V) (φ : Name → Nat)
    (σ ρ : Nat → V) : WellDenotedTy M φ σ ρ fieldType ∧ pt ∈ˢ eval M φ σ ρ fieldType := by
  refine ⟨⟨?_,IsTy_piV⟩,?_⟩
  · exact ⟨trivial,IsTy_univ 0,fun P hp =>
      ⟨trivial,IsTy_of_mem_univ hp,fun _ _ => trivial,fun _ _ => IsTy_of_mem_univ hp⟩,fun _ _ => IsTy_piV⟩
  · apply pt_mem_piV_of_ty V _ (fun _ _ => IsTy_piV)
    intro P hp
    apply pt_mem_piV_of_ty V _ (fun _ _ => IsTy_of_mem_univ hp)
    intro x hx
    exact (mem_univ_zero hp hx) ▸ hx

private theorem headWF : EnvWF (Env.empty.consC family) := by
  refine EnvWF.cons (c := family) (by decide) ?_ ?_ ?_ ?_ ?_
  · exact ⟨fun _ h => (nomatch h),fun _ h => (nomatch h),fun _ h => (nomatch h),
      fun _ h => (nomatch h),fun _ h => (nomatch h),fun _ h => nomatch h⟩
  · exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ h => (nomatch h),fun _ _ _ _ _ h => nomatch h⟩
  · rintro _ _ h; cases h; decide
  · exact CtorWF.of_not_ctor fun _ _ _ _ h => nomatch h
  · exact RuleWF.of_not_rec fun _ _ _ _ _ h => nomatch h

private theorem declWF : EnvWF decls := by
  refine EnvWF.cons (c := ctor) (by decide) headWF ?_ ?_ ?_ ?_
  · exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ h => (nomatch h),fun _ _ _ _ _ h => nomatch h⟩
  · exact IndWF.of_not_ind fun _ _ h => nomatch h
  · exact CtorWF.of_head (us := []) rfl
  · exact RuleWF.of_not_rec fun _ _ _ _ _ h => nomatch h

private theorem headData : TableHead decls table :=
  ⟨by decide,by decide,by decide,⟨_,_,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

private theorem tableWF : TableWF decls table := by
  refine ⟨rfl,rfl,?_⟩
  intro i b h
  cases i with
  | zero => change some fieldType = some b at h; cases h; exact ⟨rfl,rfl,rfl,rfl⟩
  | succ i => have : i+1 ≥ table.bodies.size := by change i+1 ≥ 1; omega
              rw [Array.getElem?_eq_none this] at h; cases h

private theorem modelDecls (V : Type _) [SetTheory V] :
    ∃ m : EnvModel V decls, m.M familyName [] = unitSet ∧ ∀ us, m.M ctorName us = pt := by
  let m₀ : EnvModel V Env.empty := EnvModel.empty
  let L : List Nat → V := fun _ => unitSet
  have fresh : Env.empty.find? family.name = none := rfl
  have ty : ConstTy (MWith m₀.M family.name L) family := by
    intro vals _
    rw [MWith_self]
    exact ⟨⟨trivial,IsTy_univ 1⟩,unitSet_mem_univ 1⟩
  obtain ⟨m,hm,hl⟩ := harvestCons m₀ (c₀ := family) L fresh headWF (by decide)
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) ty
    (fun _ _ _ h => nomatch h)
    (by intro n _ c found; rw [Env.consC,Env.find?_cons] at found; split at found <;> cases found)
    (ownedLawsS_fresh m₀ fresh headWF (by decide) (by decide) (fun _ _ _ _ _ h => nomatch h))
    (fun _ h => by cases h)
  let K : List Nat → V := fun _ => pt
  let M := MWith m.M ctor.name K
  have freshK : (Env.empty.consC family).find? ctor.name = none := rfl
  have hs : M familyName [] = unitSet := by
    change MWith m.M ctor.name K familyName [] = unitSet
    rw [MWith_ne _ _ (by decide : familyName ≠ ctor.name),hm]
    change MWith m₀.M family.name L family.name [] = _
    rw [MWith_self]
  have kt : ConstTy M ctor := by
    intro vals _
    have ht := fieldTy M (Level.assign [] vals) σ₀ ρ₀
    have mk : M ctor.name vals = pt := by simp [M,K]
    rw [mk]
    refine ⟨⟨⟨ht.1.1,ht.1.2,fun _ _ => trivial,fun _ _ => ?_⟩,IsTy_piV⟩,?_⟩
    · change IsTy (M familyName []); rw [hs]; exact IsTy_of_mem_univ (unitSet_mem_univ 0)
    · change pt ∈ˢ piV _ (fun _ => M familyName [])
      rw [hs]
      exact pt_mem_piV_of_ty V (fun _ _ => pt_mem_unitSet)
        (fun _ _ => IsTy_of_mem_univ (unitSet_mem_univ 0))
  refine ⟨m.consS declWF (agreeOn_MWith K freshK) kt (fun _ _ _ h => nomatch h)
    (CtorArity.of_val (fun _ _ => by simp [K]))
    (envLawsS_valueKind m freshK (by decide) (fun _ _ _ _ _ h => nomatch h) ?_
      (ownedLawsS_fresh m freshK declWF (by decide) (by decide) (fun _ _ _ _ _ h => nomatch h)))
    (fun _ h => by rw [hl] at h; cases h),hs,fun us => ?_⟩
  · intro n _ c found
    change ({consts := [ctor,family],tables := []} : Env).find? n = _ at found
    rw [Env.find?_cons] at found; split at found
    · cases found
    · rw [Env.find?_cons] at found; split at found <;> cases found
  · change MWith m.M ctor.name K ctor.name us = _
    rw [MWith_self]

private theorem lookup {T : Name} {tbl : ProjTable} (h : target.findTable? T = some tbl) :
    tbl = table ∧ T = familyName := by
  obtain ⟨mem,name,_⟩ := Env.findTable?_mem h
  have eq : tbl = table := List.mem_singleton.mp mem
  subst tbl
  exact ⟨rfl,name.symm⟩

theorem modeled (V : Type _) [SetTheory V] : Nonempty (EnvModel V target) := by
  obtain ⟨m,hs,hk⟩ := modelDecls V
  have tower (φ : Name → Nat) : TowerOk target m.M φ := by
    constructor
    · intro T tbl h
      obtain ⟨rfl,rfl⟩ := (lookup h).imp Eq.symm Eq.symm
      refine ⟨⟨_,_,rfl,rfl⟩,?_⟩
      intro cv caps found us hu
      have : us = [] := List.length_eq_zero_iff.mp hu
      subst us
      have member (ts : List V) (x : V) (len : ts.length = table.numParams)
          (hx : x ∈ˢ appList (m.M familyName []) ts) : x = pt := by
        cases List.length_eq_zero_iff.mp len
        exact mem_unitSet_iff.mp (hs ▸ hx)
      constructor
      · intro ts x len _ hx
        rw [member ts x len hx]
        change pt = appList (m.M ctorName []) _
        rw [hk,appList_pt]
      · intro _ _ _ _ _ _ ts x len _ hx hn
        exact (hn (member ts x len hx)).elim
    · intro T i entry found
      obtain ⟨tbl,tab,hi,rfl⟩ := Env.findProj?_some found
      obtain ⟨rfl,rfl⟩ := (lookup tab).imp Eq.symm Eq.symm
      change i < 1 at hi
      have : i = 0 := by omega
      subst i
      refine ⟨rfl,rfl,by decide,⟨_,_,rfl,rfl⟩,_,_,rfl,rfl,?_⟩
      intro us hu
      cases List.length_eq_zero_iff.mp hu
      constructor
      · intro vs x len _ _ hx _
        cases List.length_eq_zero_iff.mp len
        change x ∈ˢ m.M familyName [] at hx
        rw [hs] at hx
        obtain rfl := mem_unitSet_iff.mp hx
        have point : SigmaOk (pt : V) :=
          ⟨0,0,unitSet,fun _ => unitSet,pt_mem_sigma pt_mem_unitSet pt_mem_unitSet,
            unitSet_mem_univ 0,fun _ _ => unitSet_mem_univ 0⟩
        refine ⟨⟨point,by change SigmaOk (ssnd (pt : V)); rwa [ssnd_pt]⟩,?_,?_⟩
        · exact (fieldTy m.M φ _ _).1
        · rw [field_pt]; exact (fieldTy m.M φ _ _).2
      · intro ys _ _ _ hn
        exfalso; apply hn
        change field 1 (appList (m.M ctorName []) ys) = pt
        rw [hk,appList_pt,field_pt]
  exact ⟨{ wf := declWF.pushTable tableWF
           M := m.M
           const_ty := m.const_ty
           defn := m.defn
           ctor_arity := m.ctor_arity
           lfpBlocks := m.lfpBlocks
           lfp_ok := m.lfp_ok
           laws := { m.laws with proj_ok := Verify.ProjOkT.pushTable m.laws.proj_ok headData
                                 tower_ok := tower } }⟩

open VLean.Core VLean.Core.Examples
def source : Environment := { Examples.natEnv with
  natAddress := fun _ => false
  constType := fun c ar t p => ar = 0 ∧ p = 2 ∧
    ((c = 10 ∧ t = typeSort) ∨ (c = 9 ∧ t = .pi (.pi propSort (.pi (.bvar 0) (.bvar 1))) (.const 10 []))) }

def names : Names := ⟨fun i => .num .anonymous i,fun i => .num .anonymous i⟩

theorem agrees : EnvironmentAgreement source names target := by
  constructor
  · intro _ _ _ k cls _ _; change (0 : Nat) = k at cls; omega
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · rintro _ _ _ _ ⟨h,_⟩; cases h
  · intro _ _ _ h; cases h
  · rintro _ _ _ _ ⟨rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨family,rfl,rfl,.nil,rfl⟩
    · exact ⟨ctor,rfl,rfl,.nil,rfl⟩
  · intro _ _ _ _ _ _ h; contradiction

theorem projectionFacts : ProjectionAgreement rowDeclarations.toDeclarations names target := by
  constructor
  rintro _ _ _ _ _ _ _ ⟨rfl,rfl,_⟩ ⟨_,rfl,rfl,_⟩
  exact ⟨table,rfl,rfl,rfl,rfl,rfl⟩

theorem projects : ProjectionReduction source rowDeclarations.toDeclarations .field
    (.proj 10 0 (.app (.const 9 []) (.fvar 0 (.pi propSort (.pi (.bvar 0) (.bvar 1))))))
    (.fvar 0 (.pi propSort (.pi (.bvar 0) (.bvar 1)))) := by
  apply ProjectionReduction.red_proj (step := Or.inl rfl)
  · apply fieldView.mpr
    refine ⟨9,0,1,2,0,[],[.fvar 0 (.pi propSort (.pi (.bvar 0) (.bvar 1)))],⟨rfl,rfl,rfl,rfl⟩,by decide,⟨rfl,rfl,rfl⟩,?_,?_,
      ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
    · exact .spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))
    · exact .get_last [] _ _ rfl
  · exact ⟨rfl,rfl⟩

theorem structureFacts : StructureAgreement rowDeclarations.toDeclarations names target := by
  constructor
  rintro _ _ ⟨rfl,_⟩ cv caps h
  change some family = some (.indInfo cv caps) at h
  cases h
  rfl

theorem compares : StructureEquality source rowDeclarations.toDeclarations .struct
    (.fvar 0 (.const 10 [])) (.app (.const 9 []) (.proj 10 0 (.fvar 0 (.const 10 [])))) true := by
  let ty := VLean.Expr.const 10 []
  let a := VLean.Expr.fvar 0 ty
  let f := VLean.Expr.proj 10 0 a
  let ct := VLean.Expr.pi (.pi propSort (.pi (.bvar 0) (.bvar 1))) ty
  have ah : Spine a a [] := .spine_head _ (fun _ _ h => nomatch h)
  have bs : Spine (.app (.const 9 []) f) (.const 9 []) [f] :=
    .spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))
  have inf : Infer source (.const 9 []) ct := .infer_const 9 0 2 [] ct ct rfl
    ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩
  apply StructureEquality.defeq_struct a _ ty ty ty 10 9 [] [] [f] true true
  · exact ⟨a,[],ah,trivial⟩
  · exact ⟨bs,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,2,⟨rfl,rfl,rfl,rfl⟩⟩
  · exact .infer_fvar _ _ ⟨rfl,rfl⟩
  · exact .infer_app _ _ ct _ ty _ inf (.inl rfl) (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  · exact fun h => (h rfl).elim
  · exact .eta_fields_snoc [] _ .eta_fields_nil (fun _ => rfl) (fun h => (h rfl).elim)
  · exact .normal_stuck _ _ true (.inr rfl) (.stuck_fvar _ _ _ [] rfl ah)
  · exact .normal_shape _ _ (.inr rfl) (.shape_const _ _ _ _ bs rfl (by decide) (by decide))
  · exact .inl rfl
  · exact .spine_head _ (fun _ _ h => nomatch h)
  · rfl
  · exact ⟨rfl,rfl,.inr rfl⟩

theorem bodiesAgree : ProjectionBodiesAgree rowDeclarations.toDeclarations names target := by
  rintro _ _ _ _ _ _ ⟨rfl,rfl,_⟩ ⟨_,rfl,_,_,rfl⟩ ⟨_,_,rfl,rfl⟩ tbl cv np nf T found ck
  obtain ⟨rfl,_⟩ := lookup found
  change some ctor = _ at ck
  cases ck
  intro i hi us ps x hu hp _ _ a b residual
  obtain rfl : i = 0 := by omega
  obtain rfl : us = [] := List.length_eq_zero_iff.mp hu
  obtain rfl : ps = [] := List.length_eq_zero_iff.mp hp
  change some (.forallE fieldType (.const familyName []) : ConLeche.Expr) = some (.forallE a b) at residual
  cases residual
  exact ConLeche.Expr.instantiateList_eq_self (by decide : fieldType.looseBVarsBounded 0 = true)

theorem typesProjection (full : Bool) : ProjectionTyping source rowDeclarations.toDeclarations full
    (.proj 10 0 (.fvar 0 (.const 10 []))) (.pi propSort (.pi (.bvar 0) (.bvar 1))) := by
  let f := VLean.Expr.pi propSort (.pi (.bvar 0) (.bvar 1))
  let t := VLean.Expr.const 10 []
  let kt := VLean.Expr.pi f t
  have st : Infer source t typeSort := .infer_const 10 0 2 [] typeSort typeSort rfl
    ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩
  have row {typing : VLean.Expr → VLean.Expr → Prop} (ht : typing (.fvar 0 t) t) :
      ProjectionTypeRow source rowDeclarations.toDeclarations typing 10 0 (.fvar 0 t) f := by
    exact ⟨t,t,kt,kt,typeSort,9,1,2,0,2,0,[],[],[],.succ .zero,rfl,by decide,⟨rfl,rfl,rfl⟩,
      .spine_head _ (fun _ _ h => nomatch h),rfl,.linsts_skip _ _ rfl rfl,ht,
      .inl rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩,
      .proj_result_data _ _ ⟨typeSort,.succ .zero,st,.inl rfl,rfl⟩ .proj_cursor_nil,
      .linst_skip _ _ rfl rfl,⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩,.pi_tail_nil _,rfl⟩
  cases full with
  | false => exact .infer_proj _ _ _ _ (ProjectionProof.ofPlain (row (.infer_fvar _ _ ⟨rfl,rfl⟩))) ⟨rfl,rfl⟩
  | true => exact .check_proj _ _ _ _ (ProjectionProof.ofPlain (row (.check_fvar _ _ ⟨rfl,rfl⟩))) ⟨rfl,rfl⟩

end VLean.CoreSoundness.StructureModel
