import Spec.Rules.Families.NestedPublicReadings
import Proof.Families.NestedPublicCompareCertificate

/-! Finite positive iota readings. The annotation function is the already
authenticated source column; the target identity interpretation is proved
separately. These functions read syntax and stored constructors only. -/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicIotaCertificate
open VLean.Core.Families.Nested.PublicCheck

def annotationEqAtB (ann : Nat → Option Nat) : Nat → ConLeche.Expr → ConLeche.Expr → Bool
  | 0, s, c => s.lvlEq c
  | fuel + 1, s, c => s.lvlEq c ||
      match c with
      | .app (.const (.num .anonymous slot) [_u]) a =>
        ann slot == some 1 && annotationEqAtB ann fuel s a
      | .app (.app (.const (.num .anonymous slot) [_u]) a) _ =>
        ann slot == some 2 && annotationEqAtB ann fuel s a
      | _ => false

theorem annotationEqAtB_sound (ann : Nat → Option Nat) :
    ∀ fuel s c, annotationEqAtB ann fuel s c = true → AnnotationEqAt ann s c
  | 0, s, c, h => .levels s c h
  | fuel + 1, s, c, h => by
    simp only [annotationEqAtB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact .levels s c h
    · split at h <;> try contradiction
      · next slot u a =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact .unary s a slot u h.1 (annotationEqAtB_sound ann fuel s a h.2)
      · next slot u a x =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact .binary s a x slot u h.1 (annotationEqAtB_sound ann fuel s a h.2)

def annotationListAtB (ann : Nat → Option Nat) (fuel : Nat)
    (ss cs : List ConLeche.Expr) : Bool :=
  ss.length == cs.length && ss.zipIdx.all fun q =>
    match cs[q.2]? with
    | some c => annotationEqAtB ann fuel q.1 c
    | none => false

theorem annotationListAtB_sound {ann : Nat → Option Nat} {fuel : Nat} {ss cs : List ConLeche.Expr}
    (h : annotationListAtB ann fuel ss cs = true) : AnnotationListAt ann ss cs := by
  simp only [annotationListAtB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_⟩
  intro i s c hs hc
  have hit := h.2 (s, i) (List.mk_mem_zipIdx_iff_getElem?.mpr hs)
  simp only [hc] at hit
  exact annotationEqAtB_sound ann fuel s c hit

def paramsAnnotationAtB (ann : Nat → Option Nat) (fuel : Nat)
    (cvj : ConLeche.ConstantVal) (np : Nat) (cv : ConLeche.ConstantVal) (rl : ConLeche.RecRule) : Bool :=
  match cv.type.stripPis np,
      (cvj.type.instantiateLevelParams cvj.levelParams (rl.ctorLevels cvj.levelParams)).stripPis np with
  | some (rd, _), some (pd, _) => annotationListAtB ann fuel rd pd
  | _, _ => false

theorem paramsAnnotationAtB_sound {ann : Nat → Option Nat} {fuel : Nat}
    {cvj : ConLeche.ConstantVal} {np : Nat} {cv : ConLeche.ConstantVal} {rl : ConLeche.RecRule}
    (h : paramsAnnotationAtB ann fuel cvj np cv rl = true) : ParamsAnnotationAt ann cvj np cv rl := by
  unfold paramsAnnotationAtB at h
  cases hr : cv.type.stripPis np with
  | none => simp [hr] at h
  | some rd =>
    cases hp : (cvj.type.instantiateLevelParams cvj.levelParams
        (rl.ctorLevels cvj.levelParams)).stripPis np with
    | none => simp [hr, hp] at h
    | some pd =>
      obtain ⟨rd, r⟩ := rd
      obtain ⟨pd, p⟩ := pd
      rw [hr, hp] at h
      exact ⟨rd, pd, r, p, hr, hp, annotationListAtB_sound h⟩

def iotaRelationAtB (ann : Nat → Option Nat) (fuel : Nat)
    (cvj : ConLeche.ConstantVal) (np : Nat) (cv : ConLeche.ConstantVal) (rl : ConLeche.RecRule)
    (minor ctor : ConLeche.IotaParts) : Bool :=
  minor.idx == ctor.idx && minor.us == ctor.us && minor.params == ctor.params &&
    (ConLeche.listRel ConLeche.Expr.lvlEq minor.fieldDoms ctor.fieldDoms ||
      (rl.fire == .plain && paramsAnnotationAtB ann fuel cvj np cv rl &&
        annotationListAtB ann fuel minor.fieldDoms ctor.fieldDoms))

theorem iotaRelationAtB_sound {ann : Nat → Option Nat} {fuel : Nat}
    {cvj : ConLeche.ConstantVal} {np : Nat} {cv : ConLeche.ConstantVal} {rl : ConLeche.RecRule}
    {minor ctor : ConLeche.IotaParts}
    (h : iotaRelationAtB ann fuel cvj np cv rl minor ctor = true) :
    IotaRelationAt ann cvj np cv rl minor ctor := by
  simp only [iotaRelationAtB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, ?_⟩
  rcases h.2 with plain | annotated
  · exact .inl plain
  · exact .inr ⟨annotated.1.1, paramsAnnotationAtB_sound annotated.1.2,
      annotationListAtB_sound annotated.2⟩

def rulePartsAtB (ann : Nat → Option Nat) (fuel : Nat)
    (find : ConLeche.Name → Option ConLeche.ConstantInfo) (cv : ConLeche.ConstantVal)
    (major pre i : Nat) (rl : ConLeche.RecRule) : Bool :=
  match ConLeche.iotaPartsOf cv major pre i rl, find rl.ctor with
  | some minor, some (.ctorInfo cvj np _ _) =>
    match ConLeche.iotaPartsAt cvj np major pre rl with
    | some ctor => iotaRelationAtB ann fuel cvj np cv rl minor ctor
    | none => false
  | _, _ => false

theorem rulePartsAtB_sound {ann : Nat → Option Nat} {fuel : Nat}
    {find : ConLeche.Name → Option ConLeche.ConstantInfo} {cv : ConLeche.ConstantVal}
    {major pre i : Nat} {rl : ConLeche.RecRule}
    (h : rulePartsAtB ann fuel find cv major pre i rl = true) :
    RulePartsAt ann find cv major pre i rl := by
  unfold rulePartsAtB at h
  cases hm : ConLeche.iotaPartsOf cv major pre i rl with
  | none => simp [hm] at h
  | some minor =>
    cases hf : find rl.ctor with
    | none => simp [hm, hf] at h
    | some ci =>
      cases ci <;> simp only [hm, hf] at h <;> try contradiction
      case ctorInfo cvj np nf parent =>
        cases hc : ConLeche.iotaPartsAt cvj np major pre rl with
        | none => simp [hc] at h
        | some ctor =>
          rw [hc] at h
          exact ⟨cvj, np, nf, parent, minor, ctor, hm, hf, hc, iotaRelationAtB_sound h⟩

end VLean.FamilySoundness.NestedPublicIotaCertificate
