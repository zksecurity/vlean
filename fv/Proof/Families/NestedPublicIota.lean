import Spec.Rules.Families.NestedPublicReadings
import Proof.Families.NestedAnnotationReadings
import Proof.Families.NestedFinishRename

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicIota
open ConLeche VLean.Core.Families.Nested VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedAnnotationReadings VLean.FamilySoundness.NestedFinishRename
open VLean.FamilySoundness.NestedLiteralRename VLean.FamilySoundness.NestedLiteralFinish

/-- Target interpretation of the prior history's annotation roles. The identity
and its inhabitant are proved from admission, independently of any iota reading. -/
structure AnnotationRoles (annotations : Nat → Option Nat) (r : ConLeche.Name → ConLeche.Name)
    (find : ConLeche.Name → Option ConLeche.ConstantInfo) : Prop where
  unary : ∀ i, annotations i = some 1 →
    (r (PublicCheck.indexNames.constant i) = outParamName ∨
      r (PublicCheck.indexNames.constant i) = semiOutParamName) ∧
    IdentityAt find (r (PublicCheck.indexNames.constant i)) 1
  binary : ∀ i, annotations i = some 2 →
    (r (PublicCheck.indexNames.constant i) = optParamName ∨
      r (PublicCheck.indexNames.constant i) = autoParamName) ∧
    IdentityAt find (r (PublicCheck.indexNames.constant i)) 2

theorem annotationEqAt_rename {ann : Nat → Option Nat} {r : ConLeche.Name → ConLeche.Name}
    {find : ConLeche.Name → Option ConLeche.ConstantInfo} (roles : AnnotationRoles ann r find)
    {s c : ConLeche.Expr} (h : PublicCheck.AnnotationEqAt ann s c) :
    AnnotationEq find (renameExpr r id s) (renameExpr r id c) := by
  induction h with
  | levels c same => exact .levels _ _ (lvlEq_rename r _ c same)
  | unary a i u role inner ih =>
    obtain ⟨name, ident⟩ := roles.unary i role
    simpa [renameExpr, renameLevels_id, renameLevel_id] using AnnotationEq.unary _ _ _ u name ident ih
  | binary a x i u role inner ih =>
    obtain ⟨name, ident⟩ := roles.binary i role
    simpa [renameExpr, renameLevels_id, renameLevel_id] using
      AnnotationEq.binary _ _ (renameExpr r id x) _ u name ident ih

theorem annotationListAt_rename {ann : Nat → Option Nat} {r : ConLeche.Name → ConLeche.Name}
    {find : ConLeche.Name → Option ConLeche.ConstantInfo} (roles : AnnotationRoles ann r find)
    {ss cs : List ConLeche.Expr} (h : PublicCheck.AnnotationListAt ann ss cs) :
    listRel (annEq find) (ss.map (renameExpr r id)) (cs.map (renameExpr r id)) = true := by
  apply listRel_of_annotationEq (by simpa using h.1)
  intro i s c hs hc
  rw [List.getElem?_map] at hs hc
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact annotationEqAt_rename roles (h.2 i a b ha hb)

theorem paramsAnnotationAt_rename {ann : Nat → Option Nat} {r : ConLeche.Name → ConLeche.Name}
    {find : ConLeche.Name → Option ConLeche.ConstantInfo} (roles : AnnotationRoles ann r find)
    {cvj cv : ConLeche.ConstantVal} {np : Nat} {rl : ConLeche.RecRule}
    (h : PublicCheck.ParamsAnnotationAt ann cvj np cv rl) :
    paramsAnnEq find (renameConstantVal r id cvj) np (renameConstantVal r id cv)
      (renameRecRule r id rl) = true := by
  obtain ⟨rd, pd, rest, body, hs, hc, pairs⟩ := h
  have hlev := ctorLevels_rename r rl cvj.levelParams
  simp only [List.map_id, renameLevels_id] at hlev
  unfold paramsAnnEq
  simp only [renameConstantVal, List.map_id, hlev]
  rw [← renameExpr_instantiateLevelParams, renameExpr_stripPis, renameExpr_stripPis, hs, hc]
  exact annotationListAt_rename roles pairs

theorem iotaRelationAt_rename {ann : Nat → Option Nat} {r : ConLeche.Name → ConLeche.Name}
    {find : ConLeche.Name → Option ConLeche.ConstantInfo} (roles : AnnotationRoles ann r find)
    {cvj cv : ConLeche.ConstantVal} {np : Nat} {rl : ConLeche.RecRule} {minor ctor : IotaParts}
    (h : PublicCheck.IotaRelationAt ann cvj np cv rl minor ctor) :
    iotaPartsRel find (renameConstantVal r id cvj) np (renameConstantVal r id cv)
      (renameRecRule r id rl) (renameIotaParts r minor) (renameIotaParts r ctor) = true := by
  obtain ⟨idx, levels, params, fields⟩ := h
  simp only [iotaPartsRel, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, renameIotaParts]
  refine ⟨⟨⟨by rw [idx], by rw [levels]⟩, by rw [params]⟩, ?_⟩
  rcases fields with plain | ⟨fire, pars, doms⟩
  · exact Or.inl (listRel_map _ _ _ _ (fun a b hab => lvlEq_rename r a b hab) _ _ plain)
  · refine Or.inr ⟨⟨?_, paramsAnnotationAt_rename roles pars⟩, annotationListAt_rename roles doms⟩
    simp [renameRecRule, renameRecRuleFire, fire]

theorem rulePartsAt_rename {ann : Nat → Option Nat} {r : ConLeche.Name → ConLeche.Name}
    {find find' : ConLeche.Name → Option ConLeche.ConstantInfo} (roles : AnnotationRoles ann r find')
    (ctors : ∀ c cv np nf parent, find c = some (.ctorInfo cv np nf parent) →
      find' (r c) = some (.ctorInfo (renameConstantVal r id cv) np nf (r parent)))
    {cv : ConLeche.ConstantVal} {major pre i : Nat} {rl : ConLeche.RecRule}
    (h : PublicCheck.RulePartsAt ann find cv major pre i rl) :
    RulePartsLiteral find' (renameConstantVal r id cv) major pre i (renameRecRule r id rl) := by
  obtain ⟨cvj, np, nf, parent, minor, ctor, hm, hf, hc, rel⟩ := h.parts
  refine ⟨renameConstantVal r id cvj, np, nf, r parent,
    renameIotaParts r minor, renameIotaParts r ctor, ?_, ctors _ _ _ _ _ hf, ?_, ?_⟩
  · rw [NestedFinishRename.iotaPartsOf_rename, hm]; rfl
  · rw [NestedFinishRename.iotaPartsAt_rename, hc]; rfl
  · exact iotaRelationAt_rename roles rel

end VLean.FamilySoundness.NestedPublicIota
