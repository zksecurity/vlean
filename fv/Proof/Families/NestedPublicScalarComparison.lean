import Spec.Rules.Families.NestedPublicComparison
import Proof.Families.NestedPublicNormalizationBridge
import Proof.Families.NestedLevelInference
import Proof.Families.NestedWrapperAliasComparison
import Proof.Families.NestedPublicPiComparison

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicScalarComparison
open ConLeche VLean.TermAdmission.PublicRename
open VLean.Core.Families.Nested
open VLean.FamilySoundness.NestedPublicNormalizationBridge
open VLean.FamilySoundness.NestedLiteralRename
open VLean.FamilySoundness.NestedWrapperCompare
open VLean.FamilySoundness.NestedValueAliasComparison
open VLean.FamilySoundness.NestedWrapperAliasComparison
open VLean.FamilySoundness.NestedLevelCompare
open VLean.FamilySoundness.NestedLevelInference
open VLean.FamilySoundness.NestedHeadCompare

theorem levelShape_skel {a b : ConLeche.Expr} (h : PublicCheck.LevelShape a b) :
    ∃ n, Skel n a b := by
  induction h with
  | refl e => exact ⟨0, .refl e⟩
  | sort u v levels => exact ⟨0, .sort levels⟩
  | pi _ _ ih1 ih2 =>
    obtain ⟨n, hn⟩ := ih1
    obtain ⟨m, hm⟩ := ih2
    exact ⟨n + m + 1, .pi hn hm⟩

theorem wrapperAt_renamed {r : Name → Name} {view target : Env}
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    {C u : Name} {S : ConLeche.Expr} (h : PublicCheck.WrapperAt view C u S) :
    ∃ u' S', WrapperDef target (r C) u' S' := by
  obtain ⟨cv, hint, a, b, v, found, params, type⟩ := h
  obtain ⟨cv', value', hint', hit, len, values, safe⟩ := defs C cv _ hint found
  obtain ⟨ci', hitI, lenI, typeI⟩ := types C _ found
  rw [hit] at hitI
  cases hitI
  have len1 : cv'.levelParams.length = 1 := by simpa [params] using len
  obtain ⟨u', par'⟩ : ∃ u', cv'.levelParams = [u'] := by
    cases hp : cv'.levelParams with
    | nil => simp [hp] at len1
    | cons x xs =>
      have hxs : xs = [] := by simpa [hp] using len1
      exact ⟨x, by simp [hp, hxs]⟩
  have body := values [ConLeche.Level.param u'] (by simp [params])
  have self (t : ConLeche.Expr) : t.instantiateLevelParams [u'] [.param u'] = t := by
    simpa using ConLeche.Expr.instantiateLevelParams_self [u'] t
  rw [par', self] at body
  have typ := typeI [ConLeche.Level.param u'] (by simp [ConstantInfo.toConstantVal, params])
  change cv'.type.instantiateLevelParams cv'.levelParams [ConLeche.Level.param u'] = renameExpr r id (cv.type.instantiateLevelParams cv.levelParams [ConLeche.Level.param u']) at typ
  rw [par', self] at typ
  rw [params] at body
  rw [params, type] at typ
  refine ⟨u', renameExpr r id (S.instantiateLevelParams [u] [.param u']), ?_⟩
  refine ⟨⟨cv', hint', renameExpr r id (a.instantiateLevelParams [u] [.param u']),
    renameExpr r id (b.instantiateLevelParams [u] [.param u']),
    ConLeche.Level.subst [u] [.param u'] v, ?_, par', ?_⟩⟩
  · rw [hit, body]
    simp [Expr.instantiateLevelParams, ConLeche.Level.subst, ConLeche.Level.subst.go,
      renameExpr, renameLevel_id]
  · simpa [Expr.instantiateLevelParams, renameExpr, renameLevel_id] using typ

theorem valueAliasAt_renamed {r : Name → Name} {view target : Env}
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    {C : Name} {T : ConLeche.Expr} (h : PublicCheck.ValueAliasAt view C T) :
    ValueAliasDef target (r C) (renameExpr r id T) := by
  obtain ⟨cv, hint, u, found, params, type⟩ := h
  obtain ⟨cv', value', hint', hit, len, values, safe⟩ := defs C cv _ hint found
  obtain ⟨ci', hitI, lenI, typeI⟩ := types C _ found
  rw [hit] at hitI
  cases hitI
  have par' : cv'.levelParams = [] := by simpa [params] using len
  have body := values [] (by simp [params])
  rw [params, par', instantiateLevelParams_nil', instantiateLevelParams_nil'] at body
  have typ := typeI [] (by simp [ConstantInfo.toConstantVal, params])
  change cv'.type.instantiateLevelParams cv'.levelParams [] = renameExpr r id (cv.type.instantiateLevelParams cv.levelParams []) at typ
  rw [params, par', instantiateLevelParams_nil', instantiateLevelParams_nil', type] at typ
  refine ⟨⟨cv', hint', u, ?_, par', ?_⟩, notZero C cv T hint found⟩
  · simpa [body] using hit
  · simpa [renameExpr, renameLevel_id] using typ

/-- Source scalar leaves give the actual comparison, at either eagerness.
All callbacks are environment agreements proved independently of this derivation. -/
theorem scalarCompare_run {stage : VLean.Core.Families.Context} {ps : List Name}
    {view target : Env} {r : Name → Name}
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, PublicCheck.EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    {a b : ConLeche.Expr} (h : PublicCheck.ScalarCompare stage ps view a b) (d : Nat) (eager : Bool) :
    isDefEqCore .verified eager target d (renameExpr r id a) (renameExpr r id b) = .ok true := by
  cases h with
  | levels shape =>
    obtain ⟨n, skel⟩ := levelShape_skel shape
    exact isDefEqCore_skel .verified eager target n _ _
      (VLean.FamilySoundness.NestedLevelInference.Skel.renamed r skel) d
  | wrapper C u S level T value stored rg =>
    obtain ⟨u', S', wd⟩ := wrapperAt_renamed types defs stored
    simpa [PublicCheck.wrapperApp, wrap, renameExpr, renameLevel_id] using
      (isDefEqCore_wrapper wd level (renameExpr r id value) eager (rigid _ rg d)).1
  | wrapperRev C u S level T value stored rg =>
    obtain ⟨u', S', wd⟩ := wrapperAt_renamed types defs stored
    simpa [PublicCheck.wrapperApp, wrap, renameExpr, renameLevel_id] using
      (isDefEqCore_wrapper wd level (renameExpr r id value) eager (rigid _ rg d)).2
  | wrapperAlias c u second level C T value stored alias rg =>
    obtain ⟨u', S', wd⟩ := wrapperAt_renamed types defs stored
    simpa [PublicCheck.wrapperApp, wrap, renameExpr, renameLevel_id] using
      (isDefEqCore_wrapperAlias wd (valueAliasAt_renamed types defs notZero alias)
        level (renameExpr r id value) eager (rigid _ rg d)).1
  | wrapperAliasRev c u second level C T value stored alias rg =>
    obtain ⟨u', S', wd⟩ := wrapperAt_renamed types defs stored
    simpa [PublicCheck.wrapperApp, wrap, renameExpr, renameLevel_id] using
      (isDefEqCore_wrapperAlias wd (valueAliasAt_renamed types defs notZero alias)
        level (renameExpr r id value) eager (rigid _ rg d)).2
  | alias C T stored rg =>
    simpa [renameExpr] using
      (isDefEqCore_valueAlias (valueAliasAt_renamed types defs notZero stored) eager (rigid _ rg d)).1
  | aliasRev C T stored rg =>
    simpa [renameExpr] using
      (isDefEqCore_valueAlias (valueAliasAt_renamed types defs notZero stored) eager (rigid _ rg d)).2
  | head rg left right nonProof =>
    have np : (notProofFast target.find? target.findTable? (renameExpr r id a) ||
        notProofFast target.find? target.findTable? (renameExpr r id b)) = true := by
      simp only [Bool.or_eq_true] at nonProof
      rcases nonProof with hl | hr
      · simp [nonProofHead_notProofFast types hl]
      · simp [nonProofHead_notProofFast types hr]
    exact isDefEqCore_headSteps eager (rigid _ rg d)
      (headSteps_of_reduction_renamed r left) (headSteps_of_reduction_renamed r right) np

theorem compareAt_run {stage : VLean.Core.Families.Context} {ps : List Name}
    {view target : Env} {r : Name → Name}
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, PublicCheck.EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    {d : Nat} {a b : ConLeche.Expr} (h : PublicCheck.CompareAt stage ps view d a b) (eager : Bool) :
    isDefEqCore .verified eager target d (renameExpr r id a) (renameExpr r id b) = .ok true := by
  exact VLean.FamilySoundness.NestedPublicPiComparison.compareAt_sound
    (fun depth x y hx eag => scalarCompare_run types defs notZero rigid hx depth eag) h eager

end VLean.FamilySoundness.NestedPublicScalarComparison
