import Spec.Rules.Families.NestedPublicReadings
import Proof.Families.NestedNativeLeaves
import Proof.Families.NestedFinishRename

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicResolution
open ConLeche VLean.Core.Families.Nested
open VLean.CoreSoundness VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedNativeLeaves VLean.FamilySoundness.NestedLiteralRename
open VLean.FamilySoundness.NestedFinishRename VLean.FamilySoundness.NestedLiteralFinish
open VLean.FamilySoundness.NestedLiteralWalkRename

theorem resolvesAt_renamed {V : Type _} [ConLeche.SetTheory V]
    {source : VLean.Core.Environment} {n : Names} {view oldEnv target : ConLeche.Env}
    {r : ConLeche.Name → ConLeche.Name}
    (model : ConLeche.Model.EnvModel V oldEnv) (agree : EnvironmentAgreement source n oldEnv)
    (keep : ∀ c ci, oldEnv.find? c = some ci → target.find? c = some ci)
    (types : InstRenamedLookups r view target)
    {e : ConLeche.Expr} (h : PublicCheck.ResolvesAt source view e) :
    (renameExpr r id e).constsResolve target = true := by
  induction h with
  | sort u => rfl
  | bvar i => rfl
  | const c us ci found =>
    obtain ⟨ci', hit, _, _⟩ := types c ci found
    simp [renameExpr, ConLeche.Expr.constsResolve, hit]
  | app _ _ ihf iha => simp [renameExpr, ConLeche.Expr.constsResolve, ihf, iha]
  | pi _ _ ihd ihb => simp [renameExpr, ConLeche.Expr.constsResolve, ihd, ihb]
  | lam _ _ ihd ihb => simp [renameExpr, ConLeche.Expr.constsResolve, ihd, ihb]
  | letE _ _ _ iht ihv ihb => simp [renameExpr, ConLeche.Expr.constsResolve, iht, ihv, ihb]
  | proj c i e ci found body ih =>
    obtain ⟨ci', hit, _, _⟩ := types c ci found
    simp [renameExpr, ConLeche.Expr.constsResolve, hit, ih]
  | nat value slot provider type address stored support =>
    have hs := natStored_keep keep (LiteralSupport.natStored model agree support)
    simpa [renameExpr, ConLeche.Expr.constsResolve, natLitStored] using hs
  | string value slot provider type address stored support =>
    have hs := stringStored_keep keep (LiteralSupport.stringStored model agree support)
    simpa [renameExpr, ConLeche.Expr.constsResolve, strLitStored, natLitStored] using hs

theorem projectionAt_renamed {V : Type _} [ConLeche.SetTheory V]
    {source : VLean.Core.Environment} {n : Names} {view oldEnv target : ConLeche.Env}
    {r : ConLeche.Name → ConLeche.Name}
    (model : ConLeche.Model.EnvModel V oldEnv) (agree : EnvironmentAgreement source n oldEnv)
    (keep : ∀ c ci, oldEnv.find? c = some ci → target.find? c = some ci)
    (types : InstRenamedLookups r view target) {t : ConLeche.ProjTable}
    (fresh : target.findTable? (r t.structName) = none) (h : PublicCheck.ProjectionAt source view t) :
    ProjectionLiteral target (renameTable r t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [renameTable] using h.bodies
  · simp only [renameTable, Array.all_eq_true_iff_forall_mem, Array.mem_map]
    rintro e ⟨b, hb, rfl⟩
    obtain ⟨closed, levels, bound, resolved⟩ := h.scopes b (by simpa using hb)
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨?_, ?_⟩, resolvesAt_renamed model agree keep types resolved⟩, ?_⟩
    · rw [hasFvar_rename]; exact closed
    · rw [allLevelParamsDefined_rename]; exact levels
    · rw [ConLeche.Expr.looseBVarsBounded_iff] at bound ⊢
      rw [bvarBound_rename]; exact bound
  · obtain ⟨ci, hit⟩ := Option.isSome_iff_exists.mp h.former
    obtain ⟨ci', hit', _, _⟩ := types _ ci hit
    simp [renameTable, hit']
  · simp [renameTable, fresh]

end VLean.FamilySoundness.NestedPublicResolution
