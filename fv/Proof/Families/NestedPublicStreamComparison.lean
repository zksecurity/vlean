import Spec.Rules.Families.NestedPublicStreamComparison
import Proof.Families.NestedPublicInferenceRun
import Proof.Families.NestedLambdaComparison
import Proof.Families.NestedPublicPiComparison

/-!
# The stream comparison of right-hand sides, translated to the target

`LambdaTeleAt` (`NestedPublicStreamComparison`) specifies the comparison of two right-hand sides
through their leading `λ`s: each domain by `CompareAt`, and at the innermost level equal opened bodies
that are typed by `InferAt`. Translated along a constant renaming it is the proof's `LamTele` at the
comparison `RunCmp` (the target's `isDefEqCore` accepting at every eagerness) and the judgment
`TermInfer RunCmp`:

* `lambdaTeleAt_lamTele`: from two callbacks, the comparison `CompareAt ⟶ RunCmp` and the typing
  `InferAt ⟶ TermInfer RunCmp`;
* `streamCompareAt_run`: a `StreamCompareAt` is accepted by `isDefEqCore .verified`, at either
  eagerness (`LamTele.lam_run`), the whole-term case by the comparison callback;
* the concrete corollaries, with the callbacks from `compareAt_run` and `rawInferAt_run_renamed`'s
  translation.

The equal opened bodies and their one derivation are compared by reflexivity of the checker's
`isDefEqCore`; no conversion verdict is assumed.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicStreamComparison
open ConLeche VLean.TermAdmission.PublicRename VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicInferenceRun VLean.FamilySoundness.NestedPublicInferenceBridge
  VLean.FamilySoundness.NestedPublicPiComparison VLean.FamilySoundness.NestedLambdaComparison
  VLean.FamilySoundness.NestedTermInference VLean.FamilySoundness.NestedRelaxedInference
  VLean.FamilySoundness.NestedLiteralRename VLean.FamilySoundness.NestedWrapperCompare
  VLean.FamilySoundness.NestedPublicNormalizationBridge VLean.FamilySoundness.NestedLevelCompare
  VLean.FamilySoundness.NestedBinderComparison

/-- The reflexive target comparison. -/
theorem runCmp_refl (env : ConLeche.Env) (d : Nat) (x : ConLeche.Expr) : RunCmp env d x x :=
  fun eager => isDefEqCore_refl _ _ _ _ _

section Tele
variable {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
  {ps : List ConLeche.Name} {view target : ConLeche.Env} {r : ConLeche.Name → ConLeche.Name}

/-- **A `λ` telescope derivation renames to the proof's `LamTele`** at the target comparison and
judgment, from the comparison and typing callbacks. -/
theorem lambdaTeleAt_lamTele
    (hc : ∀ d a b, CompareAt stage ps view d a b → RunCmp target d (renameExpr r id a) (renameExpr r id b))
    (hty : ∀ d e ty, InferAt source stage ps view d e ty →
      TermInfer RunCmp target d (renameExpr r id e) (renameExpr r id ty))
    {n depth : Nat} {fvs : List ConLeche.Expr} {t₁ b₁ t₂ b₂ : ConLeche.Expr}
    (h : LambdaTeleAt source stage ps view n depth fvs t₁ b₁ t₂ b₂) :
    LamTele RunCmp RunCmp RunCmp (TermInfer RunCmp) target n depth (fvs.map (renameExpr r id))
      (renameExpr r id t₁) (renameExpr r id b₁) (renameExpr r id t₂) (renameExpr r id b₂) := by
  induction h with
  | @peel n depth fvs t₁ t₂ a c a' c' domain rest ih =>
    refine .peel (Or.inr ?_) ?_
    · have := hc _ _ _ domain
      rw [renameExpr_instantiateList, renameExpr_instantiateList] at this
      exact this
    · simpa [renameExpr_fvar, renameExpr_instantiateList] using ih
  | @stop depth fvs t₁ b₁ t₂ b₂ domain terminal equal typed =>
    obtain ⟨ty, hT⟩ := typed
    have hnb : ¬∃ a c a' c' : ConLeche.Expr, renameExpr r id b₁ = .lam a c ∧ renameExpr r id b₂ = .lam a' c' := by
      rintro ⟨a, c, a', c', h1, h2⟩
      cases b₁ <;> cases b₂ <;> simp [renameExpr] at h1 h2 terminal
    have heq : (renameExpr r id b₁).instantiateList (ConLeche.Expr.fvar depth
          ((renameExpr r id t₂).instantiateList (fvs.map (renameExpr r id))) :: fvs.map (renameExpr r id)) =
        (renameExpr r id b₂).instantiateList (ConLeche.Expr.fvar depth
          ((renameExpr r id t₂).instantiateList (fvs.map (renameExpr r id))) :: fvs.map (renameExpr r id)) := by
      have := congrArg (renameExpr r id) equal
      simpa [renameExpr_instantiateList, renameExpr_fvar] using this
    have hT' := hty _ _ _ hT
    simp only [renameExpr_instantiateList, renameExpr_fvar, List.map_cons] at hT'
    have hd := hc _ _ _ domain
    rw [renameExpr_instantiateList, renameExpr_instantiateList] at hd
    refine .stop (Or.inr hd) hnb ?_ hT' ?_ (runCmp_refl _ _ _)
    · rw [heq]; exact runCmp_refl _ _ _
    · rw [← heq]; exact hT'

/-- **A stream comparison is the checker's answer** for the renamed terms, at either eagerness, from
the comparison and typing callbacks. -/
theorem streamCompareAt_run
    (hc : ∀ d a b, CompareAt stage ps view d a b → RunCmp target d (renameExpr r id a) (renameExpr r id b))
    (hty : ∀ d e ty, InferAt source stage ps view d e ty →
      TermInfer RunCmp target d (renameExpr r id e) (renameExpr r id ty))
    {depth : Nat} {a b : ConLeche.Expr} (h : StreamCompareAt source stage ps view depth a b) (eager : Bool) :
    isDefEqCore .verified eager target depth (renameExpr r id a) (renameExpr r id b) = .ok true := by
  rcases h with h | ⟨n, t, x, t', x', hn, rfl, rfl, tele⟩
  · exact hc depth a b h eager
  · have lt := lambdaTeleAt_lamTele (r := r) hc hty tele
    simp only [List.map_nil] at lt
    exact LamTele.lam_run runCmp_sound runCmp_sound runCmp_sound
      (fun env d e ty h eager => h.run runCmp_sound eager) eager lt
      (by have := comparisonLimit_lt_bindersFuel; rw [bindersFuel_eq] at this; omega)

end Tele

section Concrete
variable {V : Type _} [ConLeche.SetTheory V] {source : VLean.Core.Environment}
  {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name} {view oldEnv target : Env}
  {r : ConLeche.Name → ConLeche.Name} {n0 : VLean.CoreSoundness.Names}

/-- **A public stream comparison is accepted by the actual checker**, renamed to the target, at
either eagerness, from the environment facts of the inference and the comparison. -/
theorem streamCompareAt_run_renamed
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n0 oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → target.find? name = some ci)
    (hr : ∀ i, r (indexNames.constant i) = n0.constant i)
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    (inert : InertCallback stage ps r target)
    {depth : Nat} {a b : ConLeche.Expr} (h : StreamCompareAt source stage ps view depth a b)
    (eager : Bool) :
    isDefEqCore .verified eager target depth (renameExpr r id a) (renameExpr r id b) = .ok true :=
  streamCompareAt_run
    (fun d x y hx => publicCmp_renamed types defs notZero rigid d x y hx)
    (fun d e ty hi => VLean.FamilySoundness.NestedViewInference.viewInfer_translate (cmp' := RunCmp)
      model agree keep hr types (publicCmp_renamed types defs notZero rigid) (publicNF_renamed inert)
      (inferAt_viewInfer hi))
    h eager

end Concrete

end VLean.FamilySoundness.NestedPublicStreamComparison
