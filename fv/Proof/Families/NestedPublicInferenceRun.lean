import Proof.Families.NestedPublicInferenceBridge
import Proof.Families.NestedPublicScalarComparison

/-!
# The public view inference, run by the actual checker

`InferAt` (`NestedPublicInference`) is the specified finite inference over the authenticated view.
Along a constant renaming `r` to the target environment, its derivations are accepted by the actual
`inferTypeCore .verified` (at either eagerness), and its spines by `checkSpineAt`.

The route is the proof's own: `InferAt` embeds `ViewInfer` (`NestedPublicInferenceBridge`); `ViewInfer`
translates to a target `TermInfer` (`viewInfer_translate`) once its three transports are given: the
comparison, the per-node head normalization and the literal leaves; `TermInfer.run` is the checker's
run. The comparison transport is `compareAt_run` (the staged scalar and `∀` comparison, from the
lookups of the view in the target and the rigidity of encoded rigid terms), the normalization
transport is `headNormalAt_headNormal` (from the inert callback), and the literal leaves are the
numeric literal callback of the old environment model and agreement. `RunCmp`, the target comparison
`isDefEqCore` accepting at every eagerness, is only the proof's instrument for the generic
translation: it is produced from the lookups, never assumed.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicInferenceRun
open ConLeche VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedPublicInferenceBridge VLean.FamilySoundness.NestedViewInference
  VLean.FamilySoundness.NestedPublicScalarComparison VLean.FamilySoundness.NestedPublicNormalizationBridge
  VLean.FamilySoundness.NestedTermInference VLean.FamilySoundness.NestedRelaxedInference
  VLean.FamilySoundness.NestedTypedKeys VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWrapperCompare
open VLean.FamilySoundness.NestedRelaxedRename (CmpRenamed)
open VLean.Core.Families.Nested

/-- **The target comparison, as the proof's instrument**: the checker accepts the pair at every
eagerness. Produced by `compareAt_run`; never a premise. -/
def RunCmp : Cmp := fun env d x y => ∀ eager : Bool, isDefEqCore .verified eager env d x y = .ok true

theorem runCmp_sound : CmpSound .verified RunCmp :=
  fun _ _ _ _ h eager => h eager

/-- The public comparison renames to `RunCmp` at the target. -/
theorem publicCmp_renamed {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name}
    {view target : Env} {r : ConLeche.Name → ConLeche.Name}
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, PublicCheck.EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T)) :
    CmpRenamed r (publicCmp stage ps) view RunCmp target :=
  fun _ _ _ h eager => compareAt_run types defs notZero rigid h eager

/-- The public normalization renames to the target's head normal forms. -/
theorem publicNF_renamed {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name}
    {view target : Env} {r : ConLeche.Name → ConLeche.Name}
    (inert : InertCallback stage ps r target) :
    NFRenamed r (publicNF stage ps) view target :=
  fun _ _ _ h => headNormalAt_headNormal inert h

section Run
variable {V : Type _} [ConLeche.SetTheory V] {source : VLean.Core.Environment}
  {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name} {view oldEnv target : Env}
  {r : ConLeche.Name → ConLeche.Name} {n : VLean.CoreSoundness.Names}

/-- **A public inference derivation is accepted by the actual checker**, renamed to the target, at
either eagerness. The environment facts are the proof's: the view's lookups in the target
(`InstRenamedLookups`, `SpecializedDefs`), the target names of stored definitions not being `Nat.zero`,
the rigid and inert callbacks, and the numeric literal callback (the old model, the agreement with the
source, the target keeping the old lookups and the global renaming of the positional names). -/
theorem rawInferAt_run_renamed
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → target.find? name = some ci)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i)
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, PublicCheck.EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    (inert : InertCallback stage ps r target)
    {d : Nat} {e ty : ConLeche.Expr} (h : PublicCheck.InferAt source stage ps view d e ty)
    (eager : Bool) :
    inferTypeCore .verified eager target d (renameExpr r id e) = .ok (renameExpr r id ty) :=
  (viewInfer_translate (cmp' := RunCmp) model agree keep hr types
    (publicCmp_renamed types defs notZero rigid) (publicNF_renamed inert)
    (inferAt_viewInfer h)).run runCmp_sound eager

/-- **A public spine is accepted by the actual `checkSpineAt`**, renamed to the target. -/
theorem rawSpineAt_run_renamed
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → target.find? name = some ci)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i)
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, PublicCheck.EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    (inert : InertCallback stage ps r target)
    {d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (h : PublicCheck.SpineAt source stage ps view d t ds) :
    checkSpineAt (pureOps .verified) target d (renameExpr r id t) (ds.map (renameExpr r id)) =
      .ok () := by
  have key : SpineBy (TermInfer RunCmp) RunCmp target d (renameExpr r id t) (ds.map (renameExpr r id)) := by
    induction h with
    | nil t => exact .nil _
    | cons ty body a ta as arg agree' rest ih =>
      have harg := viewInfer_translate (cmp' := RunCmp) model agree keep hr types
        (publicCmp_renamed types defs notZero rigid) (publicNF_renamed inert) (inferAt_viewInfer arg)
      have hag := publicCmp_renamed types defs notZero rigid _ _ _ agree'
      simp only [renameExpr, List.map_cons]
      refine .cons _ _ _ _ _ harg hag ?_
      simpa [renameExpr_instantiate1] using ih
  exact key.run (termInfer_typingRun runCmp_sound) runCmp_sound

end Run

end VLean.FamilySoundness.NestedPublicInferenceRun
