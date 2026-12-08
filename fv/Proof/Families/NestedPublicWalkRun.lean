import Proof.Families.NestedPublicInferenceRun
import Proof.Families.NestedPublicPositiveWalkEmbed
import Proof.Families.NestedTypedWalkRename
import Proof.Families.NestedLiteralRules

/-!
# The public positive walk, renamed and run

`WalkAt` (`NestedPublicPositiveWalk`) is the specified positivity derivation over the public inference,
normalization and family keys. It embeds in the generic `TypedWalk` (`WalkAt.toTyped`), and a typed walk
renames along a constant renaming to a typed walk of the target, its three leaf judgments carried per
node by callbacks (`TypedWalk.rename`).

* `walkAt_rename_typed`: the generic transport, at any target leaf judgments `Ty'`, `NF'`, `KT'`.
* The actual run leaves: `RunTy` (`inferTypeCore .verified` answers the renamed type at either
  eagerness), `RunNF` (`whnf .verified` answers the renamed normal form) and `RunKT`
  (`familyKeyCheck` accepts the renamed key). Each is produced from the raw derivation:
  `rawInferAt_run_renamed` for the typing, `normalAt_whnf` for the normalization, and for the family
  key the renamed family lookup (`FamilyLookups`, on the context's own lookup) with the spine typed
  by `SpineAt` translated to a `TermInfer RunCmp` spine.
* `walkAt_run_renamed`: the raw walk is, at the target, a typed walk at exactly those run leaves,
  whose run interfaces (`TypingRun`, `NormalizationRun`, `KeyTypingRun`) hold by construction.

The source context's lookup (`ctx.find?`, the container lookup) and the view (`view.find?`, the staged
typing view) may differ: `FamilyLookups` is stated on the former and `InstRenamedLookups` on the latter.
No leaf is a checker verdict taken as an assumption.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedPublicWalkRun
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedWalkContexts VLean.FamilySoundness.NestedLiteralWalkRename
  VLean.FamilySoundness.NestedLiteralRename VLean.FamilySoundness.NestedInferredStages
  VLean.FamilySoundness.NestedTypedWalk VLean.FamilySoundness.NestedTypedKeys
  VLean.FamilySoundness.NestedTermInference VLean.FamilySoundness.NestedRelaxedInference
  VLean.FamilySoundness.NestedPublicInferenceRun VLean.FamilySoundness.NestedPublicInferenceBridge
  VLean.FamilySoundness.NestedPublicNormalizationBridge VLean.FamilySoundness.NestedWrapperCompare
  VLean.FamilySoundness.NestedTypedWalkRename
open VLean.Core.Families.Nested.PublicCheck

/-! ## The generic transport -/

/-- **The raw public walk renames to a typed walk of the target**, at any target leaf judgments carried
per node by callbacks. -/
theorem walkAt_rename_typed {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
    {ps : List ConLeche.Name} {Ty' : Typing} {NF' : Normalization} {KT' : KeyTyping}
    {c : ConLeche.Name → ConLeche.Name} {find' : ConLeche.Name → Option ConstantInfo} {ctx : NestCtx}
    (inj : Function.Injective c) (hanon : c .anonymous = .anonymous) (hquot : QuotAvoid c ctx.find?)
    {view target : Env} {P P' : NestCtorNf → Prop} (hI : InstRenamedLookups c view target)
    (hTy : ∀ dep e t, InferAt source stage ps view dep e t →
      Ty' target dep (renameExpr c id e) (renameExpr c id t))
    (hNF : ∀ dep e w, NormalAt stage ps view e w →
      NF' target dep (renameExpr c id e) (renameExpr c id w))
    (hKT : ∀ d C us ds, KeyAt source stage ps view ctx d C us ds →
      KT' (renameCtx c find' ctx) target d (c C) us (ds.map (renameExpr c id)))
    (hF : FamilyLookups c ctx.find? find') (hR : ConstructorsResolve ctx.find?)
    (hrow : ∀ e, P e → P' (renameNf c e)) {n : Nat} {J : PosJR}
    (h : WalkAt source stage ps view P ctx n J) :
    TypedWalk Ty' NF' KT' P' target (renameCtx c find' ctx) n (renameJR c J) :=
  TypedWalk.rename (Ty := tyAt source stage ps) (NF := nfAt stage ps) (KT := ktAt source stage ps)
    inj hanon hquot hI hTy hNF hKT hF hR hrow h.toTyped

/-! ## The actual run leaves -/

/-- The typing leaf: the checker's inference answers the type, at either eagerness. -/
def RunTy : Typing := fun env d e ty => ∀ eager : Bool, inferTypeCore .verified eager env d e = .ok ty

/-- The normalization leaf: the checker's `whnf` answers the normal form, at either eagerness. -/
def RunNF : Normalization := fun env d e nf => ∀ eager : Bool, whnf .verified eager env d e = .ok nf

/-- The family-key leaf: the checker's `familyKeyCheck` accepts the key. -/
def RunKT : KeyTyping := fun ctx env d c us ds =>
  familyKeyCheck (pureOps .verified) env ctx.find? d c us ds = .ok ()

theorem runTy_run : TypingRun RunTy := fun _ _ _ _ h => h false
theorem runNF_run : NormalizationRun RunNF := fun _ _ _ _ h => h false
theorem runKT_run : KeyTypingRun RunKT := fun _ _ _ _ _ _ h => h

section Run
variable {V : Type _} [ConLeche.SetTheory V] {source : VLean.Core.Environment}
  {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name} {view oldEnv target : Env}
  {r : ConLeche.Name → ConLeche.Name} {n0 : VLean.CoreSoundness.Names}

/-- A public spine translates to a `SpineBy` spine of the target at `TermInfer RunCmp`. -/
theorem spineAt_translate
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n0 oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → target.find? name = some ci)
    (hr : ∀ i, r (indexNames.constant i) = n0.constant i)
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    (inert : InertCallback stage ps r target)
    {d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (h : SpineAt source stage ps view d t ds) :
    SpineBy (TermInfer RunCmp) RunCmp target d (renameExpr r id t) (ds.map (renameExpr r id)) := by
  induction h with
  | nil t => exact .nil _
  | cons ty body a ta as arg agree' rest ih =>
    have harg := VLean.FamilySoundness.NestedViewInference.viewInfer_translate (cmp' := RunCmp)
      model agree keep hr types (publicCmp_renamed types defs notZero rigid) (publicNF_renamed inert)
      (inferAt_viewInfer arg)
    have hag := publicCmp_renamed types defs notZero rigid _ _ _ agree'
    simp only [renameExpr, List.map_cons]
    refine .cons _ _ _ _ _ harg hag ?_
    simpa [renameExpr_instantiate1] using ih

/-- **A public family key is accepted by the target's `familyKeyCheck`**, at the renamed context's
lookup, constant and arguments. The family is read in the context (`FamilyLookups`), the spine in the
view. -/
theorem keyAt_run_renamed {find' : ConLeche.Name → Option ConstantInfo} {ctx : NestCtx}
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n0 oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → target.find? name = some ci)
    (hr : ∀ i, r (indexNames.constant i) = n0.constant i)
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    (inert : InertCallback stage ps r target) (hF : FamilyLookups r ctx.find? find')
    {d : Nat} {C : ConLeche.Name} {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (h : KeyAt source stage ps view ctx d C us ds) :
    RunKT (renameCtx r find' ctx) target d (r C) us (ds.map (renameExpr r id)) := by
  obtain ⟨cv, caps, found, arity, shows, spine⟩ := h
  obtain ⟨caps', hfind, -, -, -⟩ := hF.former C cv caps found
  have sp := spineAt_translate model agree keep hr types defs notZero rigid inert spine
  have typed : FamilyKeyTyped (TermInfer RunCmp) RunCmp (renameCtx r find' ctx) target d (r C) us
      (ds.map (renameExpr r id)) := by
    refine ⟨renameConstantVal r id cv, caps', hfind, ?_, ?_, ?_⟩
    · simpa [renameConstantVal] using arity
    · rw [formerDefHeaded_rename]; exact shows
    · simpa [renameConstantVal, renameExpr_instantiateLevelParams] using sp
  exact familyKeyCheck_typed (termInfer_typingRun runCmp_sound) runCmp_sound typed

/-- **The raw public walk, at the target, is a typed walk at the actual run leaves.** The leaves are
produced from the raw derivations: the typing by `rawInferAt_run_renamed`, the normalization by
`normalAt_whnf`, the family keys by the renamed family lookup and the translated spine. -/
theorem walkAt_run_renamed {find' : ConLeche.Name → Option ConstantInfo} {ctx : NestCtx}
    {P P' : NestCtorNf → Prop}
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n0 oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → target.find? name = some ci)
    (hr : ∀ i, r (indexNames.constant i) = n0.constant i)
    (inj : Function.Injective r) (hanon : r .anonymous = .anonymous) (hquot : QuotAvoid r ctx.find?)
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    (inert : InertCallback stage ps r target)
    (hF : FamilyLookups r ctx.find? find') (hR : ConstructorsResolve ctx.find?)
    (hrow : ∀ e, P e → P' (renameNf r e)) {n : Nat} {J : PosJR}
    (h : WalkAt source stage ps view P ctx n J) :
    TypedWalk RunTy RunNF RunKT P' target (renameCtx r find' ctx) n (renameJR r J) :=
  walkAt_rename_typed (stage := stage) (ps := ps) inj hanon hquot types
    (fun dep e t hi eager => rawInferAt_run_renamed model agree keep hr types defs notZero rigid inert hi eager)
    (fun dep e w hn eager => normalAt_whnf inert defs (fun nf rg => rigid nf rg dep) hn eager)
    (fun d C us ds hk => keyAt_run_renamed model agree keep hr types defs notZero rigid inert hF hk)
    hF hR hrow h

end Run

end VLean.FamilySoundness.NestedPublicWalkRun
