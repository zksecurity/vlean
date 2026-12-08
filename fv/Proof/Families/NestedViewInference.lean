import Proof.Families.NestedNativeLeaves
import Proof.Families.NestedTermRename
import Proof.Families.NestedTypedWalk

/-!
# The finite inference calculus over a numeric view

`TermInfer` types a literal by the native `Nat`/`String` basis (`natLitStored`, `strLitStored`). A
numeric view of a source environment names its constants positionally, so those flags cannot be
stated at the source. `ViewInfer` is the same calculus with the two native literal leaves replaced by
`literalAt`: a *raw source* fact `LiteralAt source rawE rawTy` (the literal's slot is the source's
authenticated Nat/String address, its stored type a published fact), encoded through the declaration's
names. The other leaves are `TermInfer`'s: constants by a positive find and arity at the view
environment, application, `∀`, `λ` and `let` through a generic normalization `NF` and a generic
comparison `cmp`.

The translation (`viewInfer_translate`) carries a view derivation to the target environment along a
constant renaming `r`, giving a `TermInfer` there: the renamed lookups (`InstRenamedLookups`), the
comparison transport (`CmpRenamed`), the per-node normalization transport (`NF` to the target's
`HeadNormal`), and, for the literal leaves, the old environment model and agreement together with
`Keeps` (the target keeps the view's lookups) and the renaming fixing the basis names. The literal
leaves are discharged by a callback in the generic theorem and by `LiteralAt.translate` in the
corollary. No leaf runs a checker operation.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedViewInference
open VLean.FamilySoundness.NestedRelaxedInference VLean.FamilySoundness.NestedTermInference
  VLean.FamilySoundness.NestedTermRename VLean.FamilySoundness.NestedNativeLeaves
  VLean.FamilySoundness.NestedTypedWalk
open VLean.FamilySoundness.NestedHeadReduction (HeadNormal HeadSteps)
open VLean.TermAdmission.PublicRename (renameExpr renameExpr_instantiate1)
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups renameLevel_id renameLevels_id)
open VLean.FamilySoundness.NestedGeneratorRename (renameExpr_abstract1)
open VLean.FamilySoundness.NestedRelaxedRename (CmpRenamed)
open VLean.CoreSoundness (Names declarationNames term)
open ConLeche

/-- **The view inference judgment**: `TermInfer`'s sort, free variable, constant, application, `∀`,
`λ` and `let` leaves at the view environment, normalization read through `NF`, and the literal leaf
`literalAt`: a raw source literal fact, encoded through the declaration's names. -/
inductive ViewInfer (source : VLean.Core.Environment) (n : Names) (ps : List ConLeche.Name)
    (idx : Nat → Nat) (cmp : Cmp) (NF : Normalization) (env : Env) :
    Nat → ConLeche.Expr → ConLeche.Expr → Prop where
  | sort (d : Nat) (u : ConLeche.Level) : ViewInfer source n ps idx cmp NF env d (.sort u) (.sort (.succ u))
  | fvar (d i : Nat) (ty : ConLeche.Expr) (scope : i < d) :
      ViewInfer source n ps idx cmp NF env d (.fvar i ty) ty
  | const (d : Nat) (c : ConLeche.Name) (us : List ConLeche.Level) (ci : ConstantInfo)
      (stored : env.find? c = some ci) (arity : us.length = ci.toConstantVal.levelParams.length) :
      ViewInfer source n ps idx cmp NF env d (.const c us)
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
  | app (d : Nat) (f a tf dom body ta : ConLeche.Expr)
      (fn : ViewInfer source n ps idx cmp NF env d f tf) (norm : NF env d tf (.forallE dom body))
      (arg : ViewInfer source n ps idx cmp NF env d a ta) (agree : cmp env d ta dom) :
      ViewInfer source n ps idx cmp NF env d (.app f a) (body.instantiate1 a)
  | pi (d : Nat) (dom body td tr : ConLeche.Expr) (u v : ConLeche.Level)
      (domain : ViewInfer source n ps idx cmp NF env d dom td) (dn : NF env d td (.sort u))
      (range : ViewInfer source n ps idx cmp NF env (d + 1) (body.instantiate1 (.fvar d dom)) tr)
      (rn : NF env (d + 1) tr (.sort v)) :
      ViewInfer source n ps idx cmp NF env d (.forallE dom body) (.sort (.imax u v))
  | lam (d : Nat) (dom body td ty : ConLeche.Expr) (u : ConLeche.Level)
      (domain : ViewInfer source n ps idx cmp NF env d dom td) (dn : NF env d td (.sort u))
      (range : ViewInfer source n ps idx cmp NF env (d + 1) (body.instantiate1 (.fvar d dom)) ty) :
      ViewInfer source n ps idx cmp NF env d (.lam dom body) (.forallE dom (ty.abstract1 d))
  | letE (d : Nat) (ty v b tty tv bty : ConLeche.Expr) (u : ConLeche.Level)
      (annot : ViewInfer source n ps idx cmp NF env d ty tty) (tn : NF env d tty (.sort u))
      (value : ViewInfer source n ps idx cmp NF env d v tv) (agree : cmp env d tv ty)
      (body : ViewInfer source n ps idx cmp NF env d (b.instantiate1 v) bty) :
      ViewInfer source n ps idx cmp NF env d (.letE ty v b) bty
  | literalAt (d : Nat) (rawE rawTy : VLean.Expr) (h : LiteralAt source rawE rawTy) :
      ViewInfer source n ps idx cmp NF env d (term (declarationNames n ps) idx rawE)
        (term (declarationNames n ps) idx rawTy)

/-- The target's literal callback: each raw literal fact yields the renamed target derivation. -/
def LiteralCallback (source : VLean.Core.Environment) (n : Names) (ps : List ConLeche.Name)
    (idx : Nat → Nat) (r : ConLeche.Name → ConLeche.Name) (cmp' : Cmp) (env' : Env) : Prop :=
  ∀ (d : Nat) (rawE rawTy : VLean.Expr), LiteralAt source rawE rawTy →
    TermInfer cmp' env' d (renameExpr r id (term (declarationNames n ps) idx rawE))
      (renameExpr r id (term (declarationNames n ps) idx rawTy))

/-- The per-node normalization transport: every view normalization is a target head normal form
of the renamed terms. -/
def NFRenamed (r : ConLeche.Name → ConLeche.Name) (NF : Normalization) (env env' : Env) : Prop :=
  ∀ d e nf, NF env d e nf → HeadNormal env' (renameExpr r id e) (renameExpr r id nf)

/-- **A view derivation renames to a target derivation**, given a literal callback. -/
theorem viewInfer_translate_cb {source : VLean.Core.Environment} {n : Names} {ps : List ConLeche.Name}
    {idx : Nat → Nat} {r : ConLeche.Name → ConLeche.Name} {cmp cmp' : Cmp} {NF : Normalization}
    {env env' : Env} (hl : InstRenamedLookups r env env') (hc : CmpRenamed r cmp env cmp' env')
    (hn : NFRenamed r NF env env') (lit : LiteralCallback source n ps idx r cmp' env')
    {d : Nat} {e ty : ConLeche.Expr} (h : ViewInfer source n ps idx cmp NF env d e ty) :
    TermInfer cmp' env' d (renameExpr r id e) (renameExpr r id ty) := by
  induction h with
  | sort d u =>
    simpa [renameExpr, renameLevel_id] using TermInfer.sort (cmp := cmp') (env := env') d u
  | fvar d i ty scope => exact TermInfer.fvar d i (renameExpr r id ty) scope
  | const d c us ci stored arity =>
    obtain ⟨ci', found', hlen, hinst⟩ := hl c ci stored
    have := TermInfer.const (cmp := cmp') (env := env') d (r c) us ci' found' (by rw [hlen]; exact arity)
    rw [hinst us arity] at this
    simpa [renameExpr, renameLevels_id] using this
  | app d f a tf dom body ta fn norm arg agree ihf iha =>
    have norm' : HeadNormal env' (renameExpr r id tf)
        (.forallE (renameExpr r id dom) (renameExpr r id body)) := by
      simpa [renameExpr] using hn d _ _ norm
    have := TermInfer.app (cmp := cmp') (env := env') d _ _ _ _ _ _ ihf norm' iha (hc d ta dom agree)
    simpa [renameExpr, renameExpr_instantiate1] using this
  | pi d dom body td tr u v domain dn range rn ihd ihr =>
    have dn' : HeadNormal env' (renameExpr r id td) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using hn d _ _ dn
    have rn' : HeadNormal env' (renameExpr r id tr) (.sort v) := by
      simpa [renameExpr, renameLevel_id] using hn (d + 1) _ _ rn
    have ihr' : TermInfer cmp' env' (d + 1)
        ((renameExpr r id body).instantiate1 (.fvar d (renameExpr r id dom))) (renameExpr r id tr) := by
      simpa [renameExpr, renameExpr_instantiate1] using ihr
    have := TermInfer.pi (cmp := cmp') (env := env') d _ _ _ _ u v ihd dn' ihr' rn'
    simpa [renameExpr, renameLevel_id] using this
  | lam d dom body td ty u domain dn range ihd ihr =>
    have dn' : HeadNormal env' (renameExpr r id td) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using hn d _ _ dn
    have ihr' : TermInfer cmp' env' (d + 1)
        ((renameExpr r id body).instantiate1 (.fvar d (renameExpr r id dom))) (renameExpr r id ty) := by
      simpa [renameExpr, renameExpr_instantiate1] using ihr
    have := TermInfer.lam (cmp := cmp') (env := env') d _ _ _ _ u ihd dn' ihr'
    simpa [renameExpr, renameExpr_abstract1] using this
  | letE d ty v b tty tv bty u annot tn value agree body iha ihv ihb =>
    have tn' : HeadNormal env' (renameExpr r id tty) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using hn d _ _ tn
    have ihb' : TermInfer cmp' env' d ((renameExpr r id b).instantiate1 (renameExpr r id v))
        (renameExpr r id bty) := by
      simpa [renameExpr_instantiate1] using ihb
    have := TermInfer.letE (cmp := cmp') (env := env') d _ _ _ _ _ _ u iha tn' ihv
      (hc d tv ty agree) ihb'
    simpa [renameExpr] using this
  | literalAt d rawE rawTy hlit => exact lit d rawE rawTy hlit

/-! ## The literal leaves of a numeric view -/

/-- **The literal callback of a numeric view.** The view is encoded by `n0` (positional names); the
source is agreed with the *target's* actual names `n` at an old environment `oldEnv` that has a model;
the target stage `env'` keeps `oldEnv`'s lookups; and the renaming sends the view's name of every slot
to the target's (`hr`). The renaming need not fix the native `Nat`/`String` names: a `Nat` slot's view
name is sent to `n`'s name for it, which the agreement's pin identifies with `natName`. -/
theorem literalCallback_of_numeric_agreement {V : Type _} [ConLeche.SetTheory V]
    {source : VLean.Core.Environment} {n0 n : Names} {ps : List ConLeche.Name} {idx : Nat → Nat}
    {r : ConLeche.Name → ConLeche.Name} {cmp' : Cmp} {oldEnv env' : Env}
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → env'.find? name = some ci)
    (hr : ∀ i, r (n0.constant i) = n.constant i) :
    LiteralCallback source n0 ps idx r cmp' env' := by
  intro d rawE rawTy h
  have base := LiteralAt.translate model agree keep h cmp' d ps idx
  cases h with
  | nat value slot provider type address stored support =>
    have pin := agree.natLookup slot provider type address stored
    simpa [term, declarationNames, pin, renameExpr, hr] using base
  | string value slot provider type address stored support =>
    have pin := agree.stringLookup slot provider type address stored
    simpa [term, declarationNames, pin, renameExpr, hr] using base

/-- **The translation of a numeric-view derivation.** The view environment `env0` (positional names
`n0`), the old environment `oldEnv` modelled and agreed with the source at the target's names `n`, and
the target stage `env'`. The renamed lookups, the comparison and the normalization transports are
between `env0` and `env'` and independent of `oldEnv`; only the literal leaves use the model and the
agreement. Output: a `TermInfer` derivation at the target of the renamed term and type. -/
theorem viewInfer_translate {V : Type _} [ConLeche.SetTheory V]
    {source : VLean.Core.Environment} {n0 n : Names} {ps : List ConLeche.Name} {idx : Nat → Nat}
    {r : ConLeche.Name → ConLeche.Name} {cmp cmp' : Cmp} {NF : Normalization} {env0 oldEnv env' : Env}
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → env'.find? name = some ci)
    (hr : ∀ i, r (n0.constant i) = n.constant i)
    (hl : InstRenamedLookups r env0 env') (hc : CmpRenamed r cmp env0 cmp' env')
    (hn : NFRenamed r NF env0 env')
    {d : Nat} {e ty : ConLeche.Expr} (h : ViewInfer source n0 ps idx cmp NF env0 d e ty) :
    TermInfer cmp' env' d (renameExpr r id e) (renameExpr r id ty) :=
  viewInfer_translate_cb hl hc hn (literalCallback_of_numeric_agreement model agree keep hr) h

/-! ## The literal leaves, when the view is named like the target -/

/-- **The native-named case**: the view is named by the target's own names and agreed with the source,
the view environment is
agreed with the source's names and modelled, the target keeps the view's lookups, and the renaming
fixes the `Nat` and `String` names. -/
theorem literalCallback_of_native_agreement {V : Type _} [ConLeche.SetTheory V]
    {source : VLean.Core.Environment} {n : Names} {ps : List ConLeche.Name} {idx : Nat → Nat}
    {r : ConLeche.Name → ConLeche.Name} {cmp' : Cmp} {env env' : Env}
    (model : ConLeche.Model.EnvModel V env) (agree : VLean.CoreSoundness.EnvironmentAgreement source n env)
    (keep : ∀ name ci, env.find? name = some ci → env'.find? name = some ci)
    (hr : r ConLeche.natName = ConLeche.natName ∧ r ConLeche.stringName = ConLeche.stringName) :
    LiteralCallback source n ps idx r cmp' env' := by
  intro d rawE rawTy h
  have base := LiteralAt.translate model agree keep h cmp' d ps idx
  cases h with
  | nat value slot provider type address stored support =>
    have pin := agree.natLookup slot provider type address stored
    simpa [term, declarationNames, pin, renameExpr, hr.1] using base
  | string value slot provider type address stored support =>
    have pin := agree.stringLookup slot provider type address stored
    simpa [term, declarationNames, pin, renameExpr, hr.2] using base

/-- **The translation of a view derivation**, the literal leaves discharged by the old model,
agreement and the target's keeping the view's lookups. Output: a `TermInfer` derivation at the
target of the renamed term and type. -/
theorem viewInfer_translate_native {V : Type _} [ConLeche.SetTheory V]
    {source : VLean.Core.Environment} {n : Names} {ps : List ConLeche.Name} {idx : Nat → Nat}
    {r : ConLeche.Name → ConLeche.Name} {cmp cmp' : Cmp} {NF : Normalization} {env env' : Env}
    (model : ConLeche.Model.EnvModel V env) (agree : VLean.CoreSoundness.EnvironmentAgreement source n env)
    (keep : ∀ name ci, env.find? name = some ci → env'.find? name = some ci)
    (hr : r ConLeche.natName = ConLeche.natName ∧ r ConLeche.stringName = ConLeche.stringName)
    (hl : InstRenamedLookups r env env') (hc : CmpRenamed r cmp env cmp' env')
    (hn : NFRenamed r NF env env')
    {d : Nat} {e ty : ConLeche.Expr} (h : ViewInfer source n ps idx cmp NF env d e ty) :
    TermInfer cmp' env' d (renameExpr r id e) (renameExpr r id ty) :=
  viewInfer_translate_cb hl hc hn (literalCallback_of_native_agreement model agree keep hr) h

end VLean.FamilySoundness.NestedViewInference
