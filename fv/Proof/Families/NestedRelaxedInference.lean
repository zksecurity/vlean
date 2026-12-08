import Proof.Families.NestedConstantGuards
import Proof.Families.NestedLiteralKeys

/-!
# Literal inference with a positive argument comparison

`InferWith cmp` is `LiteralInfer` with one change: an application's argument has an inferred type
`ta`, related to the function's domain by a positive comparison `cmp env d ta dom` instead of by
syntactic equality. The result type is still `body.instantiate1 a`. The comparison is a parameter of
the judgment, so any positive comparison the final rule adopts (for instance level equivalence of
sorts, or a wrapper-unfolding step) can be plugged in; the checker bridge only needs that the
comparison is sound for `isDefEqCore` (`CmpSound`), a proof-side fact about the chosen comparison and
not a premise of any admission step.

`SpineWith` is the same relaxation of `SpineTyped` (an application spine against a telescope), and
`checkSpineAt_with` is its checker run.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedInference
open ConLeche

/-- A positive comparison of two types at a depth. -/
abbrev Cmp := Env → Nat → ConLeche.Expr → ConLeche.Expr → Prop

/-- The comparison implies the checker's definitional equality, at either eagerness. -/
def CmpSound (mode : CheckMode) (cmp : Cmp) : Prop :=
  ∀ env d x y, cmp env d x y → ∀ eager, isDefEqCore mode eager env d x y = .ok true

inductive InferWith (cmp : Cmp) (env : Env) : Nat → ConLeche.Expr → ConLeche.Expr → Prop where
  | sort (d : Nat) (u : ConLeche.Level) : InferWith cmp env d (.sort u) (.sort (.succ u))
  | fvar (d i : Nat) (ty : ConLeche.Expr) (scope : i < d) : InferWith cmp env d (.fvar i ty) ty
  | const (d : Nat) (n : ConLeche.Name) (us : List ConLeche.Level) (ci : ConstantInfo)
      (stored : env.find? n = some ci) (arity : us.length = ci.toConstantVal.levelParams.length) :
      InferWith cmp env d (.const n us)
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
  | app (d : Nat) (f a dom body ta : ConLeche.Expr)
      (fn : InferWith cmp env d f (.forallE dom body))
      (arg : InferWith cmp env d a ta) (agree : cmp env d ta dom) :
      InferWith cmp env d (.app f a) (body.instantiate1 a)
  | pi (d : Nat) (dom body : ConLeche.Expr) (u v : ConLeche.Level)
      (domain : InferWith cmp env d dom (.sort u))
      (range : InferWith cmp env (d+1) (body.instantiate1 (.fvar d dom)) (.sort v)) :
      InferWith cmp env d (.forallE dom body) (.sort (.imax u v))
  | lam (d : Nat) (dom body ty : ConLeche.Expr) (u : ConLeche.Level)
      (domain : InferWith cmp env d dom (.sort u))
      (range : InferWith cmp env (d+1) (body.instantiate1 (.fvar d dom)) ty) :
      InferWith cmp env d (.lam dom body) (.forallE dom (ty.abstract1 d))

/-- An application spine against a telescope, each argument typed up to the comparison. -/
inductive SpineWith (cmp : Cmp) (env : Env) (d : Nat) : ConLeche.Expr → List ConLeche.Expr → Prop where
  | nil (t : ConLeche.Expr) : SpineWith cmp env d t []
  | cons (ty body a ta : ConLeche.Expr) (as : List ConLeche.Expr)
      (arg : InferWith cmp env d a ta) (agree : cmp env d ta ty)
      (rest : SpineWith cmp env d (body.instantiate1 a) as) :
      SpineWith cmp env d (.forallE ty body) (a :: as)

/-! ## The checker's run -/

/-- **The relaxed derivation suffices for the pure checker's inference**, at either eagerness, given
only that the comparison is sound. -/
theorem InferWith.run {mode : CheckMode} {cmp : Cmp} (sound : CmpSound mode cmp)
    {env : Env} {d : Nat} {e ty : ConLeche.Expr} (h : InferWith cmp env d e ty) (eager : Bool) :
    inferTypeCore mode eager env d e = .ok ty := by
  induction h with
  | sort d u => rw [inferTypeCore_unfold]; rfl
  | fvar d i ty scope =>
    rw [inferTypeCore_unfold]
    simp [inferBody, scope, pure, Except.pure]
  | const d n us ci stored arity =>
    rw [inferTypeCore_unfold]
    simp [inferBody, stored, arity, pure, Except.pure]
  | app d f a dom body ta fn arg agree ihf iha =>
    rw [inferTypeCore_unfold]
    change (do
      let tf ← inferTypeCore mode eager env d f
      match ← whnf mode eager env d tf with
      | .forallE A B => do
        let ta ← inferTypeCore mode eager env d a
        unless ← defeqArg (pureFns mode eager env) d a ta A do
          throw (CheckError.invalid "application type mismatch")
        pure (B.instantiate1 a)
      | _ => throw (CheckError.invalid "function expected")) = .ok _
    have h1 := sound env d ta dom agree eager
    have h2 := sound env d ta dom agree true
    simp only [ihf, iha, whnf_forallE, bind, Except.bind]
    simp [defeqArg, pureFns, h1, h2, pure, Except.pure]
  | pi d dom body u v domain range ihd ihr =>
    rw [inferTypeCore_forallE_eq]
    simp [ihd, ihr, whnf_sort, ensureSortCore_eq, bind, Except.bind, pure, Except.pure]
  | lam d dom body ty u domain range ihd ihr =>
    rw [inferTypeCore_lam_eq]
    simp [ihd, ihr, whnf_sort, bind, Except.bind, pure, Except.pure]

theorem InferWith.ensureSort {mode : CheckMode} {cmp : Cmp} (sound : CmpSound mode cmp)
    {env : Env} {d : Nat} {e : ConLeche.Expr} {u : ConLeche.Level} (h : InferWith cmp env d e (.sort u))
    (eager : Bool) :
    (do let ty ← inferTypeCore mode eager env d e
        ensureSortCore mode eager env d ty) = .ok u := by
  simp [h.run sound eager, ensureSortCore_eq, whnf_sort, bind, Except.bind, pure, Except.pure]

/-- **`checkSpineAt` accepts a spine typed up to a sound comparison.** -/
theorem SpineWith.run {mode : CheckMode} {cmp : Cmp} (sound : CmpSound mode cmp)
    {env : Env} {d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr} (h : SpineWith cmp env d t ds) :
    checkSpineAt (pureOps mode) env d t ds = .ok () := by
  induction h with
  | nil t => rfl
  | cons ty body a ta as arg agree rest ih =>
    have h1 : (pureOps mode).inferType env d a = .ok ta := arg.run sound false
    have h2 : (pureOps mode).isDefEq env d ta ty = .ok true := sound env d ta ty agree false
    simp only [checkSpineAt, h1, h2, bind, Except.bind, ite_true]
    simpa using ih

/-! ## Relations between comparisons and to the strict judgment -/

theorem InferWith.mono {cmp cmp' : Cmp} (le : ∀ env d x y, cmp env d x y → cmp' env d x y)
    {env : Env} {d : Nat} {e ty : ConLeche.Expr} (h : InferWith cmp env d e ty) : InferWith cmp' env d e ty := by
  induction h with
  | sort d u => exact .sort d u
  | fvar d i ty scope => exact .fvar d i ty scope
  | const d n us ci stored arity => exact .const d n us ci stored arity
  | app d f a dom body ta _ _ agree ihf iha => exact .app d f a dom body ta ihf iha (le _ _ _ _ agree)
  | pi d dom body u v _ _ ihd ihr => exact .pi d dom body u v ihd ihr
  | lam d dom body ty u _ _ ihd ihr => exact .lam d dom body ty u ihd ihr

theorem SpineWith.mono {cmp cmp' : Cmp} (le : ∀ env d x y, cmp env d x y → cmp' env d x y)
    {env : Env} {d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr} (h : SpineWith cmp env d t ds) :
    SpineWith cmp' env d t ds := by
  induction h with
  | nil t => exact .nil t
  | cons ty body a ta as arg agree _ ih => exact .cons ty body a ta as (arg.mono le) (le _ _ _ _ agree) ih

/-- **The strict judgment embeds** into any reflexive comparison. -/
theorem InferWith.ofLiteral {cmp : Cmp} (refl : ∀ env d x, cmp env d x x) {env : Env} {d : Nat}
    {e ty : ConLeche.Expr} (h : VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env d e ty) :
    InferWith cmp env d e ty := by
  induction h with
  | sort d u => exact .sort d u
  | fvar d i ty scope => exact .fvar d i ty scope
  | const d n us ci stored arity => exact .const d n us ci stored arity
  | app d f a dom body fn arg ihf iha => exact .app d f a dom body dom ihf iha (refl _ _ _)
  | pi d dom body u v _ _ ihd ihr => exact .pi d dom body u v ihd ihr
  | lam d dom body ty u _ _ ihd ihr => exact .lam d dom body ty u ihd ihr

theorem SpineWith.ofSpineTyped {cmp : Cmp} (refl : ∀ env d x, cmp env d x x) {env : Env} {d : Nat}
    {t : ConLeche.Expr} {ds : List ConLeche.Expr} (h : VLean.Families.NestedLiteralKeys.SpineTyped env d t ds) :
    SpineWith cmp env d t ds := by
  induction h with
  | nil t => exact .nil t
  | cons ty body a as arg _ ih => exact .cons ty body a ty as (.ofLiteral refl arg) (refl _ _ _) ih

/-- The strict comparison is syntactic equality; it is sound for every mode. -/
def strictCmp : Cmp := fun _ _ x y => x = y

theorem strictCmp_sound (mode : CheckMode) : CmpSound mode strictCmp := by
  intro env d x y h eager
  subst h
  rw [isDefEqCore_unfold]
  simp only [defeqBody, beq_self_eq_true, ite_true]
  rfl

theorem strictCmp_refl (env : Env) (d : Nat) (x : ConLeche.Expr) : strictCmp env d x x := rfl

/-- The relaxed judgment at the strict comparison is the literal one. -/
theorem InferWith.toLiteral {env : Env} {d : Nat} {e ty : ConLeche.Expr}
    (h : InferWith strictCmp env d e ty) :
    VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env d e ty := by
  induction h with
  | sort d u => exact .sort d u
  | fvar d i ty scope => exact .fvar d i ty scope
  | const d n us ci stored arity => exact .const d n us ci stored arity
  | app d f a dom body ta _ _ agree ihf iha =>
    have : ta = dom := agree
    subst this
    exact .app d f a ta body ihf iha
  | pi d dom body u v _ _ ihd ihr => exact .pi d dom body u v ihd ihr
  | lam d dom body ty u _ _ ihd ihr => exact .lam d dom body ty u ihd ihr

/-- Derivations survive additions to the environment preserving the leaves' lookups. -/
theorem InferWith.keep {cmp cmp' : Cmp} {env env' : Env}
    (keeps : ∀ n ci, env.find? n = some ci → env'.find? n = some ci)
    (le : ∀ d x y, cmp env d x y → cmp' env' d x y)
    {d : Nat} {e ty : ConLeche.Expr} (h : InferWith cmp env d e ty) : InferWith cmp' env' d e ty := by
  induction h with
  | sort d u => exact .sort d u
  | fvar d i ty scope => exact .fvar d i ty scope
  | const d n us ci stored arity => exact .const d n us ci (keeps n ci stored) arity
  | app d f a dom body ta _ _ agree ihf iha => exact .app d f a dom body ta ihf iha (le _ _ _ agree)
  | pi d dom body u v _ _ ihd ihr => exact .pi d dom body u v ihd ihr
  | lam d dom body ty u _ _ ihd ihr => exact .lam d dom body ty u ihd ihr

/-! ## Constant resolution -/

open VLean.FamilySoundness.NestedConstantGuards (crNf crNf_of_instantiate1 constsResolve_of_crNf)

/-- **A relaxed derivation's term has all its constants stored**, whatever the comparison. -/
theorem InferWith.crNf {cmp : Cmp} {env : Env} {d : Nat} {e ty : ConLeche.Expr}
    (h : InferWith cmp env d e ty) : crNf env e = true := by
  induction h with
  | sort d u => rfl
  | fvar d i ty scope => rfl
  | const d n us ci stored arity => simp [VLean.FamilySoundness.NestedConstantGuards.crNf, stored]
  | app d f a dom body ta _ _ agree ihf iha =>
    simp [VLean.FamilySoundness.NestedConstantGuards.crNf, ihf, iha]
  | pi d dom body u v _ _ ihd ihr =>
    simp [VLean.FamilySoundness.NestedConstantGuards.crNf, ihd, crNf_of_instantiate1 _ _ ihr]
  | lam d dom body ty u _ _ ihd ihr =>
    simp [VLean.FamilySoundness.NestedConstantGuards.crNf, ihd, crNf_of_instantiate1 _ _ ihr]

theorem constsResolve_of_inferWith {cmp : Cmp} {env : Env} {e ty : ConLeche.Expr}
    (h : InferWith cmp env 0 e ty) (hf : e.hasFvar = false) : e.constsResolve env = true :=
  constsResolve_of_crNf e h.crNf hf

end VLean.FamilySoundness.NestedRelaxedInference
