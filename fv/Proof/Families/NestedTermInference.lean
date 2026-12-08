import Proof.Families.NestedInferredStages
import Proof.Families.NestedHeadReduction
import Proof.Families.NestedLiteralRules

/-!
# A finite inference judgment with head normalization, `let` and literals

`TermInfer cmp` extends the relaxed judgment `InferWith cmp` in three ways, each a finite positive
derivation the pure checker accepts:

* an inferred type that the checker normalizes before reading it (an application's function type,
  a binder domain's sort, a `∀` range's sort, a `let` annotation's sort) is certified by
  `HeadNormal`, a finite sequence of beta and zeta steps ending in a weak-head normal form;
* a `let` is typed by an annotation typed by a sort, a value whose type is `cmp`-related to the
  annotation, and the body at the value;
* a natural or string literal is typed by `Nat` or `String` when the support constants are stored.

Every `InferWith` derivation embeds (`TermInfer.ofInferWith`), hence every `LiteralInfer` one. Its
checker run (`TermInfer.run`) needs only that the comparison is sound; the normalizations are run by
`HeadNormal.run`. The comparison and the normal-form interface are the only parameters, so later
wrappers extend them without touching the stages (`termInfer_typingRun`).
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedTermInference
open VLean.FamilySoundness.NestedRelaxedInference
open VLean.FamilySoundness.NestedHeadReduction (HeadNormal HeadSteps)
open VLean.FamilySoundness.NestedInferredStages (Typing TypingRun)
open VLean.Families.NestedLiteralWhnf (LiteralWhnf)
open ConLeche

inductive TermInfer (cmp : Cmp) (env : Env) : Nat → ConLeche.Expr → ConLeche.Expr → Prop where
  | sort (d : Nat) (u : ConLeche.Level) : TermInfer cmp env d (.sort u) (.sort (.succ u))
  | fvar (d i : Nat) (ty : ConLeche.Expr) (scope : i < d) : TermInfer cmp env d (.fvar i ty) ty
  | const (d : Nat) (n : ConLeche.Name) (us : List ConLeche.Level) (ci : ConstantInfo)
      (stored : env.find? n = some ci) (arity : us.length = ci.toConstantVal.levelParams.length) :
      TermInfer cmp env d (.const n us)
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
  | natLit (d n : Nat) (stored : natLitStored env = true) :
      TermInfer cmp env d (.lit (.natVal n)) (.const natName [])
  | strLit (d : Nat) (s : String) (stored : strLitStored env = true) :
      TermInfer cmp env d (.lit (.strVal s)) (.const stringName [])
  | app (d : Nat) (f a tf dom body ta : ConLeche.Expr)
      (fn : TermInfer cmp env d f tf) (norm : HeadNormal env tf (.forallE dom body))
      (arg : TermInfer cmp env d a ta) (agree : cmp env d ta dom) :
      TermInfer cmp env d (.app f a) (body.instantiate1 a)
  | pi (d : Nat) (dom body td tr : ConLeche.Expr) (u v : ConLeche.Level)
      (domain : TermInfer cmp env d dom td) (dn : HeadNormal env td (.sort u))
      (range : TermInfer cmp env (d+1) (body.instantiate1 (.fvar d dom)) tr)
      (rn : HeadNormal env tr (.sort v)) :
      TermInfer cmp env d (.forallE dom body) (.sort (.imax u v))
  | lam (d : Nat) (dom body td ty : ConLeche.Expr) (u : ConLeche.Level)
      (domain : TermInfer cmp env d dom td) (dn : HeadNormal env td (.sort u))
      (range : TermInfer cmp env (d+1) (body.instantiate1 (.fvar d dom)) ty) :
      TermInfer cmp env d (.lam dom body) (.forallE dom (ty.abstract1 d))
  | letE (d : Nat) (ty v b tty tv bty : ConLeche.Expr) (u : ConLeche.Level)
      (annot : TermInfer cmp env d ty tty) (tn : HeadNormal env tty (.sort u))
      (value : TermInfer cmp env d v tv) (agree : cmp env d tv ty)
      (body : TermInfer cmp env d (b.instantiate1 v) bty) :
      TermInfer cmp env d (.letE ty v b) bty

/-! ## The checker's run -/

/-- **The finite derivation is accepted by the pure checker's inference**, at either eagerness, for
a comparison sound for definitional equality. -/
theorem TermInfer.run {mode : CheckMode} {cmp : Cmp} (sound : CmpSound mode cmp)
    {env : Env} {d : Nat} {e ty : ConLeche.Expr} (h : TermInfer cmp env d e ty) (eager : Bool) :
    inferTypeCore mode eager env d e = .ok ty := by
  induction h with
  | sort d u => rw [inferTypeCore_unfold]; rfl
  | fvar d i ty scope =>
    rw [inferTypeCore_unfold]
    simp [inferBody, scope, pure, Except.pure]
  | const d n us ci stored arity =>
    rw [inferTypeCore_unfold]
    simp [inferBody, stored, arity, pure, Except.pure]
  | natLit d n stored =>
    rw [inferTypeCore_unfold]
    simp [inferBody, stored, pure, Except.pure]
  | strLit d s stored =>
    rw [inferTypeCore_unfold]
    simp [inferBody, stored, pure, Except.pure]
  | app d f a tf dom body ta fn norm arg agree ihf iha =>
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
    simp only [ihf, norm.run mode eager d, iha, bind, Except.bind]
    simp [defeqArg, pureFns, h1, h2, pure, Except.pure]
  | pi d dom body td tr u v domain dn range rn ihd ihr =>
    rw [inferTypeCore_forallE_eq]
    simp [ihd, ihr, dn.run mode eager d, rn.run mode eager (d + 1), ensureSortCore_eq, bind,
      Except.bind, pure, Except.pure]
  | lam d dom body td ty u domain dn range ihd ihr =>
    rw [inferTypeCore_lam_eq]
    simp [ihd, ihr, dn.run mode eager d, bind, Except.bind, pure, Except.pure]
  | letE d ty v b tty tv bty u annot tn value agree body iha ihv ihb =>
    rw [inferTypeCore_unfold]
    change (do
      let tty ← inferTypeCore mode eager env d ty
      let _ ← ensureSortCore mode eager env d tty
      let tv ← inferTypeCore mode eager env d v
      unless ← isDefEqCore mode eager env d tv ty do
        throw (CheckError.invalid "let value type mismatch")
      inferTypeCore mode eager env d (b.instantiate1 v)) = .ok _
    have h1 := sound env d tv ty agree eager
    simp only [iha, ihv, ihb, ensureSortCore_eq, tn.run mode eager d, h1, bind, Except.bind, pure,
      Except.pure]
    simp [bind, Except.bind, pure, Except.pure]

/-- The finite judgment is run by the pure checker at the verified mode and eagerness `false`. -/
theorem termInfer_typingRun {cmp : Cmp} (sound : CmpSound .verified cmp) :
    TypingRun (TermInfer cmp) :=
  fun _ _ _ _ h => h.run sound false

/-! ## Embeddings -/

theorem HeadNormal.sort (env : Env) (u : ConLeche.Level) : HeadNormal env (.sort u) (.sort u) :=
  ⟨.refl _, .inl (.sort u)⟩

theorem HeadNormal.forallE (env : Env) (a b : ConLeche.Expr) :
    HeadNormal env (.forallE a b) (.forallE a b) :=
  ⟨.refl _, .inl (.forallE a b)⟩

/-- Every relaxed derivation is a finite derivation (the normalizations are trivial). -/
theorem TermInfer.ofInferWith {cmp : Cmp} {env : Env} {d : Nat} {e ty : ConLeche.Expr}
    (h : InferWith cmp env d e ty) : TermInfer cmp env d e ty := by
  induction h with
  | sort d u => exact .sort d u
  | fvar d i ty scope => exact .fvar d i ty scope
  | const d n us ci stored arity => exact .const d n us ci stored arity
  | app d f a dom body ta _ _ agree ihf iha =>
    exact .app d f a _ dom body ta ihf (HeadNormal.forallE env dom body) iha agree
  | pi d dom body u v _ _ ihd ihr =>
    exact .pi d dom body _ _ u v ihd (HeadNormal.sort env u) ihr (HeadNormal.sort env v)
  | lam d dom body ty u _ _ ihd ihr =>
    exact .lam d dom body _ ty u ihd (HeadNormal.sort env u) ihr

theorem TermInfer.ofLiteral {cmp : Cmp} (refl : ∀ env d x, cmp env d x x) {env : Env} {d : Nat}
    {e ty : ConLeche.Expr}
    (h : VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env d e ty) :
    TermInfer cmp env d e ty :=
  TermInfer.ofInferWith (InferWith.ofLiteral refl h)

/-- A weaker comparison gives a stronger judgment. -/
theorem TermInfer.mono {cmp cmp' : Cmp} (le : ∀ env d x y, cmp env d x y → cmp' env d x y)
    {env : Env} {d : Nat} {e ty : ConLeche.Expr} (h : TermInfer cmp env d e ty) :
    TermInfer cmp' env d e ty := by
  induction h with
  | sort d u => exact .sort d u
  | fvar d i ty scope => exact .fvar d i ty scope
  | const d n us ci stored arity => exact .const d n us ci stored arity
  | natLit d n stored => exact .natLit d n stored
  | strLit d s stored => exact .strLit d s stored
  | app d f a tf dom body ta _ norm _ agree ihf iha =>
    exact .app d f a tf dom body ta ihf norm iha (le _ _ _ _ agree)
  | pi d dom body td tr u v _ dn _ rn ihd ihr => exact .pi d dom body td tr u v ihd dn ihr rn
  | lam d dom body td ty u _ dn _ ihd ihr => exact .lam d dom body td ty u ihd dn ihr
  | letE d ty v b tty tv bty u _ tn _ agree _ iha ihv ihb =>
    exact .letE d ty v b tty tv bty u iha tn ihv (le _ _ _ _ agree) ihb

end VLean.FamilySoundness.NestedTermInference
