import Proof.Families.NestedExtendedComparison
import Proof.Families.NestedRigidHeads

/-!
# Comparing `λ` telescopes and free-variable spines up to annotations

The checker compares two `λ`s through `quickDefEq` (`defeqBinders` with `lam = true`): the domains one
level at a time (the right one opened over the variables so far, the left one in the same bulk
pass), the two telescopes peeled while both bodies are `λ`s, and at the innermost level the opened
bodies are compared, and at the verified mode their inferred (full-grade) types are compared too.

* `isDefEqCore_lam_of_binders`: the pair of `λ`s is accepted when that loop is.
* `AnnEq R`: a finite positive relation on terms that differ in free-variable annotations only,
  on free-variable-headed spines: two atoms with one index; two spines with one head index, pairwise
  related arguments, the head's datum a non-proof (`notProofFast`); and any pair related by a
  sound comparison `R` (`CmpSound .verified R` is a theorem-level interface, never a field).
* `LamTele`: the finite derivation of the loop, for domain comparison `Dom`, opened-body relation
  `Rb`, typing judgment `Ty` of the opened bodies and comparison `Rt` of their types.
* `LamTele.run`: the actual `isDefEqCore .verified eager` answers `true`, at either eagerness.

Recursor-headed applications (the generated rules' inductive hypotheses) are not covered by `AnnEq`:
their stuckness needs the major's preparation to leave a free variable alone, which is a separate
fact about `prepareMajor`; such arguments enter only through the comparison `R`.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLambdaComparison
open ConLeche VLean.FamilySoundness.NestedRelaxedInference VLean.FamilySoundness.NestedTermInference
  VLean.FamilySoundness.NestedRigidHeads VLean.Families.NestedLiteralWalk
  VLean.FamilySoundness.NestedBinderComparison VLean.FamilySoundness.NestedLevelCompare
  VLean.FamilySoundness.NestedExtendedComparison VLean.FamilySoundness.NestedInferredStages

/-! ## Two `λ`s, through the binder loop -/

theorem isDefEqCore_lam_of_binders (eager : Bool) (env : Env) (d : Nat)
    {t x t' x' : ConLeche.Expr}
    (h : defeqBinders .verified (pureFns .verified eager env) true bindersFuel d [] t x t' x' = .ok true) :
    isDefEqCore .verified eager env d (.lam t x) (.lam t' x') = .ok true := by
  rw [isDefEqCore_unfold]
  by_cases hb : ((ConLeche.Expr.lam t x) == (ConLeche.Expr.lam t' x')) = true
  · simp [defeqBody, hb, pure, Except.pure]
  · simp only [defeqBody, hb]
    simp [ctorTargetFor, ctorTarget, ConLeche.Expr.getAppFn, defeqLazy, quickDefEq, hb, h, pure, Except.pure,
      bind, Except.bind]

/-! ## Free-variable spines up to annotations -/

theorem fvarSpine_inert {env : Env} {x : ConLeche.Expr} (h : FvarSpine x) : Inert env x := by
  induction h with
  | fvar i t => exact .fvar i t
  | app _ a ih => exact .app a ih

/-- **Two inert terms are equal once the stuck comparison says so**: the walk of
`NestedRigidHeads.defeqBody_inert`, with the verdict `true`. -/
theorem defeqBody_inert_true {env : Env} {x y : ConLeche.Expr} (hx : Inert env x) (hy : Inert env y)
    (hxy : (x == y) = false) (mode : CheckMode) (eager : Bool) (d : Nat)
    (hnp : notProofFast env.find? env.findTable? x = true ∨
      notProofFast env.find? env.findTable? y = true)
    (hst : defeqStuck mode (pureFns mode eager env) env d x y = .ok true) :
    defeqBody mode eager (pureFns mode eager env) env d x y = .ok true := by
  have ct1 : ctorTargetFor env eager x y = none := by
    unfold ctorTargetFor; split <;> simp [hy.ctorTarget]
  have ct2 : ctorTargetFor env eager y x = none := by
    unfold ctorTargetFor; split <;> simp [hx.ctorTarget]
  have hp : propIrrel (pureFns mode eager env) env d x y = .ok false := by
    unfold propIrrel
    rcases hnp with h | h <;> simp [h, pure, Except.pure]
  have hpj : defeqProjPair mode (pureFns mode eager env) env d x y = .ok false := by
    rcases hx.shape with ⟨i, t, e⟩ | ⟨C, us, e⟩ | ⟨g, b, e⟩ <;> subst e <;>
      simp [defeqProjPair, pure, Except.pure]
  unfold defeqBody
  simp only [hxy, ct1, ct2]
  unfold defeqLazy
  simp [hx.quick hy hxy, hp, hx.whnfCore mode eager d, hy.whnfCore mode eager d, hx.lazy hy mode eager,
    hpj, hx.not_proj, hy.not_proj, hst, bind, Except.bind, pure, Except.pure]

/-- The datum of a free-variable spine is its head's. -/
theorem notProofFast_spine {env : Env} {x : ConLeche.Expr} (h : FvarSpine x) {i : Nat} {t : ConLeche.Expr}
    (hh : x.getAppFn = .fvar i t) :
    notProofFast env.find? env.findTable? x = notProofFast env.find? env.findTable? (.fvar i t) := by
  unfold ConLeche.notProofFast
  rw [proofPW_inert (fvarSpine_inert (env := env) h), hh]
  rfl

mutual
/-- **Terms equal up to free-variable annotations**: atoms with one index, spines with one head index
and pairwise related arguments (a non-proof datum at the head), or a pair a sound comparison `R`
relates. -/
inductive AnnEq (R : Cmp) (env : Env) (d : Nat) : ConLeche.Expr → ConLeche.Expr → Prop
  | leaf {x y : ConLeche.Expr} (h : R env d x y) : AnnEq R env d x y
  | atom {i : Nat} {t t' : ConLeche.Expr}
      (np : notProofFast env.find? env.findTable? (.fvar i t) = true ∨
        notProofFast env.find? env.findTable? (.fvar i t') = true) :
      AnnEq R env d (.fvar i t) (.fvar i t')
  | spine {f a g b : ConLeche.Expr} {i : Nat} {t t' : ConLeche.Expr}
      (hx : FvarSpine (.app f a)) (hy : FvarSpine (.app g b))
      (hxh : (ConLeche.Expr.app f a).getAppFn = .fvar i t) (hyh : (ConLeche.Expr.app g b).getAppFn = .fvar i t')
      (np : notProofFast env.find? env.findTable? (.fvar i t) = true ∨
        notProofFast env.find? env.findTable? (.fvar i t') = true)
      (args : AnnArgs R env d (ConLeche.Expr.app f a).getAppArgs (ConLeche.Expr.app g b).getAppArgs) :
      AnnEq R env d (.app f a) (.app g b)

/-- Pairwise related argument lists. -/
inductive AnnArgs (R : Cmp) (env : Env) (d : Nat) : List ConLeche.Expr → List ConLeche.Expr → Prop
  | nil : AnnArgs R env d [] []
  | cons {a b : ConLeche.Expr} {as bs : List ConLeche.Expr} (h : AnnEq R env d a b)
      (t : AnnArgs R env d as bs) : AnnArgs R env d (a :: as) (b :: bs)
end

theorem isDefEqCore_atom {env : Env} {d : Nat} {i : Nat} {t t' : ConLeche.Expr} (eager : Bool)
    (np : notProofFast env.find? env.findTable? (.fvar i t) = true ∨
      notProofFast env.find? env.findTable? (.fvar i t') = true) :
    isDefEqCore .verified eager env d (.fvar i t) (.fvar i t') = .ok true := by
  by_cases hb : (ConLeche.Expr.fvar i t == ConLeche.Expr.fvar i t') = true
  · rw [eq_of_beq hb]; exact isDefEqCore_refl _ _ _ _ _
  · have hb' : (ConLeche.Expr.fvar i t == ConLeche.Expr.fvar i t') = false := by simpa using hb
    rw [isDefEqCore_unfold]
    exact defeqBody_inert_true (.fvar i t) (.fvar i t') hb' .verified eager d np
      (by simp [defeqStuck, pure, Except.pure])

theorem AnnArgs.length_eq {R : Cmp} {env : Env} {d : Nat} :
    ∀ {as bs : List ConLeche.Expr}, AnnArgs R env d as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [AnnArgs.length_eq t]

mutual
/-- **Terms equal up to annotations are equal for the verified checker**, at either eagerness, for a
sound comparison `R`. -/
theorem AnnEq.run {R : Cmp} (sound : CmpSound .verified R) {env : Env} {d : Nat} :
    ∀ {x y : ConLeche.Expr}, AnnEq R env d x y → ∀ eager : Bool,
      isDefEqCore .verified eager env d x y = .ok true
  | _, _, .leaf h, eager => sound env d _ _ h eager
  | _, _, .atom np, eager => isDefEqCore_atom eager np
  | _, _, @AnnEq.spine _ _ _ f a g b i t t' hx hy hxh hyh np args, eager => by
    by_cases hb : (ConLeche.Expr.app f a == ConLeche.Expr.app g b) = true
    · rw [eq_of_beq hb]; exact isDefEqCore_refl _ _ _ _ _
    · have hb' : (ConLeche.Expr.app f a == ConLeche.Expr.app g b) = false := by simpa using hb
      have hlen := AnnArgs.length_eq args
      have headEq : isDefEqCore .verified eager env d (ConLeche.Expr.app f a).getAppFn
          (ConLeche.Expr.app g b).getAppFn = .ok true := by
        rw [hxh, hyh]; exact isDefEqCore_atom eager np
      have argsOk := AnnArgs.run sound args eager
      rw [isDefEqCore_unfold]
      refine defeqBody_inert_true (fvarSpine_inert hx) (fvarSpine_inert hy) hb' .verified eager d ?_ ?_
      · rw [notProofFast_spine hx hxh, notProofFast_spine hy hyh]; exact np
      · simp only [defeqStuck]
        have e1 : ((ConLeche.Expr.app f a).getAppArgs.length =
            (ConLeche.Expr.app g b).getAppArgs.length) := hlen
        have headEq' : (pureFns .verified eager env).defeq d (ConLeche.Expr.app f a).getAppFn
            (ConLeche.Expr.app g b).getAppFn = .ok true := headEq
        simp [e1, headEq', argsOk, bind, Except.bind, pure, Except.pure]

theorem AnnArgs.run {R : Cmp} (sound : CmpSound .verified R) {env : Env} {d : Nat} :
    ∀ {as bs : List ConLeche.Expr}, AnnArgs R env d as bs → ∀ eager : Bool,
      defEqList (pureFns .verified eager env) env d as bs = .ok true
  | _, _, .nil, _ => rfl
  | _, _, .cons h t, eager => by
    have h1 := AnnEq.run sound h eager
    have h2 := AnnArgs.run sound t eager
    simp only [defEqList]
    simp [show (pureFns .verified eager env).defeq d _ _ = .ok true from h1, h2, bind, Except.bind]
end

/-! ## The `λ` telescope -/

section Tele
variable (Dom Rb Rt : Cmp) (Ty : Typing) (env : Env)

/-- **The finite derivation of the checker's `λ` telescope loop** (`defeqBinders` with `lam = true`):
`n` levels are peeled, each with its domains related syntactically or by `Dom` (the first opened
like the second, over the variables so far, the variable taking the right domain); at the innermost
level the opened bodies are related by `Rb` and typed by `Ty`, their types related by `Rt`. -/
inductive LamTele : Nat → Nat → List ConLeche.Expr → ConLeche.Expr → ConLeche.Expr →
    ConLeche.Expr → ConLeche.Expr → Prop
  | peel {n depth : Nat} {fvs : List ConLeche.Expr} {t₁ t₂ a c a' c' : ConLeche.Expr}
      (dom : t₁ = t₂ ∨ Dom env depth (t₁.instantiateList fvs) (t₂.instantiateList fvs))
      (rest : LamTele n (depth + 1) (.fvar depth (t₂.instantiateList fvs) :: fvs) a c a' c') :
      LamTele (n + 1) depth fvs t₁ (.lam a c) t₂ (.lam a' c')
  | stop {depth : Nat} {fvs : List ConLeche.Expr} {t₁ b₁ t₂ b₂ τ₁ τ₂ : ConLeche.Expr}
      (dom : t₁ = t₂ ∨ Dom env depth (t₁.instantiateList fvs) (t₂.instantiateList fvs))
      (notBoth : ¬∃ a c a' c' : ConLeche.Expr, b₁ = .lam a c ∧ b₂ = .lam a' c')
      (body : Rb env (depth + 1) (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))
        (b₂.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs)))
      (ty₁ : Ty env (depth + 1) (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs)) τ₁)
      (ty₂ : Ty env (depth + 1) (b₂.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs)) τ₂)
      (cmp : Rt env (depth + 1) τ₁ τ₂) :
      LamTele 0 depth fvs t₁ b₁ t₂ b₂

variable {Dom Rb Rt Ty env}

/-- **The loop answers `true` on a derivation**, from any larger fuel, at either eagerness. The
premises are soundness interfaces of the chosen relations and the judgment's run. -/
theorem LamTele.run (hDom : CmpSound .verified Dom) (hRb : CmpSound .verified Rb)
    (hRt : CmpSound .verified Rt)
    (hTy : ∀ env d e ty, Ty env d e ty → ∀ eager, inferTypeCore .verified eager env d e = .ok ty)
    (eager : Bool) {n depth : Nat} {fvs : List ConLeche.Expr} {t₁ b₁ t₂ b₂ : ConLeche.Expr}
    (h : LamTele Dom Rb Rt Ty env n depth fvs t₁ b₁ t₂ b₂) :
    ∀ F, n ≤ F →
      defeqBinders .verified (pureFns .verified eager env) true F depth fvs t₁ b₁ t₂ b₂ = .ok true := by
  have domOk : ∀ {depth : Nat} {fvs : List ConLeche.Expr} {t₁ t₂ : ConLeche.Expr},
      (t₁ = t₂ ∨ Dom env depth (t₁.instantiateList fvs) (t₂.instantiateList fvs)) →
      defeqDomain (pureFns .verified eager env) depth fvs t₁ t₂ (t₂.instantiateList fvs) = .ok true := by
    intro depth fvs t₁ t₂ hd
    unfold defeqDomain
    rcases hd with rfl | hd
    · simp [pure, Except.pure]
    · by_cases hb : (t₁ == t₂) = true
      · simp [hb, pure, Except.pure]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact hDom env depth _ _ hd eager
  induction h with
  | @peel n depth fvs t₁ t₂ a c a' c' dom rest ih =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [defeqBinders]
    simp only [domOk dom, bind, Except.bind, pure, Except.pure, Expr.binderPair?]
    exact ih F' (by omega)
  | @stop depth fvs t₁ b₁ t₂ b₂ τ₁ τ₂ dom notBoth body ty₁ ty₂ cmp =>
    intro F _
    have hnone : Expr.binderPair? true b₁ b₂ = none := by
      cases b₁ <;> cases b₂ <;> first | rfl | exact (notBoth ⟨_, _, _, _, rfl, rfl⟩).elim
    rw [defeqBinders]
    simp only [domOk dom, bind, Except.bind, pure, Except.pure, hnone]
    have e1 := hRb env _ _ _ body eager
    have i1 := hTy env _ _ _ ty₁ eager
    have i2 := hTy env _ _ _ ty₂ eager
    have e2 := hRt env _ _ _ cmp eager
    cases F <;>
      simp [defeqBindersInner, CheckMode.verifiedChecks,
        show (pureFns .verified eager env).defeq (depth + 1) _ _ = .ok true from e1,
        show (pureFns .verified eager env).infer (depth + 1) _ = .ok τ₁ from i1,
        show (pureFns .verified eager env).infer (depth + 1) _ = .ok τ₂ from i2,
        show (pureFns .verified eager env).defeq (depth + 1) τ₁ τ₂ = .ok true from e2,
        bind, Except.bind, pure, Except.pure]

/-- **Two `λ`s whose telescope derivation is finite are equal for the verified checker**, at either
eagerness. -/
theorem LamTele.lam_run (hDom : CmpSound .verified Dom) (hRb : CmpSound .verified Rb)
    (hRt : CmpSound .verified Rt)
    (hTy : ∀ env d e ty, Ty env d e ty → ∀ eager, inferTypeCore .verified eager env d e = .ok ty)
    (eager : Bool) {n d : Nat} {t x t' x' : ConLeche.Expr}
    (h : LamTele Dom Rb Rt Ty env n d [] t x t' x') (hn : n ≤ 4611686018427387904) :
    isDefEqCore .verified eager env d (.lam t x) (.lam t' x') = .ok true :=
  isDefEqCore_lam_of_binders eager env d
    (h.run hDom hRb hRt hTy eager bindersFuel (by rw [bindersFuel_eq]; exact hn))

end Tele

/-! ## The extended instance -/

/-- **The extended `λ` telescope**: domains by the extended comparison, opened bodies up to
annotations over the extended comparison, bodies typed by the extended finite judgment. -/
abbrev ExtLam (env : Env) (n : Nat) (d : Nat) (fvs : List ConLeche.Expr) :=
  LamTele extendedCmp (AnnEq extendedCmp) extendedCmp (TermInfer extendedCmp) env n d fvs

theorem annEq_sound : CmpSound .verified (AnnEq extendedCmp) :=
  fun _ _ _ _ h eager => AnnEq.run extendedCmp_sound h eager

theorem termInfer_ext_runAll :
    ∀ env d e ty, TermInfer extendedCmp env d e ty → ∀ eager, inferTypeCore .verified eager env d e = .ok ty :=
  fun _ _ _ _ h eager => h.run extendedCmp_sound eager

/-- **A finite extended `λ` telescope derivation is the checker's answer**, at either eagerness. -/
theorem ExtLam.run (eager : Bool) {env : Env} {n d : Nat} {t x t' x' : ConLeche.Expr}
    (h : ExtLam env n d [] t x t' x') (hn : n ≤ 4611686018427387904) :
    isDefEqCore .verified eager env d (.lam t x) (.lam t' x') = .ok true :=
  LamTele.lam_run extendedCmp_sound annEq_sound extendedCmp_sound termInfer_ext_runAll eager h hn

end VLean.FamilySoundness.NestedLambdaComparison
