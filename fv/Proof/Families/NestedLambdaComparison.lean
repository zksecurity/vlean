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
variable (Dom Rb Rt : Cmp) (Ty : VLean.FamilySoundness.NestedInferredStages.Typing) (env : Env)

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

/-! ## The finite decision of `AnnEq` -/

/-- A free-variable spine, decided. -/
def fvarSpineB : ConLeche.Expr → Bool
  | .fvar _ _ => true
  | .app f _ => fvarSpineB f
  | _ => false

theorem fvarSpineB_sound : ∀ {x : ConLeche.Expr}, fvarSpineB x = true → FvarSpine x
  | .fvar i t, _ => .fvar i t
  | .app f a, h => .app (fvarSpineB_sound (by simpa [fvarSpineB] using h)) a
  | .bvar _, h | .sort _, h | .const _ _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h
  | .lit _, h | .proj _ _ _, h => by simp [fvarSpineB] at h

/-- The datum probe of a free variable, decided. -/
def npB (env : Env) (i : Nat) (t t' : ConLeche.Expr) : Bool :=
  notProofFast env.find? env.findTable? (.fvar i t) || notProofFast env.find? env.findTable? (.fvar i t')

/-- **`AnnEq` over the extended comparison, decided**: equality, the extended comparison, two atoms
with one index, or two free-variable spines with one head index and pairwise decided arguments. -/
def annB (env : Env) (d : Nat) : Nat → ConLeche.Expr → ConLeche.Expr → Bool
  | fuel, x, y =>
    x == y || cmpExtendedB env d x y ||
      match x, y with
      | .fvar i t, .fvar j t' => i == j && npB env i t t'
      | x@(.app _ _), y@(.app _ _) =>
        match fuel with
        | 0 => false
        | fuel + 1 =>
          match x.getAppFn, y.getAppFn with
          | .fvar i t, .fvar j t' =>
            i == j && fvarSpineB x && fvarSpineB y && npB env i t t' &&
              x.getAppArgs.length == y.getAppArgs.length &&
              (x.getAppArgs.zip y.getAppArgs).all (fun p => annB env d fuel p.1 p.2)
          | _, _ => false
      | _, _ => false

theorem annArgs_of_all {env : Env} {d : Nat} :
    ∀ (as bs : List ConLeche.Expr), as.length = bs.length →
      (∀ p ∈ as.zip bs, AnnEq extendedCmp env d p.1 p.2) → AnnArgs extendedCmp env d as bs
  | [], [], _, _ => .nil
  | a :: as, b :: bs, hl, h =>
    .cons (h (a, b) (by simp)) (annArgs_of_all as bs (by simpa using hl) (fun p hp => h p (by simp [hp])))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem annB_sound {env : Env} {d : Nat} : ∀ (fuel : Nat) (x y : ConLeche.Expr),
    annB env d fuel x y = true → AnnEq extendedCmp env d x y
  | fuel, x, y, h => by
    unfold annB at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · rw [eq_of_beq h]; exact .leaf (extendedCmp_refl env d y)
    · exact .leaf (cmpExtendedB_sound h)
    · cases x with
      | fvar i t =>
        cases y with
        | fvar j t' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, np⟩ := h
          unfold npB at np
          simp only [Bool.or_eq_true] at np
          exact .atom np
        | _ => simp at h
      | app f a =>
        cases y with
        | app g b =>
          cases fuel with
          | zero => simp at h
          | succ fuel =>
            simp only at h
            cases hx : (ConLeche.Expr.app f a).getAppFn <;> simp only [hx] at h <;> try (simp at h; done)
            rename_i i t
            cases hy : (ConLeche.Expr.app g b).getAppFn <;> simp only [hy] at h <;> try (simp at h; done)
            rename_i j t'
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
            unfold npB at h3
            simp only [Bool.or_eq_true] at h3
            exact .spine (fvarSpineB_sound h1) (fvarSpineB_sound h2) hx hy h3
              (annArgs_of_all _ _ h4 (fun p hp => annB_sound fuel p.1 p.2 (h5 p hp)))
        | _ => simp at h
      | _ => simp at h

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

/-! ## The finite decision of the `λ` telescope -/

/-- The innermost level: the opened bodies related by `annB`, their types produced by
`termTypeExtended` and compared by `cmpExtendedB`. -/
def lamEndB (env : Env) (tf depth : Nat) (b₁ b₂ : ConLeche.Expr) : Bool :=
  annB env (depth + 1) tf b₁ b₂ &&
    match termTypeExtended env tf (depth + 1) b₁, termTypeExtended env tf (depth + 1) b₂ with
    | some τ₁, some τ₂ => cmpExtendedB env (depth + 1) τ₁ τ₂
    | _, _ => false

/-- **The `λ` telescope certificate**, mirroring `defeqBinders` at `lam = true`: the domains compared
(syntactically or by the extended comparison, opened over the variables so far), the telescope peeled
while both bodies are `λ`s, and the innermost level decided by `lamEndB`. -/
def lamB (env : Env) (tf : Nat) : Nat → Nat → List ConLeche.Expr → ConLeche.Expr → ConLeche.Expr →
    ConLeche.Expr → ConLeche.Expr → Bool
  | 0, depth, fvs, t₁, b₁, t₂, b₂ =>
    (t₁ == t₂ || cmpExtendedB env depth (t₁.instantiateList fvs) (t₂.instantiateList fvs)) &&
      match b₁, b₂ with
      | .lam _ _, .lam _ _ => false
      | _, _ => lamEndB env tf depth (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))
          (b₂.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))
  | f + 1, depth, fvs, t₁, b₁, t₂, b₂ =>
    (t₁ == t₂ || cmpExtendedB env depth (t₁.instantiateList fvs) (t₂.instantiateList fvs)) &&
      match b₁, b₂ with
      | .lam a c, .lam a' c' =>
        lamB env tf f (depth + 1) (.fvar depth (t₂.instantiateList fvs) :: fvs) a c a' c'
      | _, _ => lamEndB env tf depth (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))
          (b₂.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))

theorem lamEndB_sound {env : Env} {tf depth : Nat} {B₁ B₂ : ConLeche.Expr}
    (h : lamEndB env tf depth B₁ B₂ = true) :
    AnnEq extendedCmp env (depth + 1) B₁ B₂ ∧ ∃ τ₁ τ₂, TermInfer extendedCmp env (depth + 1) B₁ τ₁ ∧
      TermInfer extendedCmp env (depth + 1) B₂ τ₂ ∧ extendedCmp env (depth + 1) τ₁ τ₂ := by
  unfold lamEndB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨annB_sound _ _ _ h1, ?_⟩
  cases e1 : termTypeExtended env tf (depth + 1) B₁ with
  | none => simp [e1] at h2
  | some τ₁ =>
    cases e2 : termTypeExtended env tf (depth + 1) B₂ with
    | none => simp [e1, e2] at h2
    | some τ₂ =>
      simp only [e1, e2] at h2
      exact ⟨τ₁, τ₂, termTypeExtended_sound _ _ _ _ e1, termTypeExtended_sound _ _ _ _ e2,
        cmpExtendedB_sound h2⟩

theorem lamB_zero_pair {env : Env} {tf depth : Nat} {fvs : List ConLeche.Expr} {t₁ t₂ a c a' c' : ConLeche.Expr} :
    lamB env tf 0 depth fvs t₁ (.lam a c) t₂ (.lam a' c') = false := by
  rw [lamB]; simp

theorem lamB_succ_pair {env : Env} {tf f depth : Nat} {fvs : List ConLeche.Expr}
    {t₁ t₂ a c a' c' : ConLeche.Expr} :
    lamB env tf (f + 1) depth fvs t₁ (.lam a c) t₂ (.lam a' c') =
      ((t₁ == t₂ || cmpExtendedB env depth (t₁.instantiateList fvs) (t₂.instantiateList fvs)) &&
        lamB env tf f (depth + 1) (.fvar depth (t₂.instantiateList fvs) :: fvs) a c a' c') := by
  rw [lamB]

theorem lamB_other {env : Env} {tf f depth : Nat} {fvs : List ConLeche.Expr} {t₁ b₁ t₂ b₂ : ConLeche.Expr}
    (hp : ¬∃ a c a' c' : ConLeche.Expr, b₁ = .lam a c ∧ b₂ = .lam a' c') :
    lamB env tf f depth fvs t₁ b₁ t₂ b₂ =
      ((t₁ == t₂ || cmpExtendedB env depth (t₁.instantiateList fvs) (t₂.instantiateList fvs)) &&
        lamEndB env tf depth (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))
          (b₂.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))) := by
  cases f <;> cases b₁ <;> cases b₂ <;> first
    | exact (hp ⟨_, _, _, _, rfl, rfl⟩).elim
    | (simp only [lamB])

theorem lamB_sound {env : Env} {tf : Nat} : ∀ (f depth : Nat) (fvs : List ConLeche.Expr)
    (t₁ b₁ t₂ b₂ : ConLeche.Expr), lamB env tf f depth fvs t₁ b₁ t₂ b₂ = true →
    ∃ n, n ≤ f ∧ ExtLam env n depth fvs t₁ b₁ t₂ b₂ := by
  have domOf : ∀ (depth : Nat) (fvs : List ConLeche.Expr) (t₁ t₂ : ConLeche.Expr),
      (t₁ == t₂ || cmpExtendedB env depth (t₁.instantiateList fvs) (t₂.instantiateList fvs)) = true →
      (t₁ = t₂ ∨ extendedCmp env depth (t₁.instantiateList fvs) (t₂.instantiateList fvs)) := by
    intro depth fvs t₁ t₂ h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    exact h.imp id cmpExtendedB_sound
  have other : ∀ (f depth : Nat) (fvs : List ConLeche.Expr) (t₁ b₁ t₂ b₂ : ConLeche.Expr),
      (¬∃ a c a' c' : ConLeche.Expr, b₁ = .lam a c ∧ b₂ = .lam a' c') →
      lamB env tf f depth fvs t₁ b₁ t₂ b₂ = true → ExtLam env 0 depth fvs t₁ b₁ t₂ b₂ := by
    intro f depth fvs t₁ b₁ t₂ b₂ nb h
    rw [lamB_other nb] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hd, h⟩ := h
    obtain ⟨hb, τ₁, τ₂, i1, i2, c⟩ := lamEndB_sound h
    exact .stop (domOf _ _ _ _ hd) nb hb i1 i2 c
  intro f
  induction f with
  | zero =>
    intro depth fvs t₁ b₁ t₂ b₂ h
    by_cases hp : ∃ a c a' c' : ConLeche.Expr, b₁ = .lam a c ∧ b₂ = .lam a' c'
    · obtain ⟨a, c, a', c', rfl, rfl⟩ := hp
      rw [lamB_zero_pair] at h; exact absurd h (by simp)
    · exact ⟨0, Nat.le_refl _, other 0 depth fvs t₁ b₁ t₂ b₂ hp h⟩
  | succ f ih =>
    intro depth fvs t₁ b₁ t₂ b₂ h
    by_cases hp : ∃ a c a' c' : ConLeche.Expr, b₁ = .lam a c ∧ b₂ = .lam a' c'
    · obtain ⟨a, c, a', c', rfl, rfl⟩ := hp
      rw [lamB_succ_pair] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hd, h⟩ := h
      obtain ⟨n, hn, rest⟩ := ih _ _ _ _ _ _ h
      exact ⟨n + 1, by omega, .peel (domOf _ _ _ _ hd) rest⟩
    · exact ⟨0, Nat.zero_le _, other (f + 1) depth fvs t₁ b₁ t₂ b₂ hp h⟩

/-- **The finite `λ` certificate is the checker's answer**, at either eagerness, for a bounded fuel:
the extended comparison at the domains, annotation-equality at the opened terminal bodies, the finite
producer's types compared. -/
theorem lamB_run (eager : Bool) {env : Env} {tf f d : Nat} {t x t' x' : ConLeche.Expr}
    (h : lamB env tf f d [] t x t' x' = true) (hf : f ≤ 4611686018427387904) :
    isDefEqCore .verified eager env d (.lam t x) (.lam t' x') = .ok true := by
  obtain ⟨n, hn, hd⟩ := lamB_sound f d [] t x t' x' h
  exact ExtLam.run eager hd (by omega)

/-! ## A smoke test -/

private def smokeName (n : String) : ConLeche.Name := .str .anonymous n

/-- A family `J : Type` and a parameter wrapper `W.{u} := fun (α : Sort u) (_ : Prop) => α`. -/
private def smokeEnv : Env :=
  ⟨[.indInfo ⟨smokeName "J", [], .sort (.succ .zero)⟩ {},
    .defnInfo ⟨smokeName "W", [smokeName "u"],
      .forallE (.sort (.param (smokeName "u"))) (.forallE (.sort .zero) (.sort (.param (smokeName "u"))))⟩
      (.lam (.sort (.param (smokeName "u"))) (.lam (.sort .zero) (.bvar 1))) .opaque], []⟩

private def smokeJ : ConLeche.Expr := .const (smokeName "J") []

private def smokeW (x : ConLeche.Expr) : ConLeche.Expr :=
  .app (.app (.const (smokeName "W") [.succ .zero]) smokeJ) x

example : termTypeExtended smokeEnv 8 2 (.fvar 0 smokeJ) = some smokeJ := by decide +kernel
example : cmpExtendedB smokeEnv 0 smokeJ (smokeW (.sort .zero)) = true := by decide +kernel
example : annB smokeEnv 2 8 (.fvar 0 smokeJ) (.fvar 0 (smokeW (.sort .zero))) = true := by decide +kernel
/-- The innermost level of the certificate on terminal bodies that differ in an annotation only (the
opening itself, `instantiateList`, is well-founded and does not reduce under `decide`). -/
example : lamEndB smokeEnv 8 1 (.fvar 0 smokeJ) (.fvar 0 (smokeW (.sort .zero))) = true := by
  decide +kernel

end VLean.FamilySoundness.NestedLambdaComparison
