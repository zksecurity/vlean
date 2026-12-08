import Proof.Families.NestedRigidHeads

/-! Rigid apartness depends only on the io grade of its positive typing leaves.
This core interface deliberately has no dependency on the later inference stages. -/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRigidIORun
open ConLeche VLean.FamilySoundness.NestedRigidCompare VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedLevelCompare VLean.FamilySoundness.NestedRigidHeads

variable {Ty : Typing} {env : Env}

/-- **The io grade of a typing judgment**: its derivations are run by the checker's inference at the
io grade, at every mode and eagerness. -/
def IOGrade (Ty : Typing) : Prop :=
  ∀ env d e ty, Ty env d e ty → ∀ mode eager, inferTypeIO mode eager env d e = .ok ty

theorem TyOK.ioGrade (hT : TyOK Ty) : IOGrade Ty := hT.io

/-- **Two inert terms whose io types are sorts are not made equal by the stuck fallbacks.** -/
theorem stuckIrrel_inert_io (hio : IOGrade Ty) {x y : ConLeche.Expr} (hx : Inert env x) (hy : Inert env y) (mode : CheckMode)
    (eager : Bool) (d : Nat) {p q : ConLeche.Level} (tx : Ty env d x (.sort p))
    (ty : Ty env d y (.sort q)) :
    stuckIrrel (pureFns mode eager env) env d x y = .ok false :=
  stuckIrrel_rigid (pureFns mode eager env) env d (hio _ _ _ _ tx mode eager) (hio _ _ _ _ ty mode eager)
    (pure_inferIO_sort mode eager env d) (pure_whnf_sort mode eager env d) hx.etaFree.1
    hx.etaFree.2 hy.etaFree.1 hy.etaFree.2

/-- **Two inert heads whose types are telescopes into sorts**, the types themselves typed by sorts
whose levels `Level.isEquiv` decides nonzero, are not made equal by the stuck fallbacks. -/
theorem stuckIrrel_heads_io (hio : IOGrade Ty) {x y : ConLeche.Expr} (hx : Inert env x) (hy : Inert env y) (mode : CheckMode)
    (eager : Bool) (d : Nat) {T U : ConLeche.Expr} {u v : ConLeche.Level} (tx : Ty env d x T)
    (ex : EndsInSort T) (sx : Ty env d T (.sort u))
    (lx : Level.isEquiv u .zero = some false) (ty : Ty env d y U) (ey : EndsInSort U)
    (sy : Ty env d U (.sort v)) (ly : Level.isEquiv v .zero = some false) :
    stuckIrrel (pureFns mode eager env) env d x y = .ok false := by
  have h1 : (pureFns mode eager env).inferIO d x = .ok T := hio _ _ _ _ tx mode eager
  have h2 : (pureFns mode eager env).inferIO d y = .ok U := hio _ _ _ _ ty mode eager
  have h3 : (pureFns mode eager env).inferIO d T = .ok (.sort u) := hio _ _ _ _ sx mode eager
  have h4 : (pureFns mode eager env).inferIO d U = .ok (.sort v) := hio _ _ _ _ sy mode eager
  have h5 : (pureFns mode eager env).whnf d T = .ok T := whnf_telescope mode eager env d ex
  have h6 : ∀ w, (pureFns mode eager env).whnf d (.sort w) = .ok (.sort w) :=
    fun w => whnf_sort env d w
  have hu : structUnitCert (pureFns mode eager env) env d x y = .ok false := by
    unfold structUnitCert
    simp [h1, h5, hx.ioNeutral, unitLikeLoop_telescope mode eager env unitLikeFuel d ex, bind,
      Except.bind, pure, Except.pure]
  have hp : proofIrrel (pureFns mode eager env) d x y = .ok false := by
    unfold proofIrrel
    simp [h1, h2, h3, h4, h6, lx, ly, liftFueled, bind, Except.bind, pure, Except.pure]
  unfold stuckIrrel
  simp [structEtaCert_free (pureFns mode eager env) env d hx.etaFree.1 hx.etaFree.2,
    structEtaCert_free (pureFns mode eager env) env d hy.etaFree.1 hy.etaFree.2, hu, hp, bind,
    Except.bind, pure, Except.pure]

theorem HeadsApart.run_io (hio : IOGrade Ty) {env : Env} {d : Nat} {h1 h2 : ConLeche.Expr}
    (H : HeadsApart Ty env d h1 h2)
    (mode : CheckMode) (eager : Bool) : isDefEqCore mode eager env d h1 h2 = .ok false := by
  obtain ⟨T, u, t1, e1, s1, l1⟩ := H.data1
  obtain ⟨U, v, t2, e2, s2, l2⟩ := H.data2
  rw [isDefEqCore_unfold]
  exact defeqBody_inert H.i1 H.i2 H.ne mode eager d (H.hs.imp H.i1.notProofFast H.i2.notProofFast)
    (by rw [H.D.stuck]; exact stuckIrrel_heads_io hio H.i1 H.i2 mode eager d t1 e1 s1 l1 t2 e2 s2 l2)

mutual
theorem Apart.run_io (hio : IOGrade Ty) {env : Env} {d : Nat} : ∀ {x y : ConLeche.Expr}, Apart Ty env d x y →
    ∀ (mode : CheckMode) (eager : Bool), isDefEqCore mode eager env d x y = .ok false
  | _, _, .direct P D, mode, eager => by
    obtain ⟨p, tx⟩ := P.tx
    obtain ⟨q, ty⟩ := P.ty
    rw [isDefEqCore_unfold]
    exact defeqBody_inert P.ix P.iy P.ne mode eager d P.np
      (by rw [D.stuck]; exact stuckIrrel_inert_io hio P.ix P.iy mode eager d tx ty)
  | _, _, .spine P hfn hlen h, mode, eager => by
    obtain ⟨p, tx⟩ := P.tx
    obtain ⟨q, ty⟩ := P.ty
    obtain ⟨a, as, b, bs, e1, e2⟩ := h.cons
    obtain ⟨f, a', hx⟩ := app_of_args e1
    obtain ⟨g, b', hy⟩ := app_of_args e2
    have hl := ArgsApart.run_io hio h mode eager
    have hs := stuckIrrel_inert_io hio P.ix P.iy mode eager d tx ty
    rw [isDefEqCore_unfold]
    refine defeqBody_inert P.ix P.iy P.ne mode eager d P.np ?_
    subst hx hy
    have hh : (pureFns mode eager env).defeq d (ConLeche.Expr.app f a').getAppFn (ConLeche.Expr.app g b').getAppFn =
        .ok true := by
      rw [hfn]; exact isDefEqCore_refl mode eager env d _
    simp only [defeqStuck, hlen, hh, hl, hs, bind, Except.bind, pure, Except.pure]
    simp
  | _, _, .heads P hlen H, mode, eager => by
    obtain ⟨p, tx⟩ := P.tx
    obtain ⟨q, ty⟩ := P.ty
    have hs := stuckIrrel_inert_io hio P.ix P.iy mode eager d tx ty
    have hh : (pureFns mode eager env).defeq d (ConLeche.Expr.app _ _).getAppFn (ConLeche.Expr.app _ _).getAppFn =
        .ok false := HeadsApart.run_io hio H mode eager
    rw [isDefEqCore_unfold]
    refine defeqBody_inert P.ix P.iy P.ne mode eager d P.np ?_
    simp only [defeqStuck, hlen, hh, hs, bind, Except.bind, pure, Except.pure]
    simp

theorem ArgsApart.run_io (hio : IOGrade Ty) {env : Env} {d : Nat} : ∀ {as bs : List ConLeche.Expr}, ArgsApart Ty env d as bs →
    ∀ (mode : CheckMode) (eager : Bool),
      defEqList (pureFns mode eager env) env d as bs = .ok false
  | _, _, .here h, mode, eager => by
    have := Apart.run_io hio h mode eager
    have h' : (pureFns mode eager env).defeq d _ _ = .ok false := this
    simp only [defEqList, h', bind, Except.bind, pure, Except.pure]
    simp
  | _, _, .skip hs t, mode, eager => by
    have h1 := isDefEqCore_skel mode eager env _ _ _ hs d
    have h2 := ArgsApart.run_io hio t mode eager
    have h1' : (pureFns mode eager env).defeq d _ _ = .ok true := h1
    simp only [defEqList, h1', h2, bind, Except.bind, pure, Except.pure]
    simp
end



end VLean.FamilySoundness.NestedRigidIORun
