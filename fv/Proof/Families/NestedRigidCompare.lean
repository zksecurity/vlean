import ConLeche.Verify.Knot
import ConLeche.Verify.BinderLoop
import ConLeche.Verify.Level
import ConLeche.Verify.Cached.DiscC3

/-!
# A free variable of a sort against an inductive application

`isDefEqCore .verified false env d` answers `false` on `fvar i (Sort s)` against
`C us (fvar i (Sort s))` in both orientations (`isDefEqCore_fvar_app_ind`), for a stored
inductive `C ≠ Nat.succ` and `i < d`, given the io type of the application is a sort
(`inferTypeIO_unary_former` derives it from a unary former `Π _, Sort r0`).
Walk: no constructor shortcut (both sides have a free variable), `quickDefEq` and
`propIrrel` fail on the fvar's sort type, `whnfCore` fixes both, the lazy loop finds
no offset and no unfolding, and `defeqStuck` ends in `stuckIrrel`, whose structure-η,
unit-likeness and proof-irrelevance tests each fail on the literal sort types.

`isDefEqCore_fvar_app_ind_arg` is the same for any argument with a free variable;
`isDefEqCore_ind_peel` peels one unary inductive head: if `a`, `b` carry free variables, `C a`
and `C b` have literal sort io types and `isDefEqCore a b = .ok false`, then
`isDefEqCore (C a) (C b) = .ok false` (`defeqStuck`'s spine arm compares the head by
reflexivity and the argument through `defEqList`; the failed fallbacks sort).  The proof-fast
datum of `C` is a hypothesis (`isProofFast_const_former` derives it from an explicit
`Π dom, Sort r0` former type), and `isDefEqCore_ind_peel_former` needs no io premise then.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRigidCompare
open ConLeche

theorem isEquiv_succ_zero (s : Level) : Level.isEquiv (.succ s) .zero = some false := by
  have h1 : ((Level.succ s) == Level.zero) = false := by
    simp [BEq.beq, Level.beq]
  have h2 : Level.simplify (.succ s) ≠ Level.simplify .zero := by
    simp [Level.simplify]
  have h3 : Level.leq (.succ s) .zero = some false := by
    simp [Level.leq, Level.simplify, Level.defaultFuel, Level.leqCore, Level.rest]
  simp [Level.isEquiv, h1, h2, h3]


theorem unitLikeFuel_succ : ∃ n, unitLikeFuel = n + 1 :=
  ⟨4611686018427387903, by unfold unitLikeFuel; rfl⟩

theorem defeqLoopFuel_succ : ∃ n, defeqLoopFuel = n + 1 :=
  ⟨4611686018427387903, by unfold defeqLoopFuel; rfl⟩

section Stuck

variable (r : CoreFns) (env : Env) (d : Nat)

/-- Two terms whose io types are sorts are not proof-irrelevant. -/
theorem proofIrrel_sorts {x y : Expr} {p q : Level}
    (hx : r.inferIO d x = .ok (.sort p)) (hy : r.inferIO d y = .ok (.sort q))
    (hs : ∀ u, r.inferIO d (.sort u) = .ok (.sort (.succ u)))
    (hw : ∀ u, r.whnf d (.sort u) = .ok (.sort u)) :
    proofIrrel r d x y = .ok false := by
  unfold proofIrrel
  simp [bind, Except.bind, pure, Except.pure, hx, hy, hs, hw, isEquiv_succ_zero, liftFueled]

theorem structUnitCert_sorts {x y : Expr} {p : Level}
    (hx : r.inferIO d x = .ok (.sort p)) 
    (hw : ∀ u, r.whnf d (.sort u) = .ok (.sort u)) :
    structUnitCert r env d x y = .ok false := by
  obtain ⟨n, hn⟩ := unitLikeFuel_succ
  unfold structUnitCert
  have : unitLikeLoop r env unitLikeFuel d (.sort p) = .ok false := by
    rw [hn]
    simp [unitLikeLoop, bind, Except.bind, pure, Except.pure, hw, unitLikeStruct, unitLikeShape,
      Expr.getAppFn]
  simp [bind, Except.bind, pure, Except.pure, hx, hw, this, Expr.isForallE]

theorem structEtaCert_free {x y : Expr} (h1 : etaCtorShape env x = false)
    (h2 : etaCtorPartial env x = none) : structEtaCert r env d x y = .ok false := by
  unfold structEtaCert
  simp [h1, h2, pure, Except.pure]

theorem stuckIrrel_rigid {x y : Expr} {p q : Level}
    (hx : r.inferIO d x = .ok (.sort p)) (hy : r.inferIO d y = .ok (.sort q))
    (hs : ∀ u, r.inferIO d (.sort u) = .ok (.sort (.succ u)))
    (hw : ∀ u, r.whnf d (.sort u) = .ok (.sort u))
    (hx1 : etaCtorShape env x = false) (hx2 : etaCtorPartial env x = none)
    (hy1 : etaCtorShape env y = false) (hy2 : etaCtorPartial env y = none) :
    stuckIrrel r env d x y = .ok false := by
  unfold stuckIrrel
  simp [structEtaCert_free r env d hx1 hx2, structEtaCert_free r env d hy1 hy2,
    structUnitCert_sorts r env d hx hw, proofIrrel_sorts r d hx hy hs hw, bind, Except.bind]

end Stuck

section Lazy

variable (mode : CheckMode) (r : CoreFns) (env : Env) (d : Nat)

theorem natPred_fvar (i : Nat) (t : Expr) : (Expr.fvar i t).natPred? = none := rfl

theorem natPred_app (C : Name) (us : List Level) (x : Expr) (hne : C ≠ natSuccName) :
    (Expr.app (.const C us) x).natPred? = none := by
  cases us with
  | nil => simp [Expr.natPred?, hne]
  | cons u us => simp [Expr.natPred?]

theorem defeqOffset_fvar_app (i : Nat) (t : Expr) (C : Name) (us : List Level) (x : Expr)
    (hne : C ≠ natSuccName) :
    defeqOffset r d (.fvar i t) (.app (.const C us) x) = .ok none ∧
    defeqOffset r d (.app (.const C us) x) (.fvar i t) = .ok none := by
  constructor <;>
  simp [defeqOffset, Expr.isNatZero, Expr.isLit, natPred_fvar, natPred_app _ _ _ hne, pure,
    Except.pure]

theorem unfoldableHead_fvar (i : Nat) (t : Expr) : unfoldableHead env (.fvar i t) = false := rfl

theorem unfoldableHead_ind (C : Name) (us : List Level) (x : Expr) {cv : ConstantVal} {caps : IndCaps}
    (h : env.find? C = some (.indInfo cv caps)) :
    unfoldableHead env (.app (.const C us) x) = false := by
  simp [unfoldableHead, Expr.getAppFn, h]

theorem quickDefEq_fvar_app (i : Nat) (t : Expr) (f x : Expr) :
    quickDefEq mode r d (.fvar i t) (.app f x) = .ok none ∧
    quickDefEq mode r d (.app f x) (.fvar i t) = .ok none := by
  constructor <;>
  simp [quickDefEq, pure, Except.pure]

theorem propIrrel_fvar_sort (i : Nat) (s : Level) (y : Expr) :
    propIrrel r env d (.fvar i (.sort s)) y = .ok false ∧
    propIrrel r env d y (.fvar i (.sort s)) = .ok false := by
  constructor <;>
  simp [propIrrel, notProofFast, proofPW, headProofPW, typeSortPW, typeSortPWGo, PropWhen.isProp,
    pure, Except.pure]

theorem lazyDeltaReduction_unknown {x y : Expr} (hoff : defeqOffset r d x y = .ok none)
    (hx : x.hasFvar = true)
    (hux : unfoldableHead env x = false) (huy : unfoldableHead env y = false) :
    lazyDeltaReduction mode false r env d defeqLoopFuel x y = .ok (.unknown x y) := by
  obtain ⟨n, hn⟩ := defeqLoopFuel_succ
  rw [hn]
  simp [lazyDeltaReduction, lazyDeltaStep, hoff, hx, hux, huy, bind, Except.bind, pure,
    Except.pure]

end Lazy

section Body

variable (mode : CheckMode) (r : CoreFns) (env : Env) (d : Nat)

theorem defeqLazy_rigid {x y : Expr} (hq : quickDefEq mode r d x y = .ok none)
    (hp : propIrrel r env d x y = .ok false)
    (hwx : r.whnfCore true d x = .ok x) (hwy : r.whnfCore true d y = .ok y)
    (hl : lazyDeltaReduction mode false r env d defeqLoopFuel x y = .ok (.unknown x y))
    (hproj : defeqProjPair mode r env d x y = .ok false)
    (hhx : x.headIsProj = false) (hhy : y.headIsProj = false)
    (hst : defeqStuck mode r env d x y = .ok false) :
    defeqLazy mode false r env d x y = .ok false := by
  unfold defeqLazy
  simp [bind, Except.bind, hq, hp, hwx, hwy, hl, hproj, hhx, hhy, hst]

theorem defeqBody_rigid {x y : Expr} (hxy : (x == y) = false)
    (h1 : ctorTargetFor env false x y = none) (h2 : ctorTargetFor env false y x = none)
    (hl : defeqLazy mode false r env d x y = .ok false) :
    defeqBody mode false r env d x y = .ok false := by
  unfold defeqBody
  simp [hxy, h1, h2, hl]

theorem defeqStuck_fvar_app (i : Nat) (t f x : Expr) :
    defeqStuck mode r env d (.fvar i t) (.app f x) = stuckIrrel r env d (.fvar i t) (.app f x) ∧
    defeqStuck mode r env d (.app f x) (.fvar i t) = stuckIrrel r env d (.app f x) (.fvar i t) := by
  constructor <;> rfl

theorem etaFree_fvar (i : Nat) (t : Expr) :
    etaCtorShape env (.fvar i t) = false ∧ etaCtorPartial env (.fvar i t) = none := by
  simp [etaCtorShape, etaCtorPartial, Expr.getAppFn]

theorem etaFree_ind (C : Name) (us : List Level) (x : Expr) {cv : ConstantVal} {caps : IndCaps}
    (h : env.find? C = some (.indInfo cv caps)) :
    etaCtorShape env (.app (.const C us) x) = false ∧
      etaCtorPartial env (.app (.const C us) x) = none := by
  simp [etaCtorShape, etaCtorPartial, Expr.getAppFn, h]

/-- **The rigid comparison, against an abstract knot record.** -/
theorem defeqBody_fvar_app {i : Nat} {s rr : Level} {C : Name} {us : List Level} {x : Expr} (hxf : x.hasFvar = true)
    {cv : ConstantVal} {caps : IndCaps} (hC : env.find? C = some (.indInfo cv caps))
    (hne : C ≠ natSuccName)
    (hia : r.inferIO d (.fvar i (.sort s)) = .ok (.sort s))
    (hib : r.inferIO d (.app (.const C us) x) = .ok (.sort rr))
    (hs : ∀ u, r.inferIO d (.sort u) = .ok (.sort (.succ u)))
    (hw : ∀ u, r.whnf d (.sort u) = .ok (.sort u))
    (hwa : r.whnfCore true d (.fvar i (.sort s)) = .ok (.fvar i (.sort s)))
    (hwb : r.whnfCore true d (.app (.const C us) x) =
      .ok (.app (.const C us) x)) :
    defeqBody mode false r env d (.fvar i (.sort s)) (.app (.const C us) x) = .ok false ∧
    defeqBody mode false r env d (.app (.const C us) x) (.fvar i (.sort s)) = .ok false := by
  have hfv : (Expr.app (.const C us) x).hasFvar = true := by
    simp [Expr.hasFvar, hxf]
  have hne1 : ((Expr.fvar i (.sort s)) == Expr.app (.const C us) x) = false := by
    simp [beq_eq_false_iff_ne]
  have hne2 : ((Expr.app (.const C us) x) == Expr.fvar i (.sort s)) = false := by
    simp [beq_eq_false_iff_ne]
  have ct1 : ctorTargetFor env false (.fvar i (.sort s)) (.app (.const C us) x) = none := by
    simp [ctorTargetFor, Expr.hasFvar]
  have ct2 : ctorTargetFor env false (.app (.const C us) x) (.fvar i (.sort s)) = none := by
    simp [ctorTargetFor, Expr.hasFvar, hxf]
  have ef := etaFree_fvar env i (.sort s)
  have ei := etaFree_ind env C us x hC
  obtain ⟨o1, o2⟩ := defeqOffset_fvar_app r d i (.sort s) C us x hne
  obtain ⟨q1, q2⟩ := quickDefEq_fvar_app mode r d i (.sort s) (.const C us) x
  obtain ⟨p1, p2⟩ := propIrrel_fvar_sort r env d i s (.app (.const C us) x)
  obtain ⟨k1, k2⟩ := defeqStuck_fvar_app mode r env d i (.sort s) (.const C us) x
  have u1 := unfoldableHead_fvar env i (.sort s)
  have u2 := unfoldableHead_ind env C us x hC
  constructor
  · refine defeqBody_rigid mode r env d hne1 ct1 ct2 (defeqLazy_rigid mode r env d q1 p1 hwa hwb
      (lazyDeltaReduction_unknown mode r env d o1 (by simp [Expr.hasFvar]) u1 u2)
      (by simp [defeqProjPair, pure, Except.pure]) (by simp [Expr.headIsProj, Expr.getAppFn])
      (by simp [Expr.headIsProj, Expr.getAppFn]) ?_)
    rw [k1]
    exact stuckIrrel_rigid r env d hia hib hs hw ef.1 ef.2 ei.1 ei.2
  · refine defeqBody_rigid mode r env d hne2 ct2 ct1 (defeqLazy_rigid mode r env d q2 p2 hwb hwa
      (lazyDeltaReduction_unknown mode r env d o2 hfv u2 u1)
      (by simp [defeqProjPair, pure, Except.pure]) (by simp [Expr.headIsProj, Expr.getAppFn])
      (by simp [Expr.headIsProj, Expr.getAppFn]) ?_)
    rw [k2]
    exact stuckIrrel_rigid r env d hib hia hs hw ei.1 ei.2 ef.1 ef.2

end Body

section Pure

variable (env : Env) (d : Nat)

theorem pure_inferIO_sort (u : Level) :
    (pureFns .verified false env).inferIO d (.sort u) = .ok (.sort (.succ u)) := by
  rw [inferTypeIO_def, inferTypeIO_unfold]; rfl

theorem pure_inferIO_fvar {i : Nat} (hi : i < d) (t : Expr) :
    (pureFns .verified false env).inferIO d (.fvar i t) = .ok t := by
  rw [inferTypeIO_def, inferTypeIO_unfold]
  simp [inferBodyIO, hi, pure, Except.pure]

theorem pure_whnf_sort (u : Level) :
    (pureFns .verified false env).whnf d (.sort u) = .ok (.sort u) := by
  rw [whnf_def]; exact whnf_sort env d u

theorem pure_whnfCore_fvar (i : Nat) (t : Expr) :
    (pureFns .verified false env).whnfCore true d (.fvar i t) = .ok (.fvar i t) := by
  rw [whnfCore_def, whnfCore_unfold]; rfl

theorem pure_whnfCore_ind_app {C : Name} (us : List Level) (x : Expr) {cv : ConstantVal}
    {caps : IndCaps} (hC : env.find? C = some (.indInfo cv caps)) :
    (pureFns .verified false env).whnfCore true d (.app (.const C us) x) =
      .ok (.app (.const C us) x) := by
  have hc : (pureFns .verified false env).whnfCore true d (.const C us) = .ok (.const C us) := by
    rw [whnfCore_def, whnfCore_unfold]; rfl
  have hi : iotaRec .verified (pureFns .verified false env) env d (.app (.const C us) x) =
      .ok none := by
    rw [Cached.iotaRec_notrec (c := C) (us := us) rfl]
    · rfl
    · intro cv mI rP isK rules h
      rw [hC] at h
      cases h
  rw [whnfCore_def, whnfCore_unfold]
  simp only [whnfCoreBody]
  rw [hc]
  simp only [bind, Except.bind]
  rw [hi]
  rfl

end Pure

/-- The io type of a unary former applied to any argument is a sort when its stored type is an
explicit `Π dom, Sort r0`. -/
theorem inferTypeIO_unary_former (env : Env) (d : Nat) (C : Name) (us : List Level) (a : Expr)
    {cv : ConstantVal} {caps : IndCaps} (hC : env.find? C = some (.indInfo cv caps))
    (hlen : us.length = cv.levelParams.length) {dom : Expr} {r0 : Level}
    (hty : cv.type = .forallE dom (.sort r0)) :
    ∃ rr, inferTypeIO .verified false env d (.app (.const C us) a) = .ok (.sort rr) := by
  refine ⟨r0.subst cv.levelParams us, ?_⟩
  rw [inferTypeIO_unfold]
  simp only [inferBodyIO, bind, Except.bind, CoreFns.ioView]
  have h1 : inferTypeIO .verified false env d (.const C us) =
      .ok (cv.type.instantiateLevelParams cv.levelParams us) := by
    rw [inferTypeIO_unfold]
    simp [inferBodyIO, hC, hlen, ConstantInfo.toConstantVal, pure, Except.pure]
  have h2 : (pureFns .verified false env).inferIO d (.const C us) =
      .ok (cv.type.instantiateLevelParams cv.levelParams us) := h1
  have h3 : ∀ t b, (pureFns .verified false env).whnf d (.forallE t b) = .ok (.forallE t b) :=
    fun t b => by rw [whnf_def]; exact whnf_forallE d t b
  simp [h2, hty, Expr.instantiateLevelParams, h3, pure, Except.pure]

/-- **A free variable of a sort never equals an application of an inductive**: the checker's
`isDefEqCore`, at any depth above the variable, answers `false`, in both orientations. -/
theorem isDefEqCore_fvar_app_ind_arg (env : Env) (d i : Nat) (hi : i < d) (s rr : Level)
    (C : Name) (us : List Level) {x : Expr} (hxf : x.hasFvar = true) {cv : ConstantVal}
    {caps : IndCaps} (hC : env.find? C = some (.indInfo cv caps)) (hne : C ≠ natSuccName)
    (hio : inferTypeIO .verified false env d (.app (.const C us) x) = .ok (.sort rr)) :
    isDefEqCore .verified false env d (.fvar i (.sort s)) (.app (.const C us) x) = .ok false ∧
    isDefEqCore .verified false env d (.app (.const C us) x) (.fvar i (.sort s)) = .ok false := by
  rw [isDefEqCore_unfold, isDefEqCore_unfold]
  exact defeqBody_fvar_app .verified (pureFns .verified false env) env d hxf hC hne
    (pure_inferIO_fvar env d hi _) hio (pure_inferIO_sort env d) (pure_whnf_sort env d)
    (pure_whnfCore_fvar env d i _) (pure_whnfCore_ind_app env d us _ hC)

theorem isDefEqCore_fvar_app_ind (env : Env) (d i : Nat) (hi : i < d) (s rr : Level) (C : Name)
    (us : List Level) {cv : ConstantVal} {caps : IndCaps}
    (hC : env.find? C = some (.indInfo cv caps)) (hne : C ≠ natSuccName)
    (hio : inferTypeIO .verified false env d (.app (.const C us) (.fvar i (.sort s))) =
      .ok (.sort rr)) :
    isDefEqCore .verified false env d (.fvar i (.sort s)) (.app (.const C us) (.fvar i (.sort s))) =
      .ok false ∧
    isDefEqCore .verified false env d (.app (.const C us) (.fvar i (.sort s))) (.fvar i (.sort s)) =
      .ok false :=
  isDefEqCore_fvar_app_ind_arg env d i hi s rr C us (x := .fvar i (.sort s)) rfl hC hne hio

section Peel

variable (mode : CheckMode) (r : CoreFns) (env : Env) (d : Nat)

theorem isProofFast_app (f x : Expr) :
    isProofFast env.find? env.findTable? (.app f x) = isProofFast env.find? env.findTable? f := by
  simp [isProofFast, proofPW]

/-- Two applications of one head whose head is not syntactically a proof former. -/
theorem propIrrel_app_sorts {f x y : Expr} {p q : Level}
    (hpf : isProofFast env.find? env.findTable? f = false)
    (hx : r.inferIO d (.app f x) = .ok (.sort p)) (hy : r.inferIO d (.app f y) = .ok (.sort q))
    (hs : ∀ u, r.inferIO d (.sort u) = .ok (.sort (.succ u)))
    (hw : ∀ u, r.whnf d (.sort u) = .ok (.sort u)) :
    propIrrel r env d (.app f x) (.app f y) = .ok false := by
  have h := proofIrrel_sorts r d hx hy hs hw
  unfold proofIrrel at h
  unfold propIrrel
  rw [isProofFast_app, isProofFast_app, hpf]
  by_cases hn : (notProofFast env.find? env.findTable? (.app f x) ||
      notProofFast env.find? env.findTable? (.app f y)) = true
  · simp [hn, pure, Except.pure]
  · simpa [hn] using h

theorem quickDefEq_app_app {f x y : Expr} (hxy : (x == y) = false) :
    quickDefEq mode r d (.app f x) (.app f y) = .ok none := by
  have : ((Expr.app f x) == Expr.app f y) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq] at hxy ⊢
    intro h; exact hxy (Expr.app.inj h).2
  simp [quickDefEq, this, pure, Except.pure]

theorem defeqOffset_app_app (C : Name) (us : List Level) (x y : Expr) (hne : C ≠ natSuccName) :
    defeqOffset r d (.app (.const C us) x) (.app (.const C us) y) = .ok none := by
  simp [defeqOffset, Expr.isNatZero, Expr.isLit, natPred_app _ _ _ hne, pure, Except.pure]

theorem defeqStuck_app_app {C : Name} {us : List Level} {a b : Expr}
    (hrefl : r.defeq d (.const C us) (.const C us) = .ok true)
    (hab : r.defeq d a b = .ok false)
    (hst : stuckIrrel r env d (.app (.const C us) a) (.app (.const C us) b) = .ok false) :
    defeqStuck mode r env d (.app (.const C us) a) (.app (.const C us) b) = .ok false := by
  unfold defeqStuck
  simp [Expr.getAppArgs, Expr.getAppFn, defEqList, hrefl, hab, hst, bind, Except.bind, pure, Except.pure]

/-- **Peeling one unary inductive head**, against an abstract knot record. -/
theorem defeqBody_ind_peel {C : Name} {us : List Level} {a b : Expr} {p q : Level}
    {cv : ConstantVal} {caps : IndCaps} (hC : env.find? C = some (.indInfo cv caps))
    (hne : C ≠ natSuccName) (ha : a.hasFvar = true) (hb : b.hasFvar = true)
    (hpf : isProofFast env.find? env.findTable? (.const C us) = false)
    (hia : r.inferIO d (.app (.const C us) a) = .ok (.sort p))
    (hib : r.inferIO d (.app (.const C us) b) = .ok (.sort q))
    (hs : ∀ u, r.inferIO d (.sort u) = .ok (.sort (.succ u)))
    (hw : ∀ u, r.whnf d (.sort u) = .ok (.sort u))
    (hwa : r.whnfCore true d (.app (.const C us) a) = .ok (.app (.const C us) a))
    (hwb : r.whnfCore true d (.app (.const C us) b) = .ok (.app (.const C us) b))
    (hrefl : r.defeq d (.const C us) (.const C us) = .ok true)
    (hab : r.defeq d a b = .ok false) (hnab : (a == b) = false) :
    defeqBody mode false r env d (.app (.const C us) a) (.app (.const C us) b) = .ok false := by
  have hxy : ((Expr.app (.const C us) a) == Expr.app (.const C us) b) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq] at hnab ⊢
    intro h; exact hnab (Expr.app.inj h).2
  have ct1 : ctorTargetFor env false (.app (.const C us) a) (.app (.const C us) b) = none := by
    simp [ctorTargetFor, Expr.hasFvar, ha]
  have ct2 : ctorTargetFor env false (.app (.const C us) b) (.app (.const C us) a) = none := by
    simp [ctorTargetFor, Expr.hasFvar, hb]
  have ei := etaFree_ind env C us a hC
  have ei' := etaFree_ind env C us b hC
  have u1 := unfoldableHead_ind env C us a hC
  have u2 := unfoldableHead_ind env C us b hC
  refine defeqBody_rigid mode r env d hxy ct1 ct2 (defeqLazy_rigid mode r env d
    (quickDefEq_app_app mode r d hnab) (propIrrel_app_sorts r env d hpf hia hib hs hw) hwa hwb
    (lazyDeltaReduction_unknown mode r env d (defeqOffset_app_app r d C us a b hne)
      (by simp [Expr.hasFvar, ha]) u1 u2)
    (by simp [defeqProjPair, pure, Except.pure]) (by simp [Expr.headIsProj, Expr.getAppFn])
    (by simp [Expr.headIsProj, Expr.getAppFn]) ?_)
  exact defeqStuck_app_app mode r env d hrefl hab
    (stuckIrrel_rigid r env d hia hib hs hw ei.1 ei.2 ei'.1 ei'.2)

end Peel

theorem isProofFast_const_former (env : Env) (C : Name) (us : List Level) {cv : ConstantVal}
    {caps : IndCaps} (hC : env.find? C = some (.indInfo cv caps))
    (hlen : us.length = cv.levelParams.length) {dom : Expr} {r0 : Level}
    (hty : cv.type = .forallE dom (.sort r0)) :
    isProofFast env.find? env.findTable? (.const C us) = false := by
  simp [isProofFast, proofPW, headProofPW, hC, hlen, ConstantInfo.toConstantVal, typeSortPW,
    typeSortPWGo, hty, PropWhen.isProp, Level.substPW, PropWhen.bindZ]

theorem isDefEqCore_const_refl (env : Env) (d : Nat) (C : Name) (us : List Level) :
    isDefEqCore .verified false env d (.const C us) (.const C us) = .ok true := by
  rw [isDefEqCore_unfold]
  simp [defeqBody, pure, Except.pure]

theorem ne_of_isDefEqCore_false {env : Env} {d : Nat} {a b : Expr}
    (h : isDefEqCore .verified false env d a b = .ok false) : (a == b) = false := by
  rw [isDefEqCore_unfold] at h
  unfold defeqBody at h
  cases hab : (a == b)
  · rfl
  · simp [hab, pure, Except.pure] at h

/-- **Peeling one unary inductive head**: if `a` and `b` are definitionally unequal (both with
free variables) and `C a`, `C b` have sort io types, so are `C a` and `C b`. -/
theorem isDefEqCore_ind_peel (env : Env) (d : Nat) (C : Name) (us : List Level) {a b : Expr}
    {p q : Level} {cv : ConstantVal} {caps : IndCaps}
    (hC : env.find? C = some (.indInfo cv caps)) (hne : C ≠ natSuccName)
    (ha : a.hasFvar = true) (hb : b.hasFvar = true)
    (hpf : isProofFast env.find? env.findTable? (.const C us) = false)
    (hia : inferTypeIO .verified false env d (.app (.const C us) a) = .ok (.sort p))
    (hib : inferTypeIO .verified false env d (.app (.const C us) b) = .ok (.sort q))
    (hab : isDefEqCore .verified false env d a b = .ok false) :
    isDefEqCore .verified false env d (.app (.const C us) a) (.app (.const C us) b) = .ok false := by
  rw [isDefEqCore_unfold]
  exact defeqBody_ind_peel .verified (pureFns .verified false env) env d hC hne ha hb hpf hia hib
    (pure_inferIO_sort env d) (pure_whnf_sort env d) (pure_whnfCore_ind_app env d us _ hC)
    (pure_whnfCore_ind_app env d us _ hC) (isDefEqCore_const_refl env d C us) hab
    (ne_of_isDefEqCore_false hab)

/-- The same for a unary former with an explicit `Π dom, Sort r0` stored type: no io premise. -/
theorem isDefEqCore_ind_peel_former (env : Env) (d : Nat) (C : Name) (us : List Level) {a b : Expr}
    {cv : ConstantVal} {caps : IndCaps} (hC : env.find? C = some (.indInfo cv caps))
    (hne : C ≠ natSuccName) (hlen : us.length = cv.levelParams.length) {dom : Expr} {r0 : Level}
    (hty : cv.type = .forallE dom (.sort r0))
    (ha : a.hasFvar = true) (hb : b.hasFvar = true)
    (hab : isDefEqCore .verified false env d a b = .ok false) :
    isDefEqCore .verified false env d (.app (.const C us) a) (.app (.const C us) b) = .ok false := by
  obtain ⟨p, hp⟩ := inferTypeIO_unary_former env d C us a hC hlen hty
  obtain ⟨q, hq⟩ := inferTypeIO_unary_former env d C us b hC hlen hty
  exact isDefEqCore_ind_peel env d C us hC hne ha hb (isProofFast_const_former env C us hC hlen hty)
    hp hq hab

end VLean.FamilySoundness.NestedRigidCompare
