import Proof.Families.NestedRigidCompare
import Proof.Families.NestedLiteralInference

/-!
# A transparent nullary alias against its target

`isDefEqCore .verified false env d` answers `true` on `const N []` against `const C []` in both
orientations, when `N` is stored as a definition `N := C` (no universe parameters, type `Sort s`)
and `C` as an inductive family with no universe parameters and the same type. The walk: no
constructor shortcut (neither side is a constructor), no quick verdict and no proof irrelevance (the
datum of a constant whose type is a sort is never a proposition), the constants are `whnfCore`
normal, and the first lazy-delta step unfolds the alias (the target does not unfold) to the target,
which `quickDefEq` equates syntactically. The definition's hint plays no part.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedAliasCompare
open ConLeche VLean.FamilySoundness.NestedRigidCompare VLean.FamilySoundness.NestedLiteralInference

section Walk

variable (mode : CheckMode) (r : CoreFns) (env : Env) (d : Nat)

theorem defeqOffset_const_const (N C : Name) (hC : C ≠ natZeroName) :
    defeqOffset r d (.const N []) (.const C []) = .ok none ∧
    defeqOffset r d (.const C []) (.const N []) = .ok none := by
  constructor <;>
  simp [defeqOffset, Expr.isNatZero, Expr.isLit, Expr.natPred?, hC, pure, Except.pure]

theorem reduceNat_const (c : Name) : reduceNat r env d (.const c []) = .ok none := by
  simp [ConLeche.reduceNat, pure, Except.pure]

theorem notProofFast_const {c : Name} {ci : ConstantInfo} (hc : env.find? c = some ci)
    (hl : ci.toConstantVal.levelParams = []) {s : Level} (ht : ci.toConstantVal.type = .sort s) :
    notProofFast env.find? env.findTable? (.const c []) = true := by
  simp [notProofFast, proofPW, headProofPW, hc, hl, ht, typeSortPW, typeSortPWGo, Level.substPW,
    PropWhen.isProp, PropWhen.bindZ]

theorem propIrrel_notProof {x y : Expr} (hx : notProofFast env.find? env.findTable? x = true) :
    propIrrel r env d x y = .ok false := by
  simp [propIrrel, hx, pure, Except.pure]

theorem propIrrel_notProof' {x y : Expr} (hy : notProofFast env.find? env.findTable? y = true) :
    propIrrel r env d x y = .ok false := by
  simp [propIrrel, hy, pure, Except.pure]

theorem quickDefEq_const_const {N C : Name} (hne : N ≠ C) :
    quickDefEq mode r d (.const N []) (.const C []) = .ok none := by
  have : ((Expr.const N []) == Expr.const C []) = false := by simp [beq_eq_false_iff_ne, hne]
  simp [quickDefEq, this, pure, Except.pure]

theorem whnfCore_const (c : Name) (us : List Level) :
    (pureFns .verified false env).whnfCore true d (.const c us) = .ok (.const c us) := by
  rw [whnfCore_def, whnfCore_unfold]; rfl

/-- An alias unfolds to its target, in one lazy-delta iteration. -/
theorem lazyDelta_alias_left {N C : Name} {cvN : ConstantVal} {hint : ReducibilityHint}
    (hN : env.find? N = some (.defnInfo cvN (.const C []) hint)) (hlN : cvN.levelParams = [])
    {cvC : ConstantVal} {caps : IndCaps} (hC : env.find? C = some (.indInfo cvC caps))
    (hnz : C ≠ natZeroName)
    (hw : r.whnfCore true d (.const C []) = .ok (.const C [])) :
    lazyDeltaReduction mode false r env d defeqLoopFuel (.const N []) (.const C []) =
      .ok (.verdict true) := by
  obtain ⟨n, hn⟩ := defeqLoopFuel_succ
  obtain ⟨o1, -⟩ := defeqOffset_const_const r d N C hnz
  rw [hn]
  simp [lazyDeltaReduction, lazyDeltaStep, o1, reduceNat_const, unfoldableHead, hN, hC, hlN,
    Expr.hasFvar, Expr.getAppFn, Expr.headIsProj, tryUnfoldProjApp, unfoldDefinition,
    Expr.instantiateLevelParams, Expr.getAppArgs, Expr.mkAppN, hw, deltaQuick, quickDefEq, bind, Except.bind, pure, Except.pure]

theorem lazyDelta_alias_right {N C : Name} {cvN : ConstantVal} {hint : ReducibilityHint}
    (hN : env.find? N = some (.defnInfo cvN (.const C []) hint)) (hlN : cvN.levelParams = [])
    {cvC : ConstantVal} {caps : IndCaps} (hC : env.find? C = some (.indInfo cvC caps))
    (hnz : C ≠ natZeroName)
    (hw : r.whnfCore true d (.const C []) = .ok (.const C [])) :
    lazyDeltaReduction mode false r env d defeqLoopFuel (.const C []) (.const N []) =
      .ok (.verdict true) := by
  obtain ⟨n, hn⟩ := defeqLoopFuel_succ
  obtain ⟨-, o2⟩ := defeqOffset_const_const r d N C hnz
  rw [hn]
  simp [lazyDeltaReduction, lazyDeltaStep, o2, reduceNat_const, unfoldableHead, hN, hC, hlN,
    Expr.hasFvar, Expr.getAppFn, Expr.headIsProj, tryUnfoldProjApp, unfoldDefinition,
    Expr.instantiateLevelParams, Expr.getAppArgs, Expr.mkAppN, hw, deltaQuick, quickDefEq, bind, Except.bind, pure, Except.pure]

theorem defeqBody_alias {x y : Expr} (hxy : (x == y) = false)
    (h1 : ctorTargetFor env false x y = none) (h2 : ctorTargetFor env false y x = none)
    (hq : quickDefEq mode r d x y = .ok none) (hp : propIrrel r env d x y = .ok false)
    (hwx : r.whnfCore true d x = .ok x) (hwy : r.whnfCore true d y = .ok y)
    (hl : lazyDeltaReduction mode false r env d defeqLoopFuel x y = .ok (.verdict true)) :
    defeqBody mode false r env d x y = .ok true := by
  unfold defeqBody defeqLazy
  simp [hxy, h1, h2, bind, Except.bind, hq, hp, hwx, hwy, hl, pure, Except.pure]

end Walk

/-- **An alias compares equal to its target**, in both orientations. -/
theorem isDefEqCore_alias (env : Env) (d : Nat) {N C : Name} {cvN cvC : ConstantVal}
    {hint : ReducibilityHint} {caps : IndCaps} {s : Level}
    (hN : env.find? N = some (.defnInfo cvN (.const C []) hint)) (hlN : cvN.levelParams = [])
    (htN : cvN.type = .sort s)
    (hC : env.find? C = some (.indInfo cvC caps)) (hlC : cvC.levelParams = [])
    (htC : cvC.type = .sort s) (hne : N ≠ C) (hnz : C ≠ natZeroName) :
    isDefEqCore .verified false env d (.const N []) (.const C []) = .ok true ∧
    isDefEqCore .verified false env d (.const C []) (.const N []) = .ok true := by
  have hne' : C ≠ N := fun h => hne h.symm
  have e1 : ((Expr.const N []) == Expr.const C []) = false := by simp [beq_eq_false_iff_ne, hne]
  have e2 : ((Expr.const C []) == Expr.const N []) = false := by simp [beq_eq_false_iff_ne, hne']
  have ctN : ctorTargetFor env false (.const C []) (.const N []) = none := by
    simp [ctorTargetFor, ctorTarget, Expr.hasFvar, Expr.getAppFn, hN]
  have ctC : ctorTargetFor env false (.const N []) (.const C []) = none := by
    simp [ctorTargetFor, ctorTarget, Expr.hasFvar, Expr.getAppFn, hC]
  have ctN' : ctorTargetFor env false (.const N []) (.const C []) = none := ctC
  have pN := notProofFast_const env hN (by simpa [ConstantInfo.toConstantVal] using hlN)
    (s := s) (by simpa [ConstantInfo.toConstantVal] using htN)
  have pC := notProofFast_const env hC (by simpa [ConstantInfo.toConstantVal] using hlC)
    (s := s) (by simpa [ConstantInfo.toConstantVal] using htC)
  have wC := whnfCore_const env d C []
  have wN := whnfCore_const env d N []
  rw [isDefEqCore_unfold, isDefEqCore_unfold]
  refine ⟨?_, ?_⟩
  · exact defeqBody_alias .verified (pureFns .verified false env) env d e1 ctC ctN
      (quickDefEq_const_const .verified _ d hne) (propIrrel_notProof _ env d pN) wN wC
      (lazyDelta_alias_left .verified _ env d hN hlN hC hnz wC)
  · exact defeqBody_alias .verified (pureFns .verified false env) env d e2 ctN ctC
      (quickDefEq_const_const .verified _ d hne')
      (propIrrel_notProof' _ env d pN) wC wN
      (lazyDelta_alias_right .verified _ env d hN hlN hC hnz wC)

/-- The facts that make a constant an alias of an inductive family, both at one sort. -/
structure AliasPair (env : Env) (N C : Name) : Prop where
  ne : N ≠ C
  notZero : C ≠ natZeroName
  alias : ∃ (cvN : ConstantVal) (hint : ReducibilityHint) (s : Level),
    env.find? N = some (.defnInfo cvN (.const C []) hint) ∧ cvN.levelParams = [] ∧
      cvN.type = .sort s
  family : ∃ (cvC : ConstantVal) (caps : IndCaps) (s : Level),
    env.find? C = some (.indInfo cvC caps) ∧ cvC.levelParams = [] ∧ cvC.type = .sort s
  sameSort : ∀ (cvN cvC : ConstantVal) (hint : ReducibilityHint) (caps : IndCaps) (s t : Level),
    env.find? N = some (.defnInfo cvN (.const C []) hint) → cvN.type = .sort s →
    env.find? C = some (.indInfo cvC caps) → cvC.type = .sort t → s = t

theorem AliasPair.run {env : Env} {N C : Name} (h : AliasPair env N C) (d : Nat) :
    isDefEqCore .verified false env d (.const N []) (.const C []) = .ok true ∧
    isDefEqCore .verified false env d (.const C []) (.const N []) = .ok true := by
  obtain ⟨cvN, hint, s, hN, hlN, htN⟩ := h.alias
  obtain ⟨cvC, caps, t, hC, hlC, htC⟩ := h.family
  have := h.sameSort cvN cvC hint caps s t hN htN hC htC
  subst this
  exact isDefEqCore_alias env d hN hlN htN hC hlC htC h.ne h.notZero

/-- A constant of a stored declaration at no levels is typed literally, at any depth. -/
theorem AliasPair.inferN {env : Env} {N C : Name} (h : AliasPair env N C) (d : Nat) :
    ∃ ty, inferTypeCore .verified false env d (.const N []) = .ok ty := by
  obtain ⟨cvN, hint, s, hN, hlN, htN⟩ := h.alias
  exact ⟨_, (LiteralInfer.const d N [] (.defnInfo cvN (.const C []) hint) hN (by simp [ConstantInfo.toConstantVal, hlN])).run .verified false⟩

theorem AliasPair.inferC {env : Env} {N C : Name} (h : AliasPair env N C) (d : Nat) :
    ∃ ty, inferTypeCore .verified false env d (.const C []) = .ok ty := by
  obtain ⟨cvC, caps, t, hC, hlC, htC⟩ := h.family
  exact ⟨_, (LiteralInfer.const d C [] (.indInfo cvC caps) hC (by simp [ConstantInfo.toConstantVal, hlC])).run .verified false⟩

/-- **A parameter pair of a class and a recorded instantiation, literally**: closed over the
parameters, and after the canonical move and member abstraction either syntactically equal, or an
alias with its target. -/
def ParamPairLit (env : Env) (absM : Expr → Expr) (pfvs : List Expr) (a b : Expr) : Prop :=
  a.bvarB = 0 ∧ b.bvarB = 0 ∧ a.fvarB ≤ pfvs.length ∧ b.fvarB ≤ pfvs.length ∧
    (absM (targetCanonParams pfvs a) = absM (targetCanonParams pfvs b) ∨
     ∃ N C, AliasPair env N C ∧
      ((absM (targetCanonParams pfvs a) = .const N [] ∧ absM (targetCanonParams pfvs b) = .const C []) ∨
       (absM (targetCanonParams pfvs a) = .const C [] ∧ absM (targetCanonParams pfvs b) = .const N [])))

/-- Parameter lists matched pairwise. -/
inductive PairsLit (env : Env) (absM : Expr → Expr) (pfvs : List Expr) : List Expr → List Expr → Prop
  | nil : PairsLit env absM pfvs [] []
  | cons {a b : Expr} {as bs : List Expr} (h : ParamPairLit env absM pfvs a b)
      (t : PairsLit env absM pfvs as bs) : PairsLit env absM pfvs (a :: as) (b :: bs)

/-- **The class's parameter matching, from literal pairs.** -/
theorem targetParamsDefEq_of_literal {env : Env} {d : Nat} {absM : Expr → Expr} {pfvs : List Expr} :
    ∀ {as bs : List Expr}, PairsLit env absM pfvs as bs →
      targetParamsDefEq (pureOps .verified) env d absM pfvs as bs = .ok true
  | _, _, .nil => rfl
  | _, _, @PairsLit.cons _ _ _ a b as bs ⟨ha, hb, hfa, hfb, hmatch⟩ hrest => by
    have tail := targetParamsDefEq_of_literal (d := d) hrest
    unfold targetParamsDefEq
    simp only [ha, hb, hfa, hfb, beq_self_eq_true, Bool.true_and, decide_true, ite_true]
    rcases hmatch with heq | ⟨N, C, hp, ho⟩
    · simp [heq, tail]
    · rcases ho with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have hne : (absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b)) = false := by
          rw [e1, e2]; simp [beq_eq_false_iff_ne, hp.ne]
        obtain ⟨t1, i1⟩ := hp.inferN d
        obtain ⟨t2, i2⟩ := hp.inferC d
        have hd : (pureOps .verified).isDefEq env d (absM (targetCanonParams pfvs a))
            (absM (targetCanonParams pfvs b)) = .ok true := by rw [e1, e2]; exact (hp.run d).1
        have j1 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs a)) = .ok t1 := by
          rw [e1]; exact i1
        have j2 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs b)) = .ok t2 := by
          rw [e2]; exact i2
        simp only [hne, j1, j2, hd, tail, bind, Except.bind, pure, Except.pure]
        simp
      · have hne : (absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b)) = false := by
          rw [e1, e2]; simp [beq_eq_false_iff_ne, Ne.symm hp.ne]
        obtain ⟨t1, i1⟩ := hp.inferC d
        obtain ⟨t2, i2⟩ := hp.inferN d
        have hd : (pureOps .verified).isDefEq env d (absM (targetCanonParams pfvs a))
            (absM (targetCanonParams pfvs b)) = .ok true := by rw [e1, e2]; exact (hp.run d).2
        have j1 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs a)) = .ok t1 := by
          rw [e1]; exact i1
        have j2 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs b)) = .ok t2 := by
          rw [e2]; exact i2
        simp only [hne, j1, j2, hd, tail, bind, Except.bind, pure, Except.pure]
        simp

end VLean.FamilySoundness.NestedAliasCompare
