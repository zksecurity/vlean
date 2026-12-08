import Proof.Families.NestedAliasCompare
import Proof.Families.NestedHeadReduction

/-!
# A type against its parameter wrapper

`isDefEqCore .verified false env d` answers `true` on `T` against `c.{ℓ} T x`, in both orientations,
when `c` is a stored definition `fun (α : Sort u) (_ : S) => α` (the shape of `optParam` and
`autoParam`) whose type is a `∀` telescope ending in a sort, and `T` is a closed type that is
rigid for the comparison: a `∀`, a free-variable application spine, or an inert family application
(`TRigid`). The walk is `NestedAliasCompare`'s: no constructor shortcut, no quick verdict, no proof
irrelevance (the wrapper's datum is never a proof, whatever its arguments), both sides `whnfCore`
stable, no offset, no literal reduction (the wrapper's levels are non-empty), and the first
lazy-delta step unfolds the wrapper by two beta steps to `T`, which `quickDefEq` equates with `T`.

The wrapper definition is the hypothesis: the lookup must be authenticated (`WrapperDef`), and
nothing here claims a wrapper that the core does not unfold. The theorem is for one wrapper level
`ℓ` (the wrappers have one universe parameter), any second argument `x`.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedWrapperCompare
open ConLeche VLean.FamilySoundness.NestedAliasCompare VLean.FamilySoundness.NestedHeadReduction
  VLean.FamilySoundness.NestedRigidCompare
  VLean.Families.NestedLiteralWhnf

/-- **An authenticated wrapper definition**: `c.{u} := fun (α : Sort u) (_ : S) => α`, typed by a
two-binder `∀` telescope ending in a sort. -/
structure WrapperDef (env : Env) (c u : Name) (S : Expr) : Prop where
  stored : ∃ (cv : ConstantVal) (hint : ReducibilityHint) (A₁ A₂ : Expr) (v : Level),
    env.find? c = some (.defnInfo cv (.lam (.sort (.param u)) (.lam S (.bvar 1))) hint) ∧
    cv.levelParams = [u] ∧ cv.type = .forallE A₁ (.forallE A₂ (.sort v))

/-- The wrapper applied to a type and a second argument at one level. -/
def wrap (c : Name) (ℓ : Level) (T x : Expr) : Expr := .app (.app (.const c [ℓ]) T) x

/-! ## The wrapper side -/

section Wrapper
variable {env : Env} {c u : Name} {S : Expr} (wd : WrapperDef env c u S) (ℓ : Level) (T x : Expr)

include wd in
theorem WrapperDef.notProof : notProofFast env.find? env.findTable? (wrap c ℓ T x) = true := by
  obtain ⟨cv, hint, A₁, A₂, v, hc, hl, hty⟩ := wd.stored
  simp [wrap, notProofFast, proofPW, headProofPW, hc, hl, hty, typeSortPW, typeSortPWGo,
    Level.substPW, PropWhen.isProp, PropWhen.bindZ, ConstantInfo.toConstantVal]

include wd in
theorem WrapperDef.unfoldable : unfoldableHead env (wrap c ℓ T x) = true := by
  obtain ⟨cv, hint, A₁, A₂, v, hc, hl, hty⟩ := wd.stored
  simp [wrap, unfoldableHead, Expr.getAppFn, hc, hl]

include wd in
theorem WrapperDef.unfold (hT0 : T.looseBVarsBounded 0 = true) :
    ∃ w, unfoldDefinition env (wrap c ℓ T x) = some w ∧ HeadSteps w T := by
  obtain ⟨cv, hint, A₁, A₂, v, hc, hl, hty⟩ := wd.stored
  refine ⟨.app (.app (.lam ((Expr.sort (.param u)).instantiateLevelParams [u] [ℓ])
    (.lam (S.instantiateLevelParams [u] [ℓ]) (.bvar 1))) T) x, ?_, ?_⟩
  · simp [wrap, unfoldDefinition, Expr.getAppFn, hc, hl, Expr.getAppArgs, Expr.instantiateLevelParams,
      Expr.mkAppN]
  · have step1 := HeadSteps.app (HeadSteps.beta ((Expr.sort (.param u)).instantiateLevelParams [u] [ℓ])
      (.lam (S.instantiateLevelParams [u] [ℓ]) (.bvar 1)) T) x
    have step2 := HeadSteps.beta ((S.instantiateLevelParams [u] [ℓ]).instantiate1 T 0) T x
    have e : (Expr.lam (S.instantiateLevelParams [u] [ℓ]) (.bvar 1)).instantiate1 T 0 =
        .lam ((S.instantiateLevelParams [u] [ℓ]).instantiate1 T 0) T := by
      simp [Expr.instantiate1]
    rw [e] at step1
    have e2 : T.instantiate1 x 0 = T := Expr.instantiate1_eq_self hT0
    rw [e2] at step2
    exact HeadSteps.trans step1 step2

end Wrapper

/-! ## Stuck spines -/

/-- An application spine of the constant `c` at levels `us`. -/
inductive HeadSpine (c : Name) (us : List Level) : Expr → Prop
  | const : HeadSpine c us (.const c us)
  | app {f : Expr} (h : HeadSpine c us f) (a : Expr) : HeadSpine c us (.app f a)

theorem HeadSpine.head {c : Name} {us : List Level} {e : Expr} (h : HeadSpine c us e) :
    e.getAppFn = .const c us := by
  induction h with
  | const => rfl
  | app _ a ih => simpa [Expr.getAppFn] using ih

/-- **A spine of a constant that is no recursor is `whnfCore`-stable**, at either cheapness. -/
theorem HeadSpine.whnfCore {mode : CheckMode} {eager : Bool} {env : Env} {c : Name}
    {us : List Level} {e : Expr} (h : HeadSpine c us e)
    (notRec : ∀ cv mI rP isK rules, env.find? c = some (.recInfo cv mI rP isK rules) → False)
    (d : Nat) (cheap : Bool) : ConLeche.whnfCore mode eager env d e cheap = .ok e := by
  induction h with
  | const => rw [whnfCore_unfold]; rfl
  | @app f hf a ih =>
    have hc : (pureFns mode eager env).whnfCore cheap d f = .ok f := by rw [whnfCore_def]; exact ih
    have hi : iotaRec mode (pureFns mode eager env) env d (.app f a) = .ok none := by
      rw [Cached.iotaRec_notrec (c := c) (us := us) (by simpa [Expr.getAppFn] using hf.head) notRec]
      rfl
    have hnl : ∀ x y, f ≠ .lam x y := by
      intro x y e; subst e; cases hf
    rw [whnfCore_unfold]
    simp only [whnfCoreBody]
    rw [hc]
    simp only [bind, Except.bind]
    cases f with
    | lam x y => exact absurd rfl (hnl x y)
    | _ => rw [hi]; rfl

/-! ## The rigid side -/

/-- **A type rigid for the comparison with its wrapper**: closed, `whnfCore`-stable, not unfoldable, not
a projection, no constructor target, no literal reduction, no offset form. -/
structure TRigid (env : Env) (d : Nat) (T : Expr) : Prop where
  closed : T.looseBVarsBounded 0 = true
  whnfCore : ConLeche.whnfCore .verified false env d T true = .ok T
  unfold : unfoldableHead env T = false
  proj : T.headIsProj = false
  ctor : ctorTarget env T = none
  nat : reduceNat (pureFns .verified false env) env d T = .ok none
  zero : T.isNatZero = false
  lit : T.isLit = false
  pred : T.natPred? = none

theorem T_ne_wrap (c : Name) (ℓ : Level) (T x : Expr) : (T == wrap c ℓ T x) = false := by
  have : T ≠ wrap c ℓ T x := by
    intro h
    have := congrArg sizeOf h
    simp [wrap] at this
    omega
  simpa using this

section Delta
variable {env : Env} {c u : Name} {S : Expr} (wd : WrapperDef env c u S) (ℓ : Level) {T : Expr} (x : Expr)
  {d : Nat} (hT : TRigid env d T)

include wd hT in
theorem wrap_unfolds_to : ∃ w, unfoldDefinition env (wrap c ℓ T x) = some w ∧
    (pureFns .verified false env).whnfCore true d w = .ok T := by
  obtain ⟨w, hw, hs⟩ := wd.unfold ℓ T x hT.closed
  refine ⟨w, hw, ?_⟩
  show ConLeche.whnfCore .verified false env d w true = .ok T
  rw [hs.core .verified false env d true]
  exact hT.whnfCore

theorem reduceNat_wrap (r : CoreFns) (c : Name) (ℓ : Level) (T x : Expr) :
    reduceNat r env d (wrap c ℓ T x) = .ok none := by
  simp [wrap, ConLeche.reduceNat, pure, Except.pure]

theorem defeqOffset_wrap (r : CoreFns) (hT : TRigid env d T) (c : Name) (ℓ : Level) (x : Expr) :
    defeqOffset r d T (wrap c ℓ T x) = .ok none ∧ defeqOffset r d (wrap c ℓ T x) T = .ok none := by
  constructor <;>
  simp [defeqOffset, hT.zero, hT.lit, hT.pred, wrap, Expr.isNatZero, Expr.isLit, Expr.natPred?, pure,
    Except.pure]

include wd hT in
theorem lazyDelta_wrap_right :
    lazyDeltaReduction .verified false (pureFns .verified false env) env d defeqLoopFuel T
      (wrap c ℓ T x) = .ok (.verdict true) := by
  obtain ⟨w, hw, hw2⟩ := wrap_unfolds_to wd ℓ x hT
  obtain ⟨n, hn⟩ := defeqLoopFuel_succ
  obtain ⟨o1, -⟩ := defeqOffset_wrap (env := env) (d := d) (pureFns .verified false env) hT c ℓ x
  rw [hn]
  have hq : quickDefEq .verified (pureFns .verified false env) d T T = .ok (some true) := by
    simp [quickDefEq, pure, Except.pure]
  simp [lazyDeltaReduction, lazyDeltaStep, o1, hT.nat, reduceNat_wrap, hT.unfold,
    wd.unfoldable ℓ T x, tryUnfoldProjApp, hT.proj, hw, hw2, deltaQuick, hq, bind, Except.bind, pure,
    Except.pure]

include wd hT in
theorem lazyDelta_wrap_left :
    lazyDeltaReduction .verified false (pureFns .verified false env) env d defeqLoopFuel
      (wrap c ℓ T x) T = .ok (.verdict true) := by
  obtain ⟨w, hw, hw2⟩ := wrap_unfolds_to wd ℓ x hT
  obtain ⟨n, hn⟩ := defeqLoopFuel_succ
  obtain ⟨-, o2⟩ := defeqOffset_wrap (env := env) (d := d) (pureFns .verified false env) hT c ℓ x
  rw [hn]
  have hq : quickDefEq .verified (pureFns .verified false env) d T T = .ok (some true) := by
    simp [quickDefEq, pure, Except.pure]
  simp [lazyDeltaReduction, lazyDeltaStep, o2, hT.nat, reduceNat_wrap, hT.unfold,
    wd.unfoldable ℓ T x, tryUnfoldProjApp, hT.proj, hw, hw2, deltaQuick, hq, bind, Except.bind, pure,
    Except.pure]

end Delta

theorem wrap_ne_T (c : Name) (ℓ : Level) (T x : Expr) : (wrap c ℓ T x == T) = false := by
  have : wrap c ℓ T x ≠ T := by
    intro h
    have := congrArg sizeOf h
    simp [wrap] at this
    omega
  simpa using this

theorem quickDefEq_wrap (mode : CheckMode) (r : CoreFns) (d : Nat) (c : Name) (ℓ : Level)
    (T x : Expr) :
    quickDefEq mode r d T (wrap c ℓ T x) = .ok none ∧ quickDefEq mode r d (wrap c ℓ T x) T = .ok none := by
  constructor
  · unfold quickDefEq
    rw [if_neg (by simp [T_ne_wrap c ℓ T x])]
    cases T <;> simp [wrap, pure, Except.pure]
  · unfold quickDefEq
    rw [if_neg (by simp [wrap_ne_T c ℓ T x])]
    cases T <;> simp [wrap, pure, Except.pure]

section Compare
variable {env : Env} {c u : Name} {S : Expr} (wd : WrapperDef env c u S) (ℓ : Level) {T : Expr} (x : Expr)
  {d : Nat} (hT : TRigid env d T)

include wd in
theorem ctorTargetFor_wrap (eager : Bool) (o : Expr) :
    ctorTargetFor env eager o (wrap c ℓ T x) = none := by
  obtain ⟨cv, hint, A₁, A₂, v, hc, hl, hty⟩ := wd.stored
  unfold ctorTargetFor
  split <;> simp [ctorTarget, wrap, Expr.getAppFn, hc]

include hT in
theorem ctorTargetFor_T (eager : Bool) (o : Expr) : ctorTargetFor env eager o T = none := by
  unfold ctorTargetFor
  split <;> simp [hT.ctor]

include wd hT in
/-- **A rigid type compares equal to its wrapper**, in both orientations. -/
theorem isDefEqCore_wrapper :
    isDefEqCore .verified false env d T (wrap c ℓ T x) = .ok true ∧
    isDefEqCore .verified false env d (wrap c ℓ T x) T = .ok true := by
  have wnf : (pureFns .verified false env).whnfCore true d (wrap c ℓ T x) = .ok (wrap c ℓ T x) := by
    obtain ⟨cv, hint, A₁, A₂, v, hc, hl, hty⟩ := wd.stored
    show ConLeche.whnfCore .verified false env d (wrap c ℓ T x) true = _
    exact HeadSpine.whnfCore (.app (.app .const _) _) (fun cv mI rP isK rules h => by
      rw [hc] at h; cases h) d true
  have wT : (pureFns .verified false env).whnfCore true d T = .ok T := hT.whnfCore
  have np := wd.notProof ℓ T x
  obtain ⟨q1, q2⟩ := quickDefEq_wrap .verified (pureFns .verified false env) d c ℓ T x
  rw [isDefEqCore_unfold, isDefEqCore_unfold]
  refine ⟨?_, ?_⟩
  · exact defeqBody_alias .verified (pureFns .verified false env) env d (T_ne_wrap c ℓ T x)
      (ctorTargetFor_wrap wd ℓ x false T) (ctorTargetFor_T hT false _) q1
      (by simp [propIrrel, np, pure, Except.pure]) wT wnf (lazyDelta_wrap_right wd ℓ x hT)
  · exact defeqBody_alias .verified (pureFns .verified false env) env d (wrap_ne_T c ℓ T x)
      (ctorTargetFor_T hT false _) (ctorTargetFor_wrap wd ℓ x false T) q2
      (by simp [propIrrel, np, pure, Except.pure]) wnf wT (lazyDelta_wrap_left wd ℓ x hT)

end Compare

/-! ## The rigid shapes -/

section Shapes
variable (env : Env) (d : Nat)

/-- A closed `∀` is rigid. -/
theorem TRigid.pi (a b : Expr) (hc : (Expr.forallE a b).looseBVarsBounded 0 = true) :
    TRigid env d (.forallE a b) where
  closed := hc
  whnfCore := by rw [whnfCore_unfold]; rfl
  unfold := by simp [unfoldableHead, Expr.getAppFn]
  proj := by simp [Expr.headIsProj, Expr.getAppFn]
  ctor := by simp [ctorTarget, Expr.getAppFn]
  nat := by simp [ConLeche.reduceNat, pure, Except.pure]
  zero := rfl
  lit := rfl
  pred := rfl

theorem FvarSpine.whnfCore' {mode : CheckMode} {eager : Bool} {env : Env} {e : Expr}
    (h : VLean.Families.NestedLiteralWalk.FvarSpine e) (d : Nat) (cheap : Bool) :
    ConLeche.whnfCore mode eager env d e cheap = .ok e := by
  induction h with
  | fvar i ty => rw [whnfCore_unfold]; rfl
  | @app f hf a ih =>
    have hc : (pureFns mode eager env).whnfCore cheap d f = .ok f := by rw [whnfCore_def]; exact ih
    have hi : iotaRec mode (pureFns mode eager env) env d (.app f a) = .ok none := by
      rw [Cached.iotaRec_notconst (fun c us he => by
        obtain ⟨i, ty, h2⟩ := VLean.Families.NestedLiteralWalk.FvarSpine.head hf
        simp [Expr.getAppFn] at he h2; rw [h2] at he; cases he)]
      rfl
    have hnl : ∀ x y, f ≠ .lam x y := by
      intro x y e; subst e; cases hf
    rw [whnfCore_unfold]
    simp only [whnfCoreBody]
    rw [hc]
    simp only [bind, Except.bind]
    cases f with
    | lam x y => exact absurd rfl (hnl x y)
    | _ => rw [hi]; rfl

/-- A closed free-variable application spine is rigid. -/
theorem TRigid.fvarSpine {T : Expr} (h : VLean.Families.NestedLiteralWalk.FvarSpine T)
    (hc : T.looseBVarsBounded 0 = true) : TRigid env d T where
  closed := hc
  whnfCore := FvarSpine.whnfCore' h d true
  unfold := by
    have := h.unfold (env := env)
    simp [unfoldableHead, unfoldDefinition] at this ⊢
    obtain ⟨i, ty, hh⟩ := h.head
    simp [hh]
  proj := by
    obtain ⟨i, ty, hh⟩ := h.head
    simp [Expr.headIsProj, hh]
  ctor := by
    obtain ⟨i, ty, hh⟩ := h.head
    simp [ctorTarget, hh]
  nat := h.reduceNat _ d
  zero := by cases h <;> simp [Expr.isNatZero]
  lit := by cases h <;> simp [Expr.isLit]
  pred := by
    cases h with
    | fvar => rfl
    | app hf a =>
      obtain ⟨i, ty, hh⟩ := hf.head
      cases hf <;> simp [Expr.natPred?]

theorem HeadSpine.of_inert {env : Env} {C : Name} {us : List Level} {T : Expr}
    (h : InertSpine env C us T) : HeadSpine C us T := by
  induction h with
  | const => exact .const
  | app _ a ih => exact .app ih a

/-- A closed application of a stored inductive family (no `Nat` operation, not `Nat.zero`) is
rigid. -/
theorem TRigid.ind {T : Expr} {C : Name} {us : List Level} {cv : ConstantVal} {caps : IndCaps}
    (h : InertSpine env C us T) (hind : env.find? C = some (.indInfo cv caps))
    (hnz : C ≠ natZeroName) (hc : T.looseBVarsBounded 0 = true) : TRigid env d T where
  closed := hc
  whnfCore := (HeadSpine.of_inert h).whnfCore h.notRec d true
  unfold := by
    have hh := h.head
    simp [unfoldableHead, hh, hind]
  proj := by
    have hh := h.head
    simp [Expr.headIsProj, hh]
  ctor := by
    have hh := h.head
    simp [ctorTarget, hh, hind]
  nat := h.reduceNat _ d
  zero := by
    cases h with
    | const => cases us <;> simp [Expr.isNatZero, hnz]
    | app _ _ => simp [Expr.isNatZero]
  lit := by cases h <;> simp [Expr.isLit]
  pred := by
    have nn := h.notNat
    have hs : C ≠ natSuccName := fun e => nn (Or.inl e)
    cases h with
    | const => simp [Expr.natPred?]
    | app hf a =>
      cases hf with
      | const => cases us <;> simp [Expr.natPred?, hs]
      | app _ _ => simp [Expr.natPred?]

end Shapes

/-! ## The shapes' comparisons -/

section Named
variable {env : Env} {c u : Name} {S : Expr} (wd : WrapperDef env c u S) (ℓ : Level) (x : Expr) (d : Nat)

include wd in
/-- **A closed `∀` against its wrapper.** -/
theorem isDefEqCore_wrapper_pi (a b : Expr) (hc : (Expr.forallE a b).looseBVarsBounded 0 = true) :
    isDefEqCore .verified false env d (.forallE a b) (wrap c ℓ (.forallE a b) x) = .ok true ∧
    isDefEqCore .verified false env d (wrap c ℓ (.forallE a b) x) (.forallE a b) = .ok true :=
  isDefEqCore_wrapper wd ℓ x (TRigid.pi env d a b hc)

include wd in
/-- **A closed free-variable application against its wrapper.** -/
theorem isDefEqCore_wrapper_fvar {T : Expr} (h : VLean.Families.NestedLiteralWalk.FvarSpine T)
    (hc : T.looseBVarsBounded 0 = true) :
    isDefEqCore .verified false env d T (wrap c ℓ T x) = .ok true ∧
    isDefEqCore .verified false env d (wrap c ℓ T x) T = .ok true :=
  isDefEqCore_wrapper wd ℓ x (TRigid.fvarSpine env d h hc)

include wd in
/-- **A closed stored-family application against its wrapper.** -/
theorem isDefEqCore_wrapper_ind {T : Expr} {C : Name} {us : List Level} {cv : ConstantVal}
    {caps : IndCaps} (h : InertSpine env C us T) (hind : env.find? C = some (.indInfo cv caps))
    (hnz : C ≠ natZeroName) (hc : T.looseBVarsBounded 0 = true) :
    isDefEqCore .verified false env d T (wrap c ℓ T x) = .ok true ∧
    isDefEqCore .verified false env d (wrap c ℓ T x) T = .ok true :=
  isDefEqCore_wrapper wd ℓ x (TRigid.ind env d h hind hnz hc)

end Named

end VLean.FamilySoundness.NestedWrapperCompare
