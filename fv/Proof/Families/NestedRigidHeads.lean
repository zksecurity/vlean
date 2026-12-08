import Proof.Families.NestedRigidCompare
import Proof.Families.NestedLiteralInference
import Proof.Families.NestedLevelCompare

/-!
# Rigid inequality of inert heads

Two terms whose heads are free variables or stored inductive formers never unfold, never reduce and
are never constructor targets; the checker's comparison of two such terms ends in `defeqStuck`:
different free variables, different constants, a variable against a constant, spines of different
lengths, or spines whose heads agree and whose arguments are pairwise equal up to one rigidly
unequal pair. Each of these ends in `stuckIrrel`, which answers `false` on two terms whose io types
are sorts of nonzero level. This module derives the checker's `false` from finite lookup and typing
facts (`Inert`, `LiteralInfer`), never assuming a verdict.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRigidHeads
open ConLeche VLean.FamilySoundness.NestedRigidCompare VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedLevelCompare

/-! ## The io grade of a literal derivation -/

theorem literal_runIO {env : Env} {d : Nat} {e ty : Expr} (h : LiteralInfer env d e ty)
    (mode : CheckMode) (eager : Bool) : inferTypeIO mode eager env d e = .ok ty := by
  induction h with
  | sort d u => rw [inferTypeIO_unfold]; rfl
  | fvar d i ty scope =>
    rw [inferTypeIO_unfold]
    simp [inferBodyIO, scope, pure, Except.pure]
  | const d n us ci stored arity =>
    rw [inferTypeIO_unfold]
    simp [inferBodyIO, stored, arity, pure, Except.pure]
  | app d f a dom body fn arg ihf iha =>
    rw [inferTypeIO_unfold]
    simp only [inferBodyIO, CoreFns.ioView]
    have h1 : (pureFns mode eager env).inferIO d f = .ok (.forallE dom body) := ihf
    have h2 : (pureFns mode eager env).whnf d (.forallE dom body) = .ok (.forallE dom body) :=
      whnf_forallE d _ _
    simp [h1, h2, bind, Except.bind, pure, Except.pure]
  | pi d dom body u v domain range ihd ihr =>
    rw [inferTypeIO_unfold]
    simp only [inferBodyIO, CoreFns.ioView]
    have h1 : (pureFns mode eager env).inferIO d dom = .ok (.sort u) := ihd
    have h2 : (pureFns mode eager env).inferIO (d + 1) (body.instantiate1 (.fvar d dom)) =
      .ok (.sort v) := ihr
    have h3 : ∀ w, (pureFns mode eager env).whnf d (.sort w) = .ok (.sort w) :=
      fun w => whnf_sort env d w
    have h4 : (pureFns mode eager env).whnf (d + 1) (.sort v) = .ok (.sort v) := whnf_sort env (d + 1) v
    simp [h1, h2, h3, h4, ensureSort, bind, Except.bind, pure, Except.pure]
  | lam d dom body ty u domain range ihd ihr =>
    rw [inferTypeIO_unfold]
    simp only [inferBodyIO, CoreFns.ioView]
    have h2 : (pureFns mode eager env).inferIO (d + 1) (body.instantiate1 (.fvar d dom)) =
      .ok ty := ihr
    simp [h2, bind, Except.bind, pure, Except.pure]

/-! ## Inert terms -/

/-- A name the literal acceleration and the offset rules never read: not `Nat.zero`, `Nat.succ` nor
one of the fourteen binary operations. -/
def NatFree (c : Name) : Prop :=
  ¬ (c = natZeroName ∨ c = natSuccName ∨ c = natAddName ∨ c = natSubName ∨ c = natMulName ∨
    c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨ c = natDivName ∨ c = natModName ∨
    c = natGcdName ∨ c = natLandName ∨ c = natLorName ∨ c = natXorName ∨ c = natShiftLeftName ∨
    c = natShiftRightName)

/-- **An inert term**: an application spine whose head is a free variable or a stored inductive
former outside the `Nat` fast paths. -/
inductive Inert (env : Env) : Expr → Prop
  | fvar (i : Nat) (t : Expr) : Inert env (.fvar i t)
  | const (C : Name) (us : List Level) {cv : ConstantVal} {caps : IndCaps}
      (hC : env.find? C = some (.indInfo cv caps)) (hn : NatFree C) : Inert env (.const C us)
  | app {f : Expr} (a : Expr) : Inert env f → Inert env (.app f a)

section Facts

variable {env : Env}

/-- The head of an inert spine. -/
theorem Inert.head {x : Expr} (h : Inert env x) :
    (∃ i t, x.getAppFn = .fvar i t) ∨
      ∃ C us cv caps, x.getAppFn = .const C us ∧ env.find? C = some (.indInfo cv caps) ∧ NatFree C := by
  induction h with
  | fvar i t => exact Or.inl ⟨i, t, rfl⟩
  | const C us hC hn => exact Or.inr ⟨C, us, _, _, rfl, hC, hn⟩
  | app a _ ih => simpa [Expr.getAppFn] using ih

theorem Inert.not_proj {x : Expr} (h : Inert env x) : x.headIsProj = false := by
  rcases h.head with ⟨i, t, h1⟩ | ⟨C, us, cv, caps, h1, -, -⟩ <;> simp [Expr.headIsProj, h1]

theorem Inert.unfoldable {x : Expr} (h : Inert env x) : unfoldableHead env x = false := by
  rcases h.head with ⟨i, t, h1⟩ | ⟨C, us, cv, caps, h1, h2, -⟩
  · simp [unfoldableHead, h1]
  · simp [unfoldableHead, h1, h2]

theorem Inert.ctorTarget {x : Expr} (h : Inert env x) : ConLeche.ctorTarget env x = none := by
  rcases h.head with ⟨i, t, h1⟩ | ⟨C, us, cv, caps, h1, h2, -⟩
  · simp [ConLeche.ctorTarget, h1]
  · simp [ConLeche.ctorTarget, h1, h2]

theorem Inert.etaFree {x : Expr} (h : Inert env x) :
    etaCtorShape env x = false ∧ etaCtorPartial env x = none := by
  rcases h.head with ⟨i, t, h1⟩ | ⟨C, us, cv, caps, h1, h2, -⟩
  · simp [etaCtorShape, etaCtorPartial, h1]
  · simp [etaCtorShape, etaCtorPartial, h1, h2]

theorem Inert.shape {x : Expr} (h : Inert env x) :
    (∃ i t, x = .fvar i t) ∨ (∃ C us, x = .const C us) ∨ ∃ f a, x = .app f a := by
  cases h with
  | fvar i t => exact Or.inl ⟨i, t, rfl⟩
  | const C us _ _ => exact Or.inr (Or.inl ⟨C, us, rfl⟩)
  | app a _ => exact Or.inr (Or.inr ⟨_, a, rfl⟩)

theorem Inert.iotaRec {x : Expr} (h : Inert env x) (mode : CheckMode) (r : CoreFns) (d : Nat) :
    ConLeche.iotaRec mode r env d x = .ok none := by
  rcases h.head with ⟨i, t, h1⟩ | ⟨C, us, cv, caps, h1, h2, -⟩
  · unfold ConLeche.iotaRec; simp [h1, pure, Except.pure]
  · rw [Cached.iotaRec_notrec h1]
    · rfl
    · intro cv' mI rP isK rules h
      rw [h2] at h
      cases h

theorem Inert.whnfCore {x : Expr} (h : Inert env x) (mode : CheckMode) (eager : Bool) (d : Nat)
    (c : Bool) : (pureFns mode eager env).whnfCore c d x = .ok x := by
  induction h with
  | fvar i t => rw [whnfCore_def, whnfCore_unfold]; rfl
  | const C us hC hn => rw [whnfCore_def, whnfCore_unfold]; rfl
  | @app f a hf ih =>
    rw [whnfCore_def, whnfCore_unfold]
    simp only [whnfCoreBody]
    rw [ih]
    simp only [bind, Except.bind]
    rcases hf.shape with ⟨i, t, e⟩ | ⟨C, us, e⟩ | ⟨g, b, e⟩ <;> subst e <;>
      simp [(Inert.app a hf).iotaRec mode (pureFns mode eager env) d, pure, Except.pure]

theorem Inert.natPred {x : Expr} (h : Inert env x) : x.natPred? = none := by
  cases h with
  | fvar => rfl
  | const => rfl
  | app a hf =>
    cases hf with
    | fvar => rfl
    | const C us hC hn =>
      cases us with
      | nil =>
        have : C ≠ natSuccName := fun e => hn (Or.inr (Or.inl e))
        simp [Expr.natPred?, this]
      | cons => rfl
    | app => rfl

theorem Inert.isNatZero {x : Expr} (h : Inert env x) : x.isNatZero = false := by
  cases h with
  | fvar => rfl
  | const C us hC hn =>
    cases us with
    | nil =>
      have : C ≠ natZeroName := fun e => hn (Or.inl e)
      simp [Expr.isNatZero, this]
    | cons => rfl
  | app => rfl

theorem Inert.isLit {x : Expr} (h : Inert env x) : x.isLit = false := by
  cases h <;> rfl

theorem Inert.defeqOffset {x y : Expr} (hx : Inert env x) (hy : Inert env y) (r : CoreFns)
    (d : Nat) : ConLeche.defeqOffset r d x y = .ok none := by
  simp [ConLeche.defeqOffset, hx.isNatZero, hy.isLit, hx.natPred, pure, Except.pure]

theorem Inert.reduceNat {x : Expr} (h : Inert env x) (r : CoreFns) (d : Nat) :
    ConLeche.reduceNat r env d x = .ok none := by
  cases h with
  | fvar => simp [ConLeche.reduceNat, pure, Except.pure]
  | const => simp [ConLeche.reduceNat, pure, Except.pure]
  | app a hf =>
    cases hf with
    | fvar => simp [ConLeche.reduceNat, pure, Except.pure]
    | const C us hC hn =>
      simp only [NatFree, not_or] at hn
      cases us with
      | nil => simp [ConLeche.reduceNat, hn.2.1, pure, Except.pure]
      | cons => simp [ConLeche.reduceNat, pure, Except.pure]
    | app b hg =>
      cases hg with
      | fvar => simp [ConLeche.reduceNat, pure, Except.pure]
      | const C us hC hn =>
        simp only [NatFree, not_or] at hn
        cases us with
        | nil => simp [ConLeche.reduceNat, hn, pure, Except.pure]
        | cons => simp [ConLeche.reduceNat, pure, Except.pure]
      | app => simp [ConLeche.reduceNat, pure, Except.pure]

theorem Inert.quick {x y : Expr} (hx : Inert env x) (hy : Inert env y) (hxy : (x == y) = false)
    (mode : CheckMode) (r : CoreFns) (d : Nat) : quickDefEq mode r d x y = .ok none := by
  unfold quickDefEq
  rw [hxy]
  rcases hx.shape with ⟨i, t, e⟩ | ⟨C, us, e⟩ | ⟨g, b, e⟩ <;> subst e <;>
    rcases hy.shape with ⟨i', t', e'⟩ | ⟨C', us', e'⟩ | ⟨g', b', e'⟩ <;> subst e' <;>
    simp [pure, Except.pure]

theorem Inert.lazy {x y : Expr} (hx : Inert env x) (hy : Inert env y) (mode : CheckMode)
    (eager : Bool) (r : CoreFns) (d : Nat) :
    lazyDeltaReduction mode eager r env d defeqLoopFuel x y = .ok (.unknown x y) := by
  obtain ⟨n, hn⟩ := defeqLoopFuel_succ
  rw [hn]
  simp [lazyDeltaReduction, lazyDeltaStep, hx.defeqOffset hy, hx.reduceNat, hy.reduceNat,
    hx.unfoldable, hy.unfoldable, bind, Except.bind, pure, Except.pure]

end Facts

section Body

variable {env : Env}

/-- **Two inert terms are unequal once the stuck comparison says so.** -/
theorem defeqBody_inert {x y : Expr} (hx : Inert env x) (hy : Inert env y) (hxy : (x == y) = false)
    (mode : CheckMode) (eager : Bool) (d : Nat)
    (hnp : notProofFast env.find? env.findTable? x = true ∨
      notProofFast env.find? env.findTable? y = true)
    (hst : defeqStuck mode (pureFns mode eager env) env d x y = .ok false) :
    defeqBody mode eager (pureFns mode eager env) env d x y = .ok false := by
  have ct1 : ctorTargetFor env eager x y = none := by
    unfold ctorTargetFor; split <;> simp [hy.ctorTarget]
  have ct2 : ctorTargetFor env eager y x = none := by
    unfold ctorTargetFor; split <;> simp [hx.ctorTarget]
  have hp : propIrrel (pureFns mode eager env) env d x y = .ok false := by
    unfold propIrrel
    rcases hnp with h | h <;> simp [h, pure, Except.pure]
  have hxx : ¬ (x.headIsProj = true) := by simp [hx.not_proj]
  have hyy : ¬ (y.headIsProj = true) := by simp [hy.not_proj]
  have hpj : defeqProjPair mode (pureFns mode eager env) env d x y = .ok false := by
    rcases hx.shape with ⟨i, t, e⟩ | ⟨C, us, e⟩ | ⟨g, b, e⟩ <;> subst e <;>
      simp [defeqProjPair, pure, Except.pure]
  unfold defeqBody
  simp only [hxy, ct1, ct2]
  unfold defeqLazy
  simp [hx.quick hy hxy, hp, hx.whnfCore mode eager d, hy.whnfCore mode eager d, hx.lazy hy mode eager,
    hpj, hx.not_proj, hy.not_proj, hst, bind, Except.bind, pure, Except.pure]

theorem pure_inferIO_sort (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (u : Level) :
    (pureFns mode eager env).inferIO d (.sort u) = .ok (.sort (.succ u)) := by
  rw [inferTypeIO_def, inferTypeIO_unfold]; rfl

theorem pure_whnf_sort (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (u : Level) :
    (pureFns mode eager env).whnf d (.sort u) = .ok (.sort u) := by
  rw [whnf_def]; exact whnf_sort env d u

/-- **Two inert terms whose io types are sorts are not made equal by the stuck fallbacks.** -/
theorem stuckIrrel_inert {x y : Expr} (hx : Inert env x) (hy : Inert env y) (mode : CheckMode)
    (eager : Bool) (d : Nat) {p q : Level} (tx : LiteralInfer env d x (.sort p))
    (ty : LiteralInfer env d y (.sort q)) :
    stuckIrrel (pureFns mode eager env) env d x y = .ok false :=
  stuckIrrel_rigid (pureFns mode eager env) env d (literal_runIO tx mode eager) (literal_runIO ty mode eager)
    (pure_inferIO_sort mode eager env d) (pure_whnf_sort mode eager env d) hx.etaFree.1
    hx.etaFree.2 hy.etaFree.1 hy.etaFree.2

/-- **The shapes at which the stuck comparison goes straight to the fallbacks**: two different free
variables, two different constants, a free variable or constant against anything else, or two
applications of different spine lengths. -/
inductive Direct : Expr → Expr → Prop
  | fvars {i j : Nat} {t t' : Expr} : i ≠ j → Direct (.fvar i t) (.fvar j t')
  | consts {n m : Name} {us vs : List Level} : n ≠ m → Direct (.const n us) (.const m vs)
  | fvarConst {i t n us} : Direct (.fvar i t) (.const n us)
  | constFvar {n us i t} : Direct (.const n us) (.fvar i t)
  | fvarApp {i t f a} : Direct (.fvar i t) (.app f a)
  | appFvar {f a i t} : Direct (.app f a) (.fvar i t)
  | constApp {n us f a} : Direct (.const n us) (.app f a)
  | appConst {f a n us} : Direct (.app f a) (.const n us)
  | lengths {f a g b : Expr} :
      (Expr.app f a).getAppArgs.length ≠ (Expr.app g b).getAppArgs.length →
        Direct (.app f a) (.app g b)

theorem Direct.stuck {x y : Expr} (h : Direct x y) (mode : CheckMode) (r : CoreFns) (env : Env)
    (d : Nat) : defeqStuck mode r env d x y = stuckIrrel r env d x y := by
  cases h with
  | fvars hij => simp [defeqStuck, beq_iff_eq, hij]
  | consts hn => simp [defeqStuck, hn]
  | fvarConst => rfl
  | constFvar => rfl
  | fvarApp => rfl
  | appFvar => rfl
  | constApp => rfl
  | appConst => rfl
  | lengths hl => simp [defeqStuck, hl]

/-! ## The proof-irrelevance fast arm -/

/-- A telescope into a sort. -/
inductive EndsInSort : Expr → Prop
  | sort (u : Level) : EndsInSort (.sort u)
  | pi (a b : Expr) : EndsInSort b → EndsInSort (.forallE a b)

theorem typeSortPWGo_never (find? : Name → Option ConstantInfo) (root : Expr) {T : Expr}
    (h : EndsInSort T) : ∀ n, typeSortPWGo find? root T n = some .never := by
  induction h with
  | sort u => intro n; rfl
  | pi a b _ ih => intro n; exact ih (n + 1)

theorem typeSortPW_never (find? : Name → Option ConstantInfo) {T : Expr} (h : EndsInSort T) :
    typeSortPW find? T = some .never := typeSortPWGo_never find? T h 0

theorem proofPW_inert {x : Expr} (h : Inert env x) (find? : Name → Option ConstantInfo)
    (tbl : Name → Option ProjTable) :
    proofPW find? tbl x = headProofPW find? tbl x.getAppFn := by
  induction h with
  | fvar i t => rfl
  | const C us hC hn => rfl
  | app a _ ih => simpa [proofPW, Expr.getAppFn] using ih

/-- **The head's declared type is a telescope into a sort**: a free variable with such a type, or a
stored inductive former with such a type applied to its declared number of levels. -/
def HeadSort (env : Env) (x : Expr) : Prop :=
  (∃ i t, x.getAppFn = .fvar i t ∧ EndsInSort t) ∨
    ∃ C us cv caps, x.getAppFn = .const C us ∧ env.find? C = some (.indInfo cv caps) ∧
      us.length = cv.levelParams.length ∧ EndsInSort cv.type

theorem Inert.notProofFast {x : Expr} (h : Inert env x) (hs : HeadSort env x) :
    notProofFast env.find? env.findTable? x = true := by
  unfold ConLeche.notProofFast
  rw [proofPW_inert h]
  rcases hs with ⟨i, t, h1, h2⟩ | ⟨C, us, cv, caps, h1, h2, h3, h4⟩
  · simp [h1, headProofPW, typeSortPW_never _ h2, PropWhen.isProp]
  · simp [h1, headProofPW, h2, ConstantInfo.toConstantVal, h3, typeSortPW_never _ h4,
      PropWhen.isProp, Level.substPW, PropWhen.bindZ]

/-- **A pair of inert terms to be told apart**: both inert, syntactically different, both literally
typed by sorts, and one of them a head whose declared type is a telescope into a sort (so that the
proof-irrelevance fast arm answers `false`). -/
structure Pair (env : Env) (d : Nat) (x y : Expr) : Prop where
  ix : Inert env x
  iy : Inert env y
  ne : (x == y) = false
  tx : ∃ p, LiteralInfer env d x (.sort p)
  ty : ∃ q, LiteralInfer env d y (.sort q)
  np : notProofFast env.find? env.findTable? x = true ∨ notProofFast env.find? env.findTable? y = true

theorem Pair.mk' {env : Env} {d : Nat} {x y : Expr} (ix : Inert env x) (iy : Inert env y)
    (ne : (x == y) = false) {p q : Level} (tx : LiteralInfer env d x (.sort p))
    (ty : LiteralInfer env d y (.sort q)) (hs : HeadSort env x ∨ HeadSort env y) :
    Pair env d x y :=
  ⟨ix, iy, ne, ⟨p, tx⟩, ⟨q, ty⟩, hs.imp ix.notProofFast iy.notProofFast⟩

mutual
/-- **Rigid inequality of two inert terms**: they differ at the head or in the spine length, or their
heads agree and the arguments are pairwise equal (up to sort levels) until one rigidly unequal pair. -/
inductive Apart (env : Env) (d : Nat) : Expr → Expr → Prop
  | direct {x y : Expr} (P : Pair env d x y) (D : Direct x y) : Apart env d x y
  | spine {x y : Expr} (P : Pair env d x y) (hfn : x.getAppFn = y.getAppFn)
      (hlen : x.getAppArgs.length = y.getAppArgs.length)
      (h : ArgsApart env d x.getAppArgs y.getAppArgs) : Apart env d x y

inductive ArgsApart (env : Env) (d : Nat) : List Expr → List Expr → Prop
  | here {a b : Expr} {as bs : List Expr} : Apart env d a b → ArgsApart env d (a :: as) (b :: bs)
  | skip {a b : Expr} {as bs : List Expr} {n : Nat} :
      Skel n a b → ArgsApart env d as bs → ArgsApart env d (a :: as) (b :: bs)
end

theorem ArgsApart.cons {env : Env} {d : Nat} {as bs : List Expr} (h : ArgsApart env d as bs) :
    ∃ a as' b bs', as = a :: as' ∧ bs = b :: bs' := by
  cases h <;> exact ⟨_, _, _, _, rfl, rfl⟩

theorem app_of_args {x : Expr} {a : Expr} {as : List Expr} (h : x.getAppArgs = a :: as) :
    ∃ f b, x = .app f b := by
  cases x <;> simp [Expr.getAppArgs] at h ⊢

mutual
theorem Apart.run {env : Env} {d : Nat} : ∀ {x y : Expr}, Apart env d x y →
    ∀ (mode : CheckMode) (eager : Bool), isDefEqCore mode eager env d x y = .ok false
  | _, _, .direct P D, mode, eager => by
    obtain ⟨p, tx⟩ := P.tx
    obtain ⟨q, ty⟩ := P.ty
    rw [isDefEqCore_unfold]
    exact defeqBody_inert P.ix P.iy P.ne mode eager d P.np
      (by rw [D.stuck]; exact stuckIrrel_inert P.ix P.iy mode eager d tx ty)
  | _, _, .spine P hfn hlen h, mode, eager => by
    obtain ⟨p, tx⟩ := P.tx
    obtain ⟨q, ty⟩ := P.ty
    obtain ⟨a, as, b, bs, e1, e2⟩ := h.cons
    obtain ⟨f, a', hx⟩ := app_of_args e1
    obtain ⟨g, b', hy⟩ := app_of_args e2
    have hl := ArgsApart.run h mode eager
    have hs := stuckIrrel_inert P.ix P.iy mode eager d tx ty
    rw [isDefEqCore_unfold]
    refine defeqBody_inert P.ix P.iy P.ne mode eager d P.np ?_
    subst hx hy
    have hh : (pureFns mode eager env).defeq d (Expr.app f a').getAppFn (Expr.app g b').getAppFn =
        .ok true := by
      rw [hfn]; exact isDefEqCore_refl mode eager env d _
    simp only [defeqStuck, hlen, hh, hl, hs, bind, Except.bind, pure, Except.pure]
    simp

theorem ArgsApart.run {env : Env} {d : Nat} : ∀ {as bs : List Expr}, ArgsApart env d as bs →
    ∀ (mode : CheckMode) (eager : Bool),
      defEqList (pureFns mode eager env) env d as bs = .ok false
  | _, _, .here h, mode, eager => by
    have := Apart.run h mode eager
    have h' : (pureFns mode eager env).defeq d _ _ = .ok false := this
    simp only [defEqList, h', bind, Except.bind, pure, Except.pure]
    simp
  | _, _, .skip hs t, mode, eager => by
    have h1 := isDefEqCore_skel mode eager env _ _ _ hs d
    have h2 := ArgsApart.run t mode eager
    have h1' : (pureFns mode eager env).defeq d _ _ = .ok true := h1
    simp only [defEqList, h1', h2, bind, Except.bind, pure, Except.pure]
    simp
end


/-- **Two different free variables of sorts are apart.** -/
theorem Apart.fvars {env : Env} {d i j : Nat} {s t : Level} (hi : i < d) (hj : j < d)
    (hij : i ≠ j) : Apart env d (.fvar i (.sort s)) (.fvar j (.sort t)) :=
  .direct (Pair.mk' (.fvar _ _) (.fvar _ _) (by simp [beq_eq_false_iff_ne, hij])
    (.fvar d i _ hi) (.fvar d j _ hj) (Or.inl (Or.inl ⟨i, _, rfl, .sort s⟩))) (.fvars hij)

/-- **Two different stored inductive formers (literally typed by sorts) are apart.** -/
theorem Apart.consts {env : Env} {d : Nat} {C C' : Name} {us us' : List Level} {cv cv' : ConstantVal}
    {caps caps' : IndCaps} (hC : env.find? C = some (.indInfo cv caps)) (hn : NatFree C)
    (hC' : env.find? C' = some (.indInfo cv' caps')) (hn' : NatFree C') (hne : C ≠ C')
    {p q : Level} (tx : LiteralInfer env d (.const C us) (.sort p))
    (ty : LiteralInfer env d (.const C' us') (.sort q))
    (hlen : us.length = cv.levelParams.length) (hsort : EndsInSort cv.type) :
    Apart env d (.const C us) (.const C' us') :=
  .direct (Pair.mk' (.const C us hC hn) (.const C' us' hC' hn') (by simp [beq_eq_false_iff_ne, hne])
    tx ty (Or.inl (Or.inr ⟨C, us, cv, caps, rfl, hC, hlen, hsort⟩))) (.consts hne)

/-- **A free variable of a sort against an application of an inductive former**, whatever the
argument: apart (typed). -/
theorem Apart.fvarApp {env : Env} {d i : Nat} {s : Level} (hi : i < d) {f a : Expr}
    (hf : Inert env f) {p : Level} (ty : LiteralInfer env d (.app f a) (.sort p)) :
    Apart env d (.fvar i (.sort s)) (.app f a) :=
  .direct (Pair.mk' (.fvar _ _) (.app a hf) (by simp [beq_eq_false_iff_ne])
    (.fvar d i _ hi) ty (Or.inl (Or.inl ⟨i, _, rfl, .sort s⟩))) .fvarApp

end Body


end VLean.FamilySoundness.NestedRigidHeads
