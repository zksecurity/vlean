import ConLeche.Verify.Knot
import ConLeche.Verify.BinderLoop
import ConLeche.Verify.BetaSpine
import ConLeche.Verify.Cached.DiscC3

/-!
# Weak-head normalization is the identity on syntactically inert terms

`ConLeche.whnf` (the pure checker's reduction) fixes a term when no step of its loop applies:
the cheap `whnfCore` leaves it, `reduceNat` does not fire, and `unfoldDefinition` finds no
definition. This is the case, with no premise on a checker run, for a sort, a `∀`, a `λ`, a
literal, a free variable, and an application spine whose head constant is stored as an
inductive family, a constructor or an axiom (not a recursor, definition or theorem) and is none
of the fifteen `Nat` names `reduceNat` reads. The arguments are arbitrary, as are the head's
levels: `whnfCore` only reads the head's stored kind, and `reduceNat` and `unfoldDefinition`
only a `Nat` name and a stored definition.

Explicit restriction: the head is not one of the fifteen names `NatOpName` (`Nat.succ` and the
fourteen binary operations).
-/

set_option autoImplicit false
namespace VLean.Families.NestedLiteralWhnf
open ConLeche

/-- The fifteen names `reduceNat` fires on. -/
def NatOpName (c : Name) : Prop :=
  c = natSuccName ∨ c = natAddName ∨ c = natSubName ∨ c = natMulName ∨ c = natPowName ∨
    c = natBeqName ∨ c = natBleName ∨ c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
    c = natLandName ∨ c = natLorName ∨ c = natXorName ∨ c = natShiftLeftName ∨
    c = natShiftRightName

/-- A stored constant that neither reduces by `ι` nor unfolds: an inductive family, a
constructor or an axiom. -/
def InertKind : ConstantInfo → Prop
  | .indInfo .. | .ctorInfo .. | .axiomInfo .. => True
  | _ => False

/-- An application spine of an inert stored constant, not a `Nat` operation. -/
inductive InertSpine (env : Env) : Name → List Level → Expr → Prop
  | const (c : Name) (us : List Level) (ci : ConstantInfo) (found : env.find? c = some ci)
      (kind : InertKind ci) (notNat : ¬ NatOpName c) : InertSpine env c us (.const c us)
  | app {c : Name} {us : List Level} {f : Expr} (h : InertSpine env c us f) (a : Expr) :
      InertSpine env c us (.app f a)

/-- **The literal weak-head normal forms.** -/
inductive LiteralWhnf (env : Env) : Expr → Prop
  | sort (u : Level) : LiteralWhnf env (.sort u)
  | forallE (a b : Expr) : LiteralWhnf env (.forallE a b)
  | lam (a b : Expr) : LiteralWhnf env (.lam a b)
  | lit (l : Literal) : LiteralWhnf env (.lit l)
  | fvar (i : Nat) (t : Expr) : LiteralWhnf env (.fvar i t)
  | spine {c : Name} {us : List Level} {e : Expr} (h : InertSpine env c us e) : LiteralWhnf env e

section Steps

variable {mode : CheckMode} {eager : Bool}

/-- **The loop fixes a term none of whose steps apply.** -/
theorem whnf_of_stuck {env : Env} {d : Nat} {e : Expr}
    (hc : whnfCore mode eager env d e false = .ok e)
    (hn : reduceNat (pureFns mode eager env) env d e = .ok none)
    (hu : unfoldDefinition env e = none) : whnf mode eager env d e = .ok e := by
  obtain ⟨k, hk⟩ := whnfLoopFuel_succ
  rw [whnf_unfold]
  show whnfLoop (pureFns mode eager env) env d whnfLoopFuel _ = _
  rw [hk]
  show whnfStep (pureFns mode eager env) env d _ e = _
  unfold whnfStep
  rw [whnfCore_def, hc]
  simp only [bind, Except.bind, hn, hu]
  rfl

theorem InertSpine.head {env : Env} {c : Name} {us : List Level} {e : Expr}
    (h : InertSpine env c us e) : e.getAppFn = .const c us := by
  induction h with
  | const => rfl
  | app _ a ih => simpa [Expr.getAppFn] using ih

theorem InertSpine.notRec {env : Env} {c : Name} {us : List Level} {e : Expr}
    (h : InertSpine env c us e) :
    ∀ cv mI rP isK rules, env.find? c = some (.recInfo cv mI rP isK rules) → False := by
  induction h with
  | const ci found kind _ =>
    intro cv mI rP isK rules h
    rw [found] at h
    cases h
    exact kind
  | app _ a ih => exact ih

theorem InertSpine.notDefn {env : Env} {c : Name} {us : List Level} {e : Expr}
    (h : InertSpine env c us e) : unfoldDefinition env e = none := by
  have hh := h.head
  have hk : ∃ ci, env.find? c = some ci ∧ InertKind ci := by
    induction h with
    | const ci found kind _ => exact ⟨ci, found, kind⟩
    | app _ a ih => exact ih (by simpa [Expr.getAppFn] using hh)
  obtain ⟨ci, hf, hkind⟩ := hk
  unfold unfoldDefinition
  rw [hh]
  simp only [hf]
  cases ci <;> simp_all [InertKind]

theorem InertSpine.notNat {env : Env} {c : Name} {us : List Level} {e : Expr}
    (h : InertSpine env c us e) : ¬ NatOpName c := by
  induction h with
  | const _ _ _ nn => exact nn
  | app _ a ih => exact ih

theorem InertSpine.whnfCore {env : Env} {c : Name} {us : List Level} {e : Expr}
    (h : InertSpine env c us e) (d : Nat) : whnfCore mode eager env d e false = .ok e := by
  induction h with
  | const => rw [whnfCore_unfold]; rfl
  | @app f hf a ih =>
    have hc : (pureFns mode eager env).whnfCore false d f = .ok f := by rw [whnfCore_def]; exact ih
    have hi : iotaRec mode (pureFns mode eager env) env d (.app f a) = .ok none := by
      rw [Cached.iotaRec_notrec (c := c) (us := us) (by simpa [Expr.getAppFn] using hf.head)
        (fun cv mI rP isK rules => hf.notRec cv mI rP isK rules)]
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

theorem InertSpine.reduceNat {env : Env} {c : Name} {us : List Level} {e : Expr}
    (h : InertSpine env c us e) (r : CoreFns) (d : Nat) : reduceNat r env d e = .ok none := by
  have nn := h.notNat
  have hsucc : c ≠ natSuccName := fun e => nn (Or.inl e)
  have hops : ¬ (c = natAddName ∨ c = natSubName ∨ c = natMulName ∨ c = natPowName ∨
      c = natBeqName ∨ c = natBleName ∨ c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
      c = natLandName ∨ c = natLorName ∨ c = natXorName ∨ c = natShiftLeftName ∨
      c = natShiftRightName) := fun e => nn (Or.inr e)
  cases h with
  | const => rfl
  | app hf a =>
    cases hf with
    | const =>
      cases us <;> simp [ConLeche.reduceNat, hsucc, pure, Except.pure]
    | app hg b =>
      cases hg with
      | const => cases us <;> simp [ConLeche.reduceNat, hops, pure, Except.pure]
      | app _ _ => simp [ConLeche.reduceNat, pure, Except.pure]

end Steps

/-- **`whnf` fixes the literal weak-head normal forms.** -/
theorem whnf_literal {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat} {e : Expr}
    (h : LiteralWhnf env e) : whnf mode eager env d e = .ok e := by
  cases h with
  | sort u => exact whnf_sort env d u
  | forallE a b => exact whnf_forallE d a b
  | lam a b =>
    refine whnf_of_stuck ?_ ?_ ?_
    · rw [whnfCore_unfold]; rfl
    · rfl
    · simp [unfoldDefinition, Expr.getAppFn]
  | lit l =>
    refine whnf_of_stuck ?_ ?_ ?_
    · rw [whnfCore_unfold]; rfl
    · rfl
    · simp [unfoldDefinition, Expr.getAppFn]
  | fvar i t =>
    refine whnf_of_stuck ?_ ?_ ?_
    · rw [whnfCore_unfold]; rfl
    · rfl
    · simp [unfoldDefinition, Expr.getAppFn]
  | spine hs => exact whnf_of_stuck (hs.whnfCore d) (hs.reduceNat _ d) hs.notDefn

/-- **The pure operations' `whnf` fixes the literal weak-head normal forms.** -/
theorem pureOps_whnf_literal {mode : CheckMode} {env : Env} {d : Nat} {e : Expr}
    (h : LiteralWhnf env e) : (pureOps mode).whnf env d e = .ok e :=
  whnf_literal h

end VLean.Families.NestedLiteralWhnf

namespace VLean.Families.NestedLiteralWhnf
open ConLeche

theorem InertSpine.mkAppN {env : Env} {c : Name} {us : List Level} {f : Expr}
    (h : InertSpine env c us f) : ∀ as : List Expr, InertSpine env c us (Expr.mkAppN f as)
  | [] => h
  | a :: as => InertSpine.mkAppN (.app h a) as

/-- **An applied inductive former is a literal weak-head normal form**: `C.{us} args`, for a
stored inductive `C` that is no `Nat` operation, at any levels and any arguments. -/
theorem LiteralWhnf.indApp {env : Env} {c : Name} {cv : ConstantVal} {caps : IndCaps}
    (found : env.find? c = some (.indInfo cv caps)) (notNat : ¬ NatOpName c)
    (us : List Level) (args : List Expr) :
    LiteralWhnf env (Expr.mkAppN (.const c us) args) :=
  .spine (InertSpine.mkAppN (.const c us _ found trivial notNat) args)

/-- The same for an applied stored constructor or axiom. -/
theorem LiteralWhnf.ctorApp {env : Env} {c : Name} {cv : ConstantVal} {np nf : Nat} {ind : Name}
    (found : env.find? c = some (.ctorInfo cv np nf ind)) (notNat : ¬ NatOpName c)
    (us : List Level) (args : List Expr) :
    LiteralWhnf env (Expr.mkAppN (.const c us) args) :=
  .spine (InertSpine.mkAppN (.const c us _ found trivial notNat) args)

theorem LiteralWhnf.axiomApp {env : Env} {c : Name} {cv : ConstantVal}
    (found : env.find? c = some (.axiomInfo cv)) (notNat : ¬ NatOpName c)
    (us : List Level) (args : List Expr) :
    LiteralWhnf env (Expr.mkAppN (.const c us) args) :=
  .spine (InertSpine.mkAppN (.const c us _ found trivial notNat) args)

/-- **The pure checker's `whnf` fixes an applied inductive former.** -/
theorem pureOps_whnf_indApp {mode : CheckMode} {env : Env} {d : Nat} {c : Name}
    {cv : ConstantVal} {caps : IndCaps} (found : env.find? c = some (.indInfo cv caps))
    (notNat : ¬ NatOpName c) (us : List Level) (args : List Expr) :
    (pureOps mode).whnf env d (Expr.mkAppN (.const c us) args) =
      .ok (Expr.mkAppN (.const c us) args) :=
  pureOps_whnf_literal (LiteralWhnf.indApp found notNat us args)

end VLean.Families.NestedLiteralWhnf
