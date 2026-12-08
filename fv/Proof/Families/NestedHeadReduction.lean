import Proof.Families.NestedLiteralWalk
import Proof.Families.NestedGeneratorRename

/-!
Finite beta and zeta steps at a field's head. These steps reproduce the
pure checker's head-normalization exactly, including under an application
spine. The final normal-form leaf is certified separately; no checker run
is a constructor premise.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedHeadReduction
open ConLeche VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralWhnf
  VLean.TermAdmission.PublicRename VLean.FamilySoundness.NestedGeneratorRename

inductive HeadSteps : Expr → Expr → Prop where
  | refl (e : Expr) : HeadSteps e e
  | beta (ty body a : Expr) : HeadSteps (.app (.lam ty body) a) (body.instantiate1 a)
  | zeta (ty v body : Expr) : HeadSteps (.letE ty v body) (body.instantiate1 v)
  | app {f g : Expr} (step : HeadSteps f g) (a : Expr) : HeadSteps (.app f a) (.app g a)
  | trans {a b c : Expr} (first : HeadSteps a b) (rest : HeadSteps b c) : HeadSteps a c

theorem HeadSteps.core {e nf : Expr} (steps : HeadSteps e nf)
    (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (cheap : Bool) :
    whnfCore mode eager env d e cheap = whnfCore mode eager env d nf cheap := by
  induction steps with
  | refl e => rfl
  | beta ty body a =>
    rw [whnfCore_unfold]
    simp only [whnfCoreBody, whnfCore_def]
    rw [whnfCore_unfold env d (.lam ty body)]
    rfl
  | zeta ty v body => rw [whnfCore_unfold]; rfl
  | app step a ih =>
    rw [whnfCore_unfold, whnfCore_unfold]
    simp only [whnfCoreBody_app, whnfCore_def, ih]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem whnf_eq_of_core_eq {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat}
    {a b : Expr} (h : whnfCore mode eager env d a false = whnfCore mode eager env d b false) :
    whnf mode eager env d a = whnf mode eager env d b := by
  obtain ⟨fuel, bound⟩ := whnfLoopFuel_succ
  rw [whnf_unfold, whnf_unfold]
  change whnfLoop _ _ _ whnfLoopFuel a = whnfLoop _ _ _ whnfLoopFuel b
  rw [bound]
  simp only [whnfLoop, whnfStep, whnfCore_def, h]

theorem HeadSteps.whnf {e nf : Expr} (steps : HeadSteps e nf)
    (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) :
    whnf mode eager env d e = whnf mode eager env d nf :=
  whnf_eq_of_core_eq (steps.core mode eager env d false)

theorem HeadSteps.renamed {e nf : Expr} (steps : HeadSteps e nf) (c : Name → Name) :
    HeadSteps (renameExpr c id e) (renameExpr c id nf) := by
  induction steps with
  | refl e => exact .refl _
  | beta ty body a =>
    simpa only [renameExpr, renameExpr_instantiate1] using
      HeadSteps.beta (renameExpr c id ty) (renameExpr c id body) (renameExpr c id a)
  | zeta ty v body =>
    simpa only [renameExpr, renameExpr_instantiate1] using
      HeadSteps.zeta (renameExpr c id ty) (renameExpr c id v) (renameExpr c id body)
  | app _ a ih => exact .app ih _
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

def HeadNormal (env : Env) (e nf : Expr) : Prop := HeadSteps e nf ∧ WalkWhnf env nf

theorem HeadNormal.run {env : Env} {e nf : Expr} (h : HeadNormal env e nf)
    (mode : CheckMode) (eager : Bool) (d : Nat) : whnf mode eager env d e = .ok nf := by
  rw [h.1.whnf mode eager env d]
  rcases h.2 with literal | free
  · exact whnf_literal literal
  · exact free.whnf d

end VLean.FamilySoundness.NestedHeadReduction
