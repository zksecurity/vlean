import ConLeche.Verify.BinderLoop
import ConLeche.Verify.BetaSpine
import ConLeche.Model.Inductives.GenRecStage

/-!
A syntax-directed sufficient condition for the pure checker's inference.

This is a proof-side candidate for an additional publication certificate.
It is not a premise of either admission relation. Its derivations use only
constant lookup, literal universe substitution, binder opening and literal
type equality. In particular there is no checker run as a constructor
premise and no reduction or definitional-equality oracle.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralInference
open ConLeche

inductive LiteralInfer (env : Env) : Nat → Expr → Expr → Prop where
  | sort (d : Nat) (u : Level) : LiteralInfer env d (.sort u) (.sort (.succ u))
  | fvar (d i : Nat) (ty : Expr) (scope : i < d) : LiteralInfer env d (.fvar i ty) ty
  | const (d : Nat) (n : Name) (us : List Level) (ci : ConstantInfo)
      (stored : env.find? n = some ci) (arity : us.length = ci.toConstantVal.levelParams.length) :
      LiteralInfer env d (.const n us)
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
  | app (d : Nat) (f a dom body : Expr)
      (fn : LiteralInfer env d f (.forallE dom body))
      (arg : LiteralInfer env d a dom) :
      LiteralInfer env d (.app f a) (body.instantiate1 a)
  | pi (d : Nat) (dom body : Expr) (u v : Level)
      (domain : LiteralInfer env d dom (.sort u))
      (range : LiteralInfer env (d+1) (body.instantiate1 (.fvar d dom)) (.sort v)) :
      LiteralInfer env d (.forallE dom body) (.sort (.imax u v))
  | lam (d : Nat) (dom body ty : Expr) (u : Level)
      (domain : LiteralInfer env d dom (.sort u))
      (range : LiteralInfer env (d+1) (body.instantiate1 (.fvar d dom)) ty) :
      LiteralInfer env d (.lam dom body) (.forallE dom (ty.abstract1 d))

private theorem defeq_self (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (e : Expr) :
    isDefEqCore mode eager env d e e = .ok true := by
  rw [isDefEqCore_unfold]
  simp only [defeqBody,beq_self_eq_true,ite_true]
  rfl

/-- The literal derivation suffices for the actual pure checker, at either
eagerness setting. No completeness claim for general typing is used. -/
theorem LiteralInfer.run {env : Env} {d : Nat} {e ty : Expr}
    (h : LiteralInfer env d e ty) (mode : CheckMode) (eager : Bool) :
    inferTypeCore mode eager env d e = .ok ty := by
  induction h with
  | sort d u => rw [inferTypeCore_unfold]; rfl
  | fvar d i ty scope =>
    rw [inferTypeCore_unfold]
    simp [inferBody,scope,pure,Except.pure]
  | const d n us ci stored arity =>
    rw [inferTypeCore_unfold]
    simp [inferBody,stored,arity,pure,Except.pure]
  | app d f a dom body fn arg ihf iha =>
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
    simp only [ihf,iha,whnf_forallE,bind,Except.bind]
    simp [defeqArg,pureFns,defeq_self,pure,Except.pure]
  | pi d dom body u v domain range ihd ihr =>
    rw [inferTypeCore_forallE_eq]
    simp [ihd,ihr,whnf_sort,ensureSortCore_eq,bind,Except.bind,pure,Except.pure]
  | lam d dom body ty u domain range ihd ihr =>
    rw [inferTypeCore_lam_eq]
    simp [ihd,ihr,whnf_sort,bind,Except.bind,pure,Except.pure]

theorem LiteralInfer.ensureSort {env : Env} {d : Nat} {e : Expr} {u : Level}
    (h : LiteralInfer env d e (.sort u)) (mode : CheckMode) (eager : Bool) :
    (do let ty ← inferTypeCore mode eager env d e
        ensureSortCore mode eager env d ty) = .ok u := by
  simp [h.run mode eager,ensureSortCore_eq,whnf_sort,bind,Except.bind,pure,Except.pure]

/-- Literal derivations survive additions to the environment that preserve
the constant lookups used by their leaves. -/
theorem LiteralInfer.keep {env env' : Env}
    (keeps : ∀ n ci, env.find? n = some ci → env'.find? n = some ci)
    {d : Nat} {e ty : Expr} (h : LiteralInfer env d e ty) : LiteralInfer env' d e ty := by
  induction h with
  | sort d u => exact .sort d u
  | fvar d i ty scope => exact .fvar d i ty scope
  | const d n us ci stored arity => exact .const d n us ci (keeps n ci stored) arity
  | app d f a dom body _ _ ihf iha => exact .app d f a dom body ihf iha
  | pi d dom body u v _ _ ihd ihr => exact .pi d dom body u v ihd ihr
  | lam d dom body ty u _ _ ihd ihr => exact .lam d dom body ty u ihd ihr

/-- A finite syntax walk for the same certificate. Its budget bounds only
this optional certificate search, not the checker or the model theorem. -/
def literalType (env : Env) : Nat → Nat → Expr → Option Expr
  | 0, _, _ => none
  | fuel+1, d, e => match e with
    | .sort u => some (.sort (.succ u))
    | .fvar i ty => if i < d then some ty else none
    | .const n us => do
      let ci ← env.find? n
      if us.length = ci.toConstantVal.levelParams.length then
        some (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
      else none
    | .app f a => do
      let .forallE dom body ← literalType env fuel d f | none
      let ta ← literalType env fuel d a
      if ta = dom then some (body.instantiate1 a) else none
    | .forallE dom body => do
      let .sort u ← literalType env fuel d dom | none
      let .sort v ← literalType env fuel (d+1) (body.instantiate1 (.fvar d dom)) | none
      some (.sort (.imax u v))
    | .lam dom body => do
      let .sort _ ← literalType env fuel d dom | none
      let ty ← literalType env fuel (d+1) (body.instantiate1 (.fvar d dom))
      some (.forallE dom (ty.abstract1 d))
    | _ => none

theorem literalType_sound {env : Env} {fuel d : Nat} {e ty : Expr}
    (h : literalType env fuel d e = some ty) : LiteralInfer env d e ty := by
  induction fuel generalizing d e ty with
  | zero => simp [literalType] at h
  | succ fuel ih =>
    cases e with
    | sort u =>
      have eq := Option.some.inj h
      subst ty
      exact .sort d u
    | fvar i A =>
      simp only [literalType] at h
      split at h
      · have eq := Option.some.inj h
        subst ty
        exact .fvar d i A ‹_›
      · contradiction
    | const n us =>
      cases hs : env.find? n with
      | none => simp [literalType,hs] at h
      | some ci =>
        simp only [literalType,hs,bind,Option.bind] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .const d n us ci hs ‹_›
        · contradiction
    | app f a =>
      cases hf : literalType env fuel d f with
      | none => simp [literalType,hf] at h
      | some tf =>
        cases tf <;> simp only [literalType,hf,bind,Option.bind] at h <;> try contradiction
        case forallE A B =>
          cases ha : literalType env fuel d a with
          | none => simp [ha] at h
          | some ta =>
            simp only [ha] at h
            split at h
            · rename_i eq
              subst ta
              have eq := Option.some.inj h
              subst ty
              exact .app d f a A B (ih hf) (ih ha)
            · contradiction
    | forallE A B =>
      cases hd : literalType env fuel d A with
      | none => simp [literalType,hd] at h
      | some dom =>
        cases dom <;> simp only [literalType,hd,bind,Option.bind] at h <;> try contradiction
        case sort u =>
          cases hr : literalType env fuel (d+1) (B.instantiate1 (.fvar d A)) with
          | none => simp [hr] at h
          | some range =>
            cases range <;> simp only [hr] at h <;> try contradiction
            case sort v =>
              have eq := Option.some.inj h
              subst ty
              exact .pi d A B u v (ih hd) (ih hr)
    | lam A B =>
      cases hd : literalType env fuel d A with
      | none => simp [literalType,hd] at h
      | some dom =>
        cases dom <;> simp only [literalType,hd,bind,Option.bind] at h <;> try contradiction
        case sort u =>
          cases hr : literalType env fuel (d+1) (B.instantiate1 (.fvar d A)) with
          | none => simp [hr] at h
          | some body =>
            simp only [hr] at h
            have eq := Option.some.inj h
            subst ty
            exact .lam d A B body u (ih hd) (ih hr)
    | bvar _ | proj _ _ _ | letE _ _ _ | lit _ => simp [literalType] at h

theorem literalType_run {env : Env} {fuel d : Nat} {e ty : Expr}
    (h : literalType env fuel d e = some ty) (mode : CheckMode) (eager : Bool) :
    inferTypeCore mode eager env d e = .ok ty :=
  (literalType_sound h).run mode eager

end VLean.FamilySoundness.NestedLiteralInference
