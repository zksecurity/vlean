/-
Literal leaves of the planned public nested-admission rule. The current
Rust circuit still uses private compilation, mutual checking and restoration;
this module specifies part of its planned replacement.

Typing is a positive derivation over the circuit's constant-type lookup,
plain level instantiation, substitution and abstraction judgments. It uses
literal argument domains and contains no conversion or checker-run premise.
Inert heads are classified by public slot facts at the exact checking stage.
-/
import Spec.Rules.Families.NestedPublicData

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

inductive Typing (source : Environment) : Nat → Expr → Expr → Prop where
  | sort (d : Nat) (u : Level) : Typing source d (.sort u) (.sort (.succ u))
  | fvar (d i : Nat) (ty : Expr) (scope : i < d) : Typing source d (.fvar i ty) ty
  | const (d c arity provider : Nat) (us : List Level) (template out : Expr)
      (stored : source.constType c arity template provider)
      (levels : us.length = arity) (subst : LInst template us out) :
      Typing source d (.const c us) out
  | app (d : Nat) (f a dom body result : Expr)
      (fn : Typing source d f (.pi dom body)) (arg : Typing source d a dom)
      (subst : Inst body [a] 0 result) : Typing source d (.app f a) result
  | pi (d : Nat) (dom body opened : Expr) (u v : Level)
      (domain : Typing source d dom (.sort u))
      (subst : Inst body [.fvar d dom] 0 opened)
      (range : Typing source (d+1) opened (.sort v)) :
      Typing source d (.pi dom body) (.sort (.imax u v))
  | lam (d : Nat) (dom body opened ty closed : Expr) (u : Level)
      (domain : Typing source d dom (.sort u))
      (subst : Inst body [.fvar d dom] 0 opened)
      (range : Typing source (d+1) opened ty)
      (abstract : Abs ty [.fvar d dom] d 0 closed) (scope : closed.fvb ≤ d) :
      Typing source d (.lam dom body) (.pi dom closed)

/-- The stored public expression bounds, independently of any private compilation. -/
def Syntax (arity : Nat) (e : Expr) : Prop :=
  e.lbr = 0 ∧ e.fvb = 0 ∧ exprLpb e ≤ arity

/-- Constructor types see the formers. Rules see the constructors and recursors. -/
def formerStage (before : Context) (p : PublicBlock) (roles : Roles) : Context :=
  withTypes before p.original roles p.original.formers

def ctorStage (before : Context) (p : PublicBlock) (roles : Roles) : Context :=
  withTypes before p.original roles (p.original.formers ++ p.original.constructors)

def ruleStage (before : Context) (p : PublicBlock) (roles : Roles) : Context :=
  p.staged before roles

/-- Constant heads of literal field types are families, or axiom and opaque constants. A type fact is
required as well as the fixed `isInd` or `kind` column: unstaged slots supply no head. An axiom or opaque
slot is a stuck head (no unfolding, no recursor, no `Nat` operation); `RigidTerm` and apartness do not
read it. -/
inductive Inert (stage : Context) : Expr → Prop where
  | sort (u : Level) : Inert stage (.sort u)
  | pi (a b : Expr) : Inert stage (.pi a b)
  | lam (a b : Expr) : Inert stage (.lam a b)
  | fvar (e : Expr) (i : Nat) (ty : Expr) (args : List Expr)
      (spine : Spine e (.fvar i ty) args) : Inert stage e
  | family (e : Expr) (i arity provider : Nat) (us : List Level) (args : List Expr) (template : Expr)
      (spine : Spine e (.const i us) args)
      (typed : stage.1.constType i arity template provider)
      (inductiveSlot : stage.2.isInd i = true) : Inert stage e
  | constant (e : Expr) (i arity provider : Nat) (us : List Level) (args : List Expr) (template : Expr)
      (spine : Spine e (.const i us) args)
      (typed : stage.1.constType i arity template provider)
      (stuck : stage.1.kind i = .axiomSlot ∨ stage.1.kind i = .opaqueSlot)
      (noEliminator : stage.1.eliminator i = false)
      (noNatOp : stage.1.natOpClass i = 0) : Inert stage e

end VLean.Core.Families.Nested.PublicCheck
