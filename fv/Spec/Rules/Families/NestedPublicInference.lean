/-
Inference for the planned public nested rule. Rust has not implemented this replacement.

`InferAt` is the finite inference calculus over a stored view: a sort, a free variable in scope, a
constant by a positive lookup at its declared level count, an application whose function type is
head-normalized (`HeadNormalAt`) to a `∀` and whose argument's own type is compared with the binder's
domain (`CompareAt`), a `∀`, a `λ` and a `let` whose annotation types are head-normalized to sorts.
Only the leaves of `NestedPublicComparison` compare types. A numeral or a string literal is typed by
the source's own authenticated slot facts: the address columns of the source environment, the slot's
declared type, and the literal package (`NatSlots`, `StringSlots`); the leaf's type is the encoded
slot constant and a numeral is within the circuit's literal bound (`natBounded`). The view holds no
native `Nat` or `String` lookups. No normalization or conversion verdict of a checker is a premise.

`SpineAt` types the arguments of a spine against a telescope, each by `InferAt` at its own type
compared up to `CompareAt`.
-/
import Spec.Rules.Families.NestedPublicComparison
import Spec.Rules.Strings

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

inductive InferAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) : Nat → ConLeche.Expr → ConLeche.Expr → Prop where
  | sort (d : Nat) (u : ConLeche.Level) : InferAt source stage ps view d (.sort u) (.sort (.succ u))
  | fvar (d i : Nat) (ty : ConLeche.Expr) (scope : i < d) :
      InferAt source stage ps view d (.fvar i ty) ty
  | const (d : Nat) (c : ConLeche.Name) (us : List ConLeche.Level) (ci : ConLeche.ConstantInfo)
      (stored : view.find? c = some ci)
      (arity : us.length = ci.toConstantVal.levelParams.length) :
      InferAt source stage ps view d (.const c us)
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
  | app (d : Nat) (f a tf dom body ta : ConLeche.Expr)
      (fn : InferAt source stage ps view d f tf) (norm : HeadNormalAt stage ps tf (.forallE dom body))
      (arg : InferAt source stage ps view d a ta) (agree : CompareAt stage ps view d ta dom) :
      InferAt source stage ps view d (.app f a) (body.instantiate1 a)
  | pi (d : Nat) (dom body td tr : ConLeche.Expr) (u v : ConLeche.Level)
      (domain : InferAt source stage ps view d dom td) (dn : HeadNormalAt stage ps td (.sort u))
      (range : InferAt source stage ps view (d + 1) (body.instantiate1 (.fvar d dom)) tr)
      (rn : HeadNormalAt stage ps tr (.sort v)) :
      InferAt source stage ps view d (.forallE dom body) (.sort (.imax u v))
  | lam (d : Nat) (dom body td ty : ConLeche.Expr) (u : ConLeche.Level)
      (domain : InferAt source stage ps view d dom td) (dn : HeadNormalAt stage ps td (.sort u))
      (range : InferAt source stage ps view (d + 1) (body.instantiate1 (.fvar d dom)) ty) :
      InferAt source stage ps view d (.lam dom body) (.forallE dom (ty.abstract1 d))
  | letE (d : Nat) (ty v b tty tv bty : ConLeche.Expr) (u : ConLeche.Level)
      (annot : InferAt source stage ps view d ty tty) (tn : HeadNormalAt stage ps tty (.sort u))
      (value : InferAt source stage ps view d v tv) (agree : CompareAt stage ps view d tv ty)
      (body : InferAt source stage ps view d (b.instantiate1 v) bty) :
      InferAt source stage ps view d (.letE ty v b) bty
  | nat (d value slot provider : Nat) (type : Expr)
      (address : source.natAddress slot = true)
      (stored : source.constType slot 0 type provider)
      (support : NatSlots source) (bounded : natBounded value) :
      InferAt source stage ps view d (.lit (.natVal value)) (.const (indexNames.constant slot) [])
  | string (d : Nat) (value : String) (slot provider : Nat) (type : Expr)
      (address : source.stringAddress slot = some .stringType)
      (stored : source.constType slot 0 type provider)
      (support : StringSlots source) :
      InferAt source stage ps view d (.lit (.strVal value)) (.const (indexNames.constant slot) [])

/-- Arguments typed at their own inferred types, compared with the binders of a telescope,
instantiated along the spine. -/
inductive SpineAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (d : Nat) : ConLeche.Expr → List ConLeche.Expr → Prop where
  | nil (t : ConLeche.Expr) : SpineAt source stage ps view d t []
  | cons (ty body a ta : ConLeche.Expr) (as : List ConLeche.Expr)
      (arg : InferAt source stage ps view d a ta) (agree : CompareAt stage ps view d ta ty)
      (rest : SpineAt source stage ps view d (body.instantiate1 a) as) :
      SpineAt source stage ps view d (.forallE ty body) (a :: as)

end VLean.Core.Families.Nested.PublicCheck
