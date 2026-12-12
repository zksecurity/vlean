import Spec.Rules.Families.NestedPublicInference
import ConLeche.Kernel.Inductives.GenRec

/-! Derived rules for the nested certificate. The outer judgments remain
`closeTelescope`, `closeLams` and `InferAt`. The two accumulators below are
internal to their derivations. See the shift and infer AIRs in
`crates/vlean-circuit/src/rule/nested_public/`. -/
set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open ConLeche

/-- NpCloseL (true) and NpCloseT (false) after passing j binders.
The list argument is the suffix of the original domain list at j. -/
def closeAt (lams : Bool) (i : Nat) : Nat → List ConLeche.Expr → ConLeche.Expr → ConLeche.Expr
  | j, [], body => body.abstractRange i j
  | j, dom :: ds, body =>
    let binder := if lams then ConLeche.Expr.lam else ConLeche.Expr.forallE
    binder (dom.abstractRange i j) (closeAt lams i (j + 1) ds body)

/-- NpInferLams carries the unopened term, the substitutions for binders
already passed (innermost first), the remaining opened domains and the
inferred type at the leaf. The leaf may stop at any expression. -/
inductive InferLams (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) :
    Nat → List ConLeche.Expr → ConLeche.Expr → List ConLeche.Expr → ConLeche.Expr → Prop where
  | nil (d : Nat) (vs : List ConLeche.Expr) (e ty : ConLeche.Expr)
      (leaf : InferAt source stage ps view d (e.instantiateList vs) ty) :
      InferLams source stage ps view d vs e [] ty
  | cons (d : Nat) (vs : List ConLeche.Expr) (raw body dom td ty : ConLeche.Expr)
      (ds : List ConLeche.Expr) (u : ConLeche.Level)
      (opened : raw.instantiateList vs = dom)
      (domain : InferAt source stage ps view d dom td)
      (dn : HeadNormalAt stage ps td (.sort u))
      (rest : InferLams source stage ps view (d + 1) (.fvar d dom :: vs) body ds ty) :
      InferLams source stage ps view d vs (.lam raw body) (dom :: ds) ty

end VLean.Core.Families.Nested.PublicCheck

namespace VLean.Core.Families.Nested.PublicCheck

/-- NpReverse relates the pending substitutions to their snoc representation
in binder order. Each infer-lams step already supplies the cons decomposition. -/
inductive ReverseSubs : List ConLeche.Expr → List ConLeche.Expr → Prop where
  | nil : ReverseSubs [] []
  | cons (x : ConLeche.Expr) (vs xs : List ConLeche.Expr) (prev : ReverseSubs vs xs) :
      ReverseSubs (x :: vs) (xs ++ [x])

end VLean.Core.Families.Nested.PublicCheck
