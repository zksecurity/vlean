/-
The stream comparison of a generated recursor's rules, for the public nested rule.
The circuit's port is in crates/vlean-circuit/src/rule/nested_public/.

Two right-hand sides that are not equal compare through their leading `λ`s as the checker does: the
domains one level at a time, the right domain opened over the variables so far and the left one in the
same bulk pass, the variable taking the right domain, the telescope peeled while both bodies are `λ`s.
At the innermost level the opened bodies are equal terms and are typed (`InferAt`) at the next depth.
Every domain is compared by `CompareAt`, whose derivations include equality, so a syntactically equal
domain needs no separate case. Equality of the opened bodies has no annotation-insensitive atom case:
the measured bodies are equal after the common opening. A comparison of whole terms is `CompareAt`.
Nothing here is a conversion verdict of a checker.
-/
import Spec.Rules.Families.NestedPublicInference

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

/-- **The `λ` telescope of two right-hand sides.** `n` leading `λ`s are peeled; the first
telescope's domain `t₁` and the second's `t₂` are opened over `fvs`. -/
inductive LambdaTeleAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) : Nat → Nat → List ConLeche.Expr → ConLeche.Expr → ConLeche.Expr →
      ConLeche.Expr → ConLeche.Expr → Prop where
  | peel {n depth : Nat} {fvs : List ConLeche.Expr} {t₁ t₂ a c a' c' : ConLeche.Expr}
      (domain : CompareAt stage ps view depth (t₁.instantiateList fvs) (t₂.instantiateList fvs))
      (rest : LambdaTeleAt source stage ps view n (depth + 1)
        (.fvar depth (t₂.instantiateList fvs) :: fvs) a c a' c') :
      LambdaTeleAt source stage ps view (n + 1) depth fvs t₁ (.lam a c) t₂ (.lam a' c')
  | stop {depth : Nat} {fvs : List ConLeche.Expr} {t₁ b₁ t₂ b₂ : ConLeche.Expr}
      (domain : CompareAt stage ps view depth (t₁.instantiateList fvs) (t₂.instantiateList fvs))
      (terminal : (match b₁, b₂ with
        | .lam _ _, .lam _ _ => false | _, _ => true) = true)
      (equal : b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs) =
        b₂.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))
      (typed : ∃ ty, InferAt source stage ps view (depth + 1)
        (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs)) ty) :
      LambdaTeleAt source stage ps view 0 depth fvs t₁ b₁ t₂ b₂

/-- **The comparison of two right-hand sides**: a whole-term comparison, or two `λ`s whose bounded
telescope is derived. -/
def StreamCompareAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (depth : Nat) (a b : ConLeche.Expr) : Prop :=
  CompareAt stage ps view depth a b ∨
    ∃ (n : Nat) (t x t' x' : ConLeche.Expr), n ≤ comparisonLimit ∧ a = .lam t x ∧ b = .lam t' x' ∧
      LambdaTeleAt source stage ps view n depth [] t x t' x'

end VLean.Core.Families.Nested.PublicCheck
