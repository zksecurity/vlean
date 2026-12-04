/-
Decoded store observations used by the family admission rows. A failed
identifier comparison may occur on equal decoded terms. Annotation reads
the reserved matcher count and the order on stored expression identifiers.
The link to rule/family.rs at 389aed5b is by inspection, without a differential
CI check. See Spec.Rules.AdmissionStore for expression identifiers.
-/
import Spec.Rules.InductiveStructural

set_option autoImplicit false

namespace VLean.Core

inductive Contains : List Expr → Expr → Bool → Prop where
  -- rule/family.rs Rule::contains_expr(true) for "contains-nil"
  | contains_nil (x : Expr) : Contains [] x false
  -- rule/family.rs Rule::contains_expr(false) for "contains-snoc"
  | contains_snoc (p : List Expr) (x tail : Expr) (inner hit : Bool)
      (prev : Contains p x inner) (idHit : hit = true → x = tail)
      : Contains (p ++ [tail]) x (hit || inner)

inductive Annotation (matchCount : Nat → Nat → Nat) (earlierInner : Expr → Expr → Prop) : Expr → Expr → Prop where
  -- rule/family.rs Rule::annotation("leaf")
  | annotation_leaf (e h : Expr) (args : List Expr) (spine : Spine e h args)
      (head : ∀ (c : Nat) (us : List Level), h ≠ .const c us) : Annotation matchCount earlierInner e e
  -- rule/family.rs Rule::annotation("const")
  | annotation_const (e : Expr) (c : Nat) (us : List Level) (args : List Expr)
      (spine : Spine e (.const c us) args) (matchesCount : matchCount c args.length = 0)
      : Annotation matchCount earlierInner e e
  -- rule/family.rs Rule::annotation("step")
  | annotation_step (e : Expr) (c : Nat) (us : List Level) (args : List Expr)
      (spine : Spine e (.const c us) args) (matchesCount : matchCount c args.length = 1)
      (inner out : Expr) (first : Get args 0 inner) (earlier : earlierInner inner e)
      (prev : Annotation matchCount earlierInner inner out)
      : Annotation matchCount earlierInner e out

end VLean.Core
