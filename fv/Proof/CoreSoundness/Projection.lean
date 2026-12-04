import Spec.Rules.ProjectionRows
import Proof.CoreSoundness.Substitution
set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

private theorem residualAppend (t : ConLeche.Expr) (xs ys : List ConLeche.Expr) :
    ConLeche.piResidual t (xs ++ ys) =
      (ConLeche.piResidual t xs).bind (fun p => ConLeche.piResidual p ys) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => cases t <;> simp [ConLeche.piResidual, ih]

theorem cursorResidual (n : Names) (r : Nat → Nat) {infer red : Expr → Expr → Prop}
    {c np : Nat} {x t : Expr} {prop : Bool} {args : List Expr} {out : Expr}
    (h : ProjectionRows.Cursor infer red c x np prop t args out) :
    ConLeche.piResidual (term n r t) (args.map (term n r)) = some (term n r out) := by
  induction h with
  | proj_cursor_nil => rfl
  | _ =>
    simp_all [residualAppend, term, ConLeche.piResidual]
    exact (instOne (by assumption) n r).symm

theorem resultResidual (n : Names) (r : Nat → Nat) {infer red : Expr → Expr → Prop}
    {c np : Nat} {x family t out : Expr} {args : List Expr}
    (h : ProjectionRows.Result infer red c x family t args np out) :
    ∃ b, ConLeche.piResidual (term n r t) (args.map (term n r)) = some (.forallE (term n r out) b) := by
  cases h <;> exact ⟨_, cursorResidual n r (by assumption)⟩

end VLean.CoreSoundness
