import Proof.CoreSoundness.FamilyInduction
import Spec.Rules.RecursorRows
import Proof.CoreSoundness.UniverseSubstitution
set_option autoImplicit false
namespace VLean.CoreSoundness.RecursorProof
open VLean.Core

theorem translateApps (names : Names) (index : Nat → Nat) (args : List Expr) (e : Expr) :
    term names index (args.foldl Expr.app e) = ConLeche.Expr.mkAppN (term names index e)
      (args.map (term names index)) := by
  induction args generalizing e with
  | nil => rfl
  | cons x xs ih => exact ih (.app e x)

private theorem assignedApps (φ : ConLeche.Name → Nat) (es : List ConLeche.Expr) (a b : ConLeche.Expr)
    (same : atAssignment φ a = atAssignment φ b) :
    atAssignment φ (ConLeche.Expr.mkAppN a es) = atAssignment φ (ConLeche.Expr.mkAppN b es) := by
  induction es generalizing a b with
  | nil => exact same
  | cons e es ih => exact ih (.app a e) (.app b e) (by simp [atAssignment,same])

theorem application (names : Names) (index : Nat → Nat) (φ : ConLeche.Name → Nat)
    (ds : RecursorRows.Declarations) (w : RecursorRows.Row) (out : Expr)
    (params : List ConLeche.Name) (distinct : params.Nodup) (arity : w.levels.length = params.length)
    (h : RecursorRows.Fire ds w out) :
    atAssignment φ (term names index out) =
      atAssignment φ (ConLeche.Expr.mkAppN
        ((term (declarationNames names params) id w.rhs).instantiateLevelParams params
          (w.levels.map (level names)))
        ((w.prefix ++ w.fields ++ w.tail).map (term names index))) := by
  obtain ⟨_,_,_,_,subst,rfl⟩ := h
  rw [← List.foldl_append, ← List.foldl_append, translateApps, List.append_assoc]
  exact assignedApps _ _ _ _ (universeView names φ params _ distinct arity subst index)

end VLean.CoreSoundness.RecursorProof
