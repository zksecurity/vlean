import Proof.Families.NestedTelescopeRules
import ConLeche.Verify.AbstractRange

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open ConLeche

theorem closeAt_lams_invariant (i : Nat) : ∀ (j : Nat) (ds : List ConLeche.Expr) (body : ConLeche.Expr),
    closeAt true i j ds body = (closeLams ds (i + j) body).abstractRange i j
  | j, [], body => by simp [closeAt, closeLams]
  | j, dom :: ds, body => by
    rw [closeAt, closeAt_lams_invariant i (j + 1), closeLams, ← Nat.add_assoc,
      abstractRange_succ]
    rfl

theorem closeAt_tele_invariant (i : Nat) : ∀ (j : Nat) (ds : List ConLeche.Expr) (body : ConLeche.Expr),
    closeAt false i j ds body = (closeTelescope ds (i + j) body).abstractRange i j
  | j, [], body => by simp [closeAt, closeTelescope]
  | j, dom :: ds, body => by
    rw [closeAt, closeAt_tele_invariant i (j + 1), closeTelescope, ← Nat.add_assoc,
      abstractRange_succ]
    rfl

theorem closeAt_lams (i : Nat) (ds : List ConLeche.Expr) (body : ConLeche.Expr) :
    closeAt true i 0 ds body = closeLams ds i body := by
  simpa [abstractRange_zero] using closeAt_lams_invariant i 0 ds body

theorem closeAt_tele (i : Nat) (ds : List ConLeche.Expr) (body : ConLeche.Expr) :
    closeAt false i 0 ds body = closeTelescope ds i body := by
  simpa [abstractRange_zero] using closeAt_tele_invariant i 0 ds body

theorem inferLams_general {source : Environment} {stage : Context} {ps : List Name} {view : Env}
    {d : Nat} {vs : List ConLeche.Expr} {e : ConLeche.Expr} {ds : List ConLeche.Expr} {ty : ConLeche.Expr}
    (h : InferLams source stage ps view d vs e ds ty) :
    InferAt source stage ps view d (e.instantiateList vs) (closeTelescope ds d ty) := by
  induction h with
  | nil d vs e ty leaf => simpa [closeTelescope] using leaf
  | cons d vs raw body dom td ty ds u opened domain dn rest ih =>
    simp only [ConLeche.Expr.instantiateList, opened, closeTelescope]
    apply InferAt.lam d dom (body.instantiateList vs 1) td (closeTelescope ds (d + 1) ty) u domain dn
    simpa [ConLeche.Expr.instantiateList_cons] using ih

theorem inferLams {source : Environment} {stage : Context} {ps : List Name} {view : Env}
    {d : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr} {ty : ConLeche.Expr}
    (h : InferLams source stage ps view d [] e ds ty) :
    InferAt source stage ps view d e (closeTelescope ds d ty) := by
  simpa [ConLeche.Expr.instantiateList_nil] using inferLams_general h

theorem abstractRange_skip (e : ConLeche.Expr) (i k c : Nat) (h : e.fvarRange ≤ i) :
    e.abstractRange i k c = e := by
  apply abstractRange_eq_self
  induction e <;> simp_all [ConLeche.Expr.fvarsBelow, ConLeche.Expr.fvarRange, Nat.max_le] <;> omega

theorem abstractPrefix_eq_range : ∀ (k c : Nat) (e : ConLeche.Expr),
    ConLeche.Expr.abstractPrefix k c e = e.abstractRange 0 k c
  | 0, c, e => by simp [ConLeche.Expr.abstractPrefix, abstractRange_zero]
  | k + 1, c, e => by
    rw [ConLeche.Expr.abstractPrefix, abstractPrefix_eq_range k (c + 1), abstractRange_succ]
    simp

end VLean.Core.Families.Nested.PublicCheck
