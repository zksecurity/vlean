import ConLeche.Verify.Subst
import ConLeche.Verify.Cached.Erase

/-!
These shift identities show when bounds imply the original expression is returned.
The store's lbr and fvb can be conservative: it also includes free-variable
annotations, while these expression operations do not descend into them.
These equations justify skipping whenever the corresponding exact bound is
at most the cursor, including when a conservative store bound implies it.
-/

namespace NestedShiftBounds

open ConLeche

-- Rust: np-shift-inst1-skip
theorem instantiate1_skip (e v : Expr) (depth : Nat)
    (h : e.bvarBound ≤ depth) : e.instantiate1 v depth = e :=
  Expr.instantiate1_eq_self (Expr.looseBVarsBounded_iff.mpr h)

-- Rust: np-shift-instl-skip
theorem instantiateList_skip (e : Expr) (vs : List Expr) (depth : Nat)
    (h : e.bvarBound ≤ depth) : e.instantiateList vs depth = e :=
  Expr.instantiateList_eq_self (Expr.looseBVarsBounded_iff.mpr h)

-- Rust: np-shift-lift-skip
theorem lift_skip (e : Expr) (amount cutoff : Nat)
    (h : e.bvarBound ≤ cutoff) : e.liftLooseBVars amount cutoff = e :=
  Expr.liftLooseBVars_eq_self (Expr.looseBVarsBounded_iff.mpr h)

-- Rust: np-shift-instlift-skip
theorem instantiateLift_skip (e : Expr) (vs : List Expr) (depth : Nat)
    (h : e.bvarBound ≤ depth) : e.instantiateLift vs depth = e :=
  Expr.instantiateLift_of_bvarBound_le vs e depth h

private theorem abstract1_eq_self : ∀ {e : Expr} {i depth : Nat},
    Expr.fvarsBelow i e → e.abstract1 i depth = e := by
  intro e
  induction e <;> intro i depth hb <;>
    simp_all only [Expr.fvarsBelow, Expr.abstract1]
  rw [ite_eq_right (by omega)]

-- Rust: np-shift-abs1-skip
theorem abstract1_skip (e : Expr) (i depth : Nat)
    (h : e.fvarRange ≤ i) : e.abstract1 i depth = e :=
  abstract1_eq_self (Expr.fvarB_le (by simpa [Expr.fvarB_eq] using h))

-- Rust: np-shift-linst-skip
theorem instantiateLevelParams_skip (e : Expr) (ks : List Name) (us : List Level)
    (h : e.hasLevelParam = false) : e.instantiateLevelParams ks us = e :=
  Expr.instantiateLevelParams_eq_self h

end NestedShiftBounds
