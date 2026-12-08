import Proof.Families.NestedBinderComparison
import Proof.TermAdmission.PublicRename
import Spec.Rules.Families.NestedPublicComparison

/-!
# The staged public comparison, translated to the target

`NestedPublicComparison` specifies positive comparisons of encoded public terms: `ScalarCompare`
leaves (levels, wrappers, aliases, head reducts) and `CompareDerivation` for `∀` telescopes, opened in
the checker's bulk order with the second telescope's fresh variable on both sides. This module shows
that a derivation, translated along a constant and universe renaming, is accepted by the actual
checker.

The leaves are a callback: `ScalarSound` says the renamed terms of every source `ScalarCompare` are
definitionally equal for `isDefEqCore .verified` at every eagerness. It is a proof-side hypothesis
about the leaves, discharged elsewhere, not a premise of the specification. Given it:

* `telescope_sound`: the checker's `defeqBinders`, at any fuel at least the certificate's, accepts the
  renamed telescope (renaming commutes with the bulk opening, `renameExpr_instantiateList`);
* `compare_sound`: the renamed `∀`s are `isDefEqCore`-equal, at every eagerness;
* `compareAt_sound`: the same for `CompareAt`, whose explicit limit `comparisonLimit = 4096` is below
  the checker's binder fuel (`comparisonLimit_lt_bindersFuel`).

No certificate field is a run of a checker operation.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicPiComparison
open ConLeche VLean.Core.Families.Nested.PublicCheck VLean.FamilySoundness.NestedBinderComparison
open VLean.TermAdmission.PublicRename (renameExpr renameExpr_instantiate1)

/-! ## Renaming commutes with the bulk opening -/

theorem renameExpr_instantiateList (c u : ConLeche.Name → ConLeche.Name) (e : ConLeche.Expr) :
    ∀ (vs : List ConLeche.Expr) (d : Nat),
      renameExpr c u (e.instantiateList vs d) =
        (renameExpr c u e).instantiateList (vs.map (renameExpr c u)) d
  | [], d => by simp [Expr.instantiateList_nil]
  | v :: vs, d => by
    rw [Expr.instantiateList_cons, renameExpr_instantiate1, renameExpr_instantiateList c u e vs (d + 1),
      List.map_cons, Expr.instantiateList_cons]

theorem renameExpr_forallE (c u : ConLeche.Name → ConLeche.Name) (a b : ConLeche.Expr) :
    renameExpr c u (.forallE a b) = .forallE (renameExpr c u a) (renameExpr c u b) := rfl

theorem renameExpr_fvar (c u : ConLeche.Name → ConLeche.Name) (i : Nat) (t : ConLeche.Expr) :
    renameExpr c u (.fvar i t) = .fvar i (renameExpr c u t) := rfl

/-- The comparison limit is below the checker's telescope fuel. -/
theorem comparisonLimit_lt_bindersFuel : comparisonLimit < bindersFuel := by
  rw [bindersFuel_eq]; unfold comparisonLimit; decide

/-! ## The callback -/

/-- **The scalar leaves, translated**: every source `ScalarCompare` renames to a pair the actual
checker's `isDefEqCore .verified` accepts, at every eagerness and depth. -/
def ScalarSound (stage : VLean.Core.Families.Context) (ps : List ConLeche.Name) (view : ConLeche.Env)
    (c u : ConLeche.Name → ConLeche.Name) (target : ConLeche.Env) : Prop :=
  ∀ (depth : Nat) (a b : ConLeche.Expr), ScalarCompare stage ps view a b → ∀ eager : Bool,
    isDefEqCore .verified eager target depth (renameExpr c u a) (renameExpr c u b) = .ok true

/-! ## Soundness -/

variable {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name} {view : ConLeche.Env}
  {c u : ConLeche.Name → ConLeche.Name} {target : ConLeche.Env}

mutual
/-- **A comparison derivation is the checker's acceptance** of the renamed terms. -/
theorem compare_sound (hs : ScalarSound stage ps view c u target) :
    ∀ {fuel depth : Nat} {a b : ConLeche.Expr},
      CompareDerivation stage ps view fuel depth a b → fuel ≤ bindersFuel → ∀ eager : Bool,
        isDefEqCore .verified eager target depth (renameExpr c u a) (renameExpr c u b) = .ok true
  | _, _, _, _, .scalar _ depth leaf, _, eager => hs depth _ _ leaf eager
  | _, _, _, _, .pi (fuel := f) tel, hf, eager => by
    have := telescope_sound hs tel bindersFuel (by omega) (by omega) eager
    exact isDefEqCore_forall_of_binders .verified eager target _ (by simpa [renameExpr] using this)

/-- **A telescope derivation is the checker's `defeqBinders` accepting** the renamed telescope, at
any fuel at least the derivation's. -/
theorem telescope_sound (hs : ScalarSound stage ps view c u target) :
    ∀ {fuel depth : Nat} {fvs : List ConLeche.Expr} {a b a' b' : ConLeche.Expr},
      TelescopeComparison stage ps view fuel depth fvs a b a' b' → ∀ F : Nat, fuel ≤ F →
        fuel ≤ bindersFuel → ∀ eager : Bool,
          defeqBinders .verified (pureFns .verified eager target) false F depth (fvs.map (renameExpr c u))
            (renameExpr c u a) (renameExpr c u b) (renameExpr c u a') (renameExpr c u b') = .ok true
  | _, depth, fvs, a, _, a', _, .next (fuel := f) (t := t) (b := b) (t' := t') (b' := b') dom rest, F, hF, hf,
      eager => by
    have hdom : defeqDomain (pureFns .verified eager target) depth (fvs.map (renameExpr c u)) (renameExpr c u a)
        (renameExpr c u a') ((renameExpr c u a').instantiateList (fvs.map (renameExpr c u))) = .ok true := by
      unfold defeqDomain
      by_cases hb : (renameExpr c u a == renameExpr c u a') = true
      · simp [hb, pure, Except.pure]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have := compare_sound hs dom hf eager
        rw [renameExpr_instantiateList, renameExpr_instantiateList] at this
        exact this
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have ih := telescope_sound hs rest F' (by omega) (by omega) eager
    rw [defeqBinders]
    simp only [hdom, bind, Except.bind, pure, Except.pure, renameExpr_forallE, Expr.binderPair?]
    simpa [List.map_cons, renameExpr_fvar, renameExpr_instantiateList] using ih
  | _, depth, fvs, a, b, a', b', .last (fuel := f) dom term body, F, hF, hf, eager => by
    have hdom : defeqDomain (pureFns .verified eager target) depth (fvs.map (renameExpr c u)) (renameExpr c u a)
        (renameExpr c u a') ((renameExpr c u a').instantiateList (fvs.map (renameExpr c u))) = .ok true := by
      unfold defeqDomain
      by_cases hb : (renameExpr c u a == renameExpr c u a') = true
      · simp [hb, pure, Except.pure]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have := compare_sound hs dom (by omega) eager
        rw [renameExpr_instantiateList, renameExpr_instantiateList] at this
        exact this
    have hbody := compare_sound hs body (by omega) eager
    rw [renameExpr_instantiateList, renameExpr_instantiateList] at hbody
    simp only [List.map_cons, renameExpr_fvar, renameExpr_instantiateList] at hbody
    have hnone : Expr.binderPair? false (renameExpr c u b) (renameExpr c u b') = none := by
      cases b <;> cases b' <;> simp [renameExpr, Expr.binderPair?] at term ⊢
    rw [defeqBinders]
    simp only [hdom, bind, Except.bind, pure, Except.pure, hnone]
    cases F <;>
      simp [defeqBindersInner, List.map_cons, renameExpr_fvar, renameExpr_instantiateList,
        show (pureFns .verified eager target).defeq _ _ _ = .ok true from hbody,
        pure, Except.pure, bind, Except.bind]
end

/-- **`CompareAt` is the checker's acceptance** of the renamed terms, at every eagerness. -/
theorem compareAt_sound (hs : ScalarSound stage ps view c u target) {depth : Nat}
    {a b : ConLeche.Expr} (h : CompareAt stage ps view depth a b) (eager : Bool) :
    isDefEqCore .verified eager target depth (renameExpr c u a) (renameExpr c u b) = .ok true := by
  obtain ⟨fuel, hfuel, hd⟩ := h
  exact compare_sound hs hd (Nat.le_trans hfuel (Nat.le_of_lt comparisonLimit_lt_bindersFuel)) eager

end VLean.FamilySoundness.NestedPublicPiComparison
