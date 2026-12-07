import Spec.Rules.Families.Direct
import Proof.CoreSoundness.Agreements.Environment
import ConLeche.Semantics.EvalKit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]
variable (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (σ : Nat → V)

/-- The fixed direct lambda prefix inherits each domain from the recursor type.
Only the residual rule body has to be justified at the fitting prefix values. -/
theorem LamPrefix.denoted {t rhs body : Expr} {k : Nat}
    (shape : LamPrefix t rhs k body) (ρ : Nat → V)
    (formed : WellDenoted M φ σ ρ (term n id t))
    (rest : ∀ xs, FitsS (evalTele M φ σ k ρ (term n id t)) xs →
      WellDenoted M φ σ (pushList xs ρ) (term n id body)) :
    WellDenoted M φ σ ρ (term n id rhs) := by
  induction shape generalizing ρ with
  | lam_prefix_nil =>
    exact rest [] (by trivial)
  | lam_prefix_step a b e r k prev ih =>
    obtain ⟨dom,isTy,cod,_⟩ := (WD_forallE M φ σ ρ (term n id a) (term n id b)).mp formed
    apply (WD_lam M φ σ ρ (term n id a) (term n id e)).mpr
    refine ⟨dom,isTy,fun x mem => ih _ (cod x mem) (fun xs fit => rest (x :: xs) ?_)⟩
    exact FitsS_cons.mpr ⟨mem,fit⟩

/-- At values fitting the recursor prefix, beta reduction of the direct
equation reaches the fixed minor body. -/
theorem LamPrefix.beta {t rhs body : Expr} {k : Nat}
    (shape : LamPrefix t rhs k body) (ρ : Nat → V) (xs : List V)
    (formed : WellDenoted M φ σ ρ (term n id t))
    (fit : FitsS (evalTele M φ σ k ρ (term n id t)) xs) :
    appList (eval M φ σ ρ (term n id rhs)) xs =
      eval M φ σ (pushList xs ρ) (term n id body) ∧
    SpineOk (eval M φ σ ρ (term n id rhs)) xs := by
  induction shape generalizing ρ xs with
  | lam_prefix_nil =>
    obtain rfl := List.length_eq_zero_iff.mp fit.length_eq
    exact ⟨rfl,trivial⟩
  | lam_prefix_step a b e r k prev ih =>
    cases xs with
    | nil => have := fit.length_eq; contradiction
    | cons x xs =>
      obtain ⟨mem,next⟩ := FitsS_cons.mp fit
      obtain ⟨_,isTy,cod,_⟩ := (WD_forallE M φ σ ρ (term n id a) (term n id b)).mp formed
      obtain ⟨value,spine⟩ := ih _ xs (cod x mem) next
      change appList (app (lamV _ _) x) xs = _ ∧ AppliesTo (lamV _ _) x ∧ SpineOk (app (lamV _ _) x) xs
      rw [app_lamV mem]
      exact ⟨value,appliesTo_lamV isTy mem,spine⟩

end VLean.Core.Families
