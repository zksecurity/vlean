import Proof.Families.RuleBinders

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- The equation's lambda application uses only the formation of its
binder annotations and the membership of its supplied arguments. Its
body may contain recursive calls. -/
theorem OpensLambdas.betaTyped {xs t u} (lam : OpensLambdas xs t u)
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} (σ ρ : Nat → V)
    (values : BinderMembers (M := M) (φ := φ) σ ρ xs)
    (formed : ∀ d A, ConLeche.Expr.fvar d A ∈ xs → IsTy (eval M φ σ ρ A)) :
    appList (eval M φ σ ρ t) (xs.map (eval M φ σ ρ)) = eval M φ σ ρ u ∧
      SpineOk (eval M φ σ ρ t) (xs.map (eval M φ σ ρ)) := by
  induction lam with
  | nil => exact ⟨rfl,trivial⟩
  | @cons xs B u A d tail ih =>
    obtain ⟨value,spine⟩ := ih (fun i X mem => values i X (List.mem_cons_of_mem _ mem))
      (fun i X mem => formed i X (List.mem_cons_of_mem _ mem))
    rw [eval_inst0 (v := .fvar d A) rfl] at value spine
    change appList (app (lamV _ _) (σ d)) _ = _ ∧
      AppliesTo (lamV _ _) (σ d) ∧ SpineOk (app (lamV _ _) (σ d)) _
    rw [app_lamV (values d A List.mem_cons_self)]
    exact ⟨value,appliesTo_lamV (formed d A List.mem_cons_self) (values d A List.mem_cons_self),spine⟩

end VLean.TermAdmission
