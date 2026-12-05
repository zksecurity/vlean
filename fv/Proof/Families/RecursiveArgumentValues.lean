import Proof.Families.RecursiveArguments
import ConLeche.Model.Inductives.BlockRead

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- An opened telescope whose domains contain no family holes has the
same value in candidate models agreeing on earlier declarations. -/
theorem openTeleAgreeOff {E : ConLeche.Env} {names : List ConLeche.Name}
    {M M' : ConLeche.Name → List Nat → V} (agree : AgreeOff E names M M')
    (φ : ConLeche.Name → Nat) (bs : List ConLeche.Expr)
    (refs : ∀ a ∈ bs, a.constsResolve E = true)
    (clear : ∀ a ∈ bs, a.nestOcc names 0 0 = false) (σ ρ : Nat → V) (depth : Nat) :
    openTele M φ ρ σ depth bs = openTele M' φ ρ σ depth bs := by
  induction bs generalizing σ depth with
  | nil => rfl
  | cons a bs ih =>
    simp only [openTele]
    rw [eval_congr_off agree ρ (refs a List.mem_cons_self) (clear a List.mem_cons_self)]
    congr 1
    funext x
    exact ih (fun a h => refs a (List.mem_cons_of_mem _ h))
      (fun a h => clear a (List.mem_cons_of_mem _ h)) (setF σ depth x) (depth+1)

/-- For a function-valued recursive field, its input arguments have the
same telescope at both candidates. Only the recursive endpoint changes. -/
theorem RecursiveFieldView.argumentTeleAgrees {ann Γ b member params bound domain terminal args domains cursor}
    (view : RecursiveFieldView ann Γ b member params bound domain terminal args domains cursor)
    {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (n : Names) (inj : Function.Injective n.constant)
    (agree : AgreeOff E [n.constant member.former.index] M M')
    (φ : ConLeche.Name → Nat) (w : World) (σ ρ : Nat → V)
    (refs : ∀ a ∈ binderDomains n w args, a.constsResolve E = true) :
    openTele M φ ρ σ w.depth (binderDomains n w args) =
      openTele M' φ ρ σ w.depth (binderDomains n w args) := by
  have opening := view.opens
  have clear := view.independentDomains
  apply openTeleAgreeOff agree φ _ refs _ σ ρ w.depth
  simpa [memberNames,recursiveFamily] using opening.clearBinderDomains clear n inj w

end VLean.Core.Families
