import Proof.Families.Occurrence
import Proof.CoreSoundness.LiftReduction
import ConLeche.Model.Inductives.BlockRead

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V]

theorem IndArgs.extendsParams {args params block : List Expr} (h : IndArgs args params block) :
    ∃ tail, args = params ++ tail ∧ ∀ t ∈ tail, Occurs t block false := by
  induction h with
  | ind_args_base => exact ⟨[],(List.append_nil _).symm,by simp⟩
  | ind_args_snoc p params block x prev absent ih =>
    obtain ⟨tail,rfl,without⟩ := ih
    refine ⟨tail ++ [x],List.append_assoc ..,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact without _ h
    · obtain rfl := List.mem_singleton.mp h
      exact absent

theorem IndApp.appliedAtParams {e : Expr} {block params : List Expr} {i : Nat} {us : List Level}
    (h : IndApp e block i us params 0) :
    ∃ c levels, Get block i (.const c levels) ∧ e = apps (.const c us) params := by
  cases h
  rename_i member spine matchArgs count
  obtain ⟨tail,rfl,_⟩ := IndArgs.extendsParams matchArgs
  have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using count)
  subst tail
  exact ⟨_,_,member,by simpa [apps] using LiftProof.spineForm spine⟩

/-- Uniform fields depend on the block only through the former values at
the chosen parameters. The equality is uniform in the bound environment,
so it is preserved when a recursive field takes function arguments. -/
theorem Uniform.evalCongr {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    {e : Expr} {block params : List Expr} {us : List Level} (uniform : Uniform e block params us)
    (n : Names) (idx : Nat → Nat) (inj : Function.Injective n.constant)
    (agree : AgreeOff E (memberNames n block) M M') (φ : ConLeche.Name → Nat) (σ ρ : Nat → V)
    (refs : (term n idx e).constsResolve E = true)
    (atParams : ∀ c i vs, Get block i (.const c vs) → ∀ rank : Nat → V,
      eval M φ σ rank (term n idx (apps (.const c us) params)) =
        eval M' φ σ rank (term n idx (apps (.const c us) params))) :
    eval M φ σ ρ (term n idx e) = eval M' φ σ ρ (term n idx e) := by
  induction uniform generalizing ρ with
  | uniform_plain e block params us absent =>
    exact eval_congr_off agree ρ refs (occurrenceAtRoot n inj idx absent)
  | uniform_target _ block params us i app =>
    obtain ⟨c,vs,mem,rfl⟩ := IndApp.appliedAtParams app
    exact atParams c i vs mem ρ
  | uniform_app a b _ _ _ _ _ ha hb =>
    obtain ⟨ra,rb⟩ := Bool.and_eq_true_iff.mp refs
    simp only [term,eval_app,ha agree ρ ra atParams,hb agree ρ rb atParams]
  | uniform_lam a b _ _ _ _ _ ha hb =>
    obtain ⟨ra,rb⟩ := Bool.and_eq_true_iff.mp refs
    simp only [term,eval_lam,ha agree ρ ra atParams]
    congr 1
    funext x
    exact hb agree _ rb atParams
  | uniform_pi a b _ _ _ _ _ ha hb =>
    obtain ⟨ra,rb⟩ := Bool.and_eq_true_iff.mp refs
    simp only [term,eval_forallE,ha agree ρ ra atParams]
    congr 1
    funext x
    exact hb agree _ rb atParams
  | uniform_let a v b _ _ _ _ _ _ _ hv hb =>
    simp only [term,ConLeche.Expr.constsResolve,Bool.and_eq_true] at refs
    simp only [term,eval_letE,hv agree ρ refs.1.2 atParams,hb agree _ refs.2 atParams]
  | uniform_proj x c i _ _ _ _ ih =>
    have child := (Bool.and_eq_true_iff.mp refs).2
    simp only [term,eval_proj,ih agree ρ child atParams]

end VLean.Core.Families
