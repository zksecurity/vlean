import Proof.AdmissionSoundness.RecursorSpine

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

-- Read each field at its own raw depth. The actual ClosePi derivation identifies
-- the domain and the abstracted body even when those depths are nonconsecutive.
theorem applyAtFrame {abs} {b t : Expr} {xs : List Expr}
    (decode : ∀ a s d k c, abs a s d k c → Abs a s d k c) (row : ClosePi abs b xs t)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {φ : ConLeche.Name → Nat} (σ ρ : Nat → V) {v : V}
    (typed : v ∈ˢ eval M φ σ ρ (term n id t))
    (fields : ∀ d a, .fvar d a ∈ xs → σ d ∈ˢ eval M φ σ ρ (term n id a)) :
    appList v (xs.map (fun x => eval M φ σ ρ (term n id x))) ∈ˢ eval M φ σ ρ (term n id b) := by
  induction row with
  | close_pi_nil => exact typed
  | close_pi_snoc b a body t d xs bound ab _ src _ ih =>
    have step := ih typed (fun i A h => fields _ _ (List.mem_append_left _ h))
    rw [term,eval_forallE] at step
    have arg := fields d a (List.mem_append_right _ List.mem_cons_self)
    have applied := app_mem_piV step arg
    have hb : (term n id b).looseBVarsBounded 0 = true := by
      apply ConLeche.Expr.looseBVarsBounded_iff.mpr
      rw [boundedTerm,src]
      exact Nat.le_refl _
    rw [abstractMapped n (decode _ _ _ _ _ ab) id bound (fun _ lt => Nat.ne_of_lt lt)] at applied
    change _ ∈ˢ eval M φ σ (ConLeche.push (σ d) ρ) ((term n id b).abstract1 d 0) at applied
    rw [← instE_zero,evalAbstract _ _ _ _ _ hb] at applied
    have same : setF σ d (σ d) = σ := by funext i; by_cases h : i = d <;> simp [setF,h]
    simpa [List.map_append,appList_append,term,same] using applied

theorem MinorBinder.applyAtFrame {s : Store} {j : Inputs s} {f : FamilyContext} {k fs m : Cell}
    (minor : MinorBinder s j f k fs m) (decode : ∀ a xs d h b, j.abs a xs d h b → Abs a xs d h b)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {φ : ConLeche.Name → Nat} (σ ρ : Nat → V) {v : V} (typed : v ∈ˢ eval M φ σ ρ (term n id minor.type))
    (fields : ∀ d a, .fvar d a ∈ s.terms fs → σ d ∈ˢ eval M φ σ ρ (term n id a)) :
    let read := fun x => eval M φ σ ρ (term n id x)
    appList v ((s.terms fs).map read) ∈ˢ app (appList (read (s.term f.motive)) (minor.indices.map read))
      (appList (M (n.constant k.val) ((s.universes f.shifted).map (fun u => (level n u).eval φ)))
        ((s.terms f.params ++ s.terms fs).map read)) := by
  simpa only [term,RecursorProof.translateApps,eval_app,eval_mkAppN_appList,eval_const,List.map_map,
    Function.comp_def] using VLean.AdmissionSoundness.applyAtFrame decode minor.close n σ ρ typed fields

end VLean.AdmissionSoundness
