import Proof.Families.SharedBinders

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

theorem OpensWith.domainLength {ann Γ raw p t z vars domains}
    (opening : Opens ann Γ raw p t vars domains z) : domains.length = vars.length := by
  induction opening <;> simp_all

/-- Each constructor field domain is formed at every fitting prefix.
No value is requested for a later domain, which may be empty. -/
theorem OpensWith.fieldFormed {ann Γ p t z vars domains} (opening : Opens ann Γ true p t vars domains z)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ t)
    (shared : SharedLocals m.M φ n w σ (vars.take p)) :
    ∀ (i : Nat) (A : Expr), domains[i]? = some A → ∀ values,
      FitsS (evalTele m.M φ σ i ConLeche.ρ₀ (term n w.index t)) values →
      FormedAt m.M φ n (openedWorld w (vars.take i)) (openedValues σ w.depth values) A := by
  induction opening generalizing w σ with
  | nil => simp
  | @pi t A X B body z d p xs ds head strip cv typed fresh scope closed inst tail ih =>
    obtain rfl | ⟨bad,_⟩ := head
    · intro i D hit values fit
      cases i with
      | zero =>
        obtain rfl := Option.some.inj hit
        have empty : values = [] := List.length_eq_zero_iff.mp fit.length_eq
        subst values
        exact formed.domain
      | succ i =>
        cases values with
        | nil => exact False.elim (Nat.noConfusion fit.length_eq)
        | cons value values =>
          have annotation : FormedAt m.M φ n w σ X := by
            cases p with
            | zero => exact formed.domain.stripped m ag (strip rfl) cv typed
            | succ _ => exact shared.1
          obtain ⟨same,next⟩ := formed.openBody m ag annotation cv fresh.2 scope.2.2.1 inst
          have inActual : value ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index A) := fit.1
          have inCarried := same ▸ inActual
          have sharedTail : SharedLocals m.M φ n (w.bind d) (setF σ w.depth value) (xs.take (p-1)) := by
            cases p with
            | zero => trivial
            | succ _ => exact shared.2 value inCarried
          have domainCount : ds.length = xs.length := OpensWith.domainLength tail
          have beforeEnd : i ≤ xs.length := by
            have tailHit : ds[i]? = some D := hit
            have bound := (List.getElem?_eq_some_iff.mp tailHit).1
            omega
          have spine : ((term n (w.bind d).index body).stripPis i).isSome = true :=
            stripPis_isSome_le beforeEnd (tail.rawSpine n (w.bind d).index)
          have opened := teleOpened (M := m.M) (φ := φ) (σ := σ) inst formed.scope.2 annotation.scope
            (Nat.max_le.mp fresh.2).2 scope.2.2.1 value i
            (Frame.binder (Or.inr rfl) formed.frame).2.1.fvarsBelow spine
          have restFit : FitsS (evalTele m.M φ (setF σ w.depth value) i ConLeche.ρ₀
              (term n (w.bind d).index body)) values := opened.symm ▸ fit.2
          exact ih (next value inCarried) sharedTail i D hit values restFit
    · contradiction

end VLean.Core.Families
