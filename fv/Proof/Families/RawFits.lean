import Proof.Families.BinderValues

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}

/-- Converse of `Opens.rawMembers`: if the shared locals are formed and every
argument lies in its carried annotation read at the full valuation, then the
arguments fit the raw telescope at the world valuation. Parameters need only
the convertible shared domains, not equal annotations. -/
theorem Opens.rawFits {ann Γ p t z vars ds} (op : Opens ann Γ true p t vars ds z)
    {E : ConLeche.Env} (m : EnvModel V E) {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ t)
    (shared : SharedLocals m.M φ n w σ (vars.take p))
    (raw : Nat → V) (same : ∀ i, w.available i → σ (w.index i) = raw i)
    (values : ∀ x ∈ vars, raw (localDepth x) ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term n id (localDomain x))) :
    FitsS (evalTele m.M φ σ vars.length ConLeche.ρ₀ (term n w.index t))
      (vars.map fun x => raw (localDepth x)) := by
  induction op generalizing w σ with
  | nil => trivial
  | @pi t A X B body z d p xs ds head strip cv typed fresh scope _ inst tail ih =>
    obtain rfl | ⟨bad,_⟩ := head
    · have annotation : FormedAt m.M φ n w σ X := by
        cases p with
        | zero => exact formed.domain.stripped m ag (strip rfl) cv typed
        | succ _ => exact shared.1
      obtain ⟨eq,next⟩ := formed.openBody m ag annotation cv fresh.2 scope.2.2.1 inst
      have hv : raw d ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X) :=
        (readAtWorld w n raw σ same X annotation.scope ConLeche.ρ₀).symm ▸ values _ List.mem_cons_self
      have later : SharedLocals m.M φ n (w.bind d) (setF σ w.depth (raw d)) (xs.take (p-1)) := by
        cases p with
        | zero => trivial
        | succ _ => exact shared.2 _ hv
      have rel (i) (hi : (w.bind d).available i) : setF σ w.depth (raw d) ((w.bind d).index i) = raw i := by
        rcases hi with ⟨old,lt⟩ | rfl
        · simp [World.bind,extend,Nat.ne_of_lt lt,setF,Nat.ne_of_lt (w.below i old),same i old]
        · simp [World.bind,extend,setF]
      have tel := teleOpened (M := m.M) (φ := φ) (σ := σ) inst formed.scope.2 annotation.scope
        (Nat.max_le.mp fresh.2).2 scope.2.2.1 (raw d) xs.length
        (Frame.binder (Or.inr rfl) formed.frame).2.1.fvarsBelow (tail.rawSpine n (w.bind d).index)
      refine ⟨eq ▸ hv, ?_⟩
      change FitsS (evalTele m.M φ σ xs.length (ConLeche.push (raw d) ConLeche.ρ₀) (term n w.index B)) _
      rw [← tel]
      exact ih (next _ hv) later rel (fun x hx => values x (List.mem_cons_of_mem _ hx))
    · contradiction

/-- Every opened binder is a variable carrying its annotation. -/
theorem Opens.mem_fvar {ann Γ raw p t z vars ds} (op : Opens ann Γ raw p t vars ds z) :
    ∀ x ∈ vars, x = .fvar (localDepth x) (localDomain x) := by
  induction op with
  | nil => simp
  | pi _ _ _ _ _ _ _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · rfl
    · exact ih x later

/-- `Opens.rawFits` with the arguments' memberships stated per variable, as the
minor's field telescope provides them (`OpensAs.members`). -/
theorem Opens.rawFits_of_vars {ann Γ p t z vars ds} (op : Opens ann Γ true p t vars ds z)
    {E : ConLeche.Env} (m : EnvModel V E) {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ t)
    (shared : SharedLocals m.M φ n w σ (vars.take p))
    (raw : Nat → V) (same : ∀ i, w.available i → σ (w.index i) = raw i)
    (values : ∀ d A, Expr.fvar d A ∈ vars → raw d ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term n id A)) :
    FitsS (evalTele m.M φ σ vars.length ConLeche.ρ₀ (term n w.index t))
      (vars.map fun x => raw (localDepth x)) :=
  op.rawFits m ag formed shared raw same fun x hx => by
    have := values _ _ (op.mem_fvar x hx ▸ hx)
    exact this

end VLean.Core.Families
