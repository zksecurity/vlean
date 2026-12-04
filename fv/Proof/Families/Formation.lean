import Spec.Rules.Families
import Proof.TermAdmission.Formation

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V] {Γ : Context} {n : Names} {E : ConLeche.Env}
variable {t : Expr} {u w : Level}

-- A constructor field may refer to parameters and preceding fields. Its
-- checked sort gives its universe at every valuation fitting those binders.
theorem HasSort.denotation (h : HasSort Γ t u) (m : EnvModel V E)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E) (r : Reindexing)
    (φ : ConLeche.Name → Nat) (σ : Nat → V) (sc : Scoped r.available t)
    (frame : Frame r.depth (term n r.index t)) (ok : FvarsOk m.M φ σ (term n r.index t)) :
    WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n r.index t) ∧
      eval m.M φ σ ConLeche.ρ₀ (term n r.index t) ∈ˢ (univ ((level n u).eval φ) : V) := by
  obtain ⟨a,ck,conv⟩ := h
  obtain ⟨red,_,check,_⟩ := soundness V Γ.1 Γ.2 n E m φ ag r
  obtain ⟨fa,sub,sem⟩ := check _ _ ck sc frame
  obtain ⟨wt,wa,mem⟩ := sem _ ok
  have sort : eval m.M φ σ ConLeche.ρ₀ (term n r.index a) = univ ((level n u).eval φ) := by
    rcases conv with rfl | hr
    · rfl
    · have scope := (VLean.AdmissionSoundness.checkedScope m φ ag ck r.available sc)
      exact ((red _ _ hr scope fa).2.2 σ (fun f hf => ok f (sub f hf)) wa.1 wa.2.ne_pt).2
  rw [sort] at mem
  exact ⟨⟨wt, IsTy_of_mem_univ mem⟩,mem⟩

theorem HasSort.closedDenotation (h : HasSort Γ t u) (m : EnvModel V E)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E) {arity : Nat} (closed : Closed arity t)
    (φ : ConLeche.Name → Nat) : WellDenotedTy m.M φ ConLeche.σ₀ ConLeche.ρ₀ (term n id t) := by
  obtain ⟨a,ck,conv⟩ := h
  obtain ⟨wd,mem⟩ := VLean.AdmissionSoundness.formedInUniverse m ag ck conv closed.1 closed.2.1 φ
  exact ⟨wd,IsTy_of_mem_univ mem⟩

-- A polymorphic result may evaluate to Prop at one assignment and to a
-- positive universe at another. The Leq branch bounds the field at both.
theorem HasSort.fieldSmall (h : HasSort Γ t u) (bound : Zero w ∨ Leq u w)
    (m : EnvModel V E) (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E)
    (r : Reindexing) (φ : ConLeche.Name → Nat) (σ : Nat → V) (sc : Scoped r.available t)
    (frame : Frame r.depth (term n r.index t)) (ok : FvarsOk m.M φ σ (term n r.index t))
    (nonprop : ∃ ψ, (level n w).eval ψ ≠ 0) :
    eval m.M φ σ ConLeche.ρ₀ (term n r.index t) ∈ˢ (univ ((level n w).eval φ) : V) := by
  rcases bound with zero | le
  · obtain ⟨ψ,hψ⟩ := nonprop
    have hz : (level n w).eval ψ = 0 := by induction zero <;> simp_all [level,ConLeche.Level.eval]
    exact (hψ hz).elim
  · exact univ_mono (levelComparison n φ u w le) _ (h.denotation m ag r φ σ sc frame ok).2

end VLean.Core.Families
