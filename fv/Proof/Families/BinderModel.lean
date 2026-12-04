import Proof.Families.Formation
import Proof.Families.Opening

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V] {Γ : Context} {n : Names} {E : ConLeche.Env}
variable {φ : ConLeche.Name → Nat} {σ : Nat → V} {r : Reindexing}

-- Reducing a type preserves its grade and the placement of its free variables.
theorem Reduces.readType {t next : Expr} (red : Reduces Γ t next) (m : EnvModel V E)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E) (sc : Scoped r.available t)
    (fr : Frame r.depth (term n r.index t)) (ok : FvarsOk m.M φ σ (term n r.index t))
    (wt : WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n r.index t)) :
    Frame r.depth (term n r.index next) ∧ FvarsOk m.M φ σ (term n r.index next) ∧
      WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n r.index next) ∧
      eval m.M φ σ ConLeche.ρ₀ (term n r.index t) = eval m.M φ σ ConLeche.ρ₀ (term n r.index next) := by
  rcases red with rfl | step
  · exact ⟨fr,ok,wt,rfl⟩
  obtain ⟨frame,sub,sem⟩ := (soundness V Γ.1 Γ.2 n E m φ ag r).1 t next step sc fr
  obtain ⟨wd,eq⟩ := sem σ ok wt.1 wt.2.ne_pt
  exact ⟨frame,ok.of_subset sub,⟨wd,eq ▸ wt.2⟩,eq⟩

theorem Converts.sameDomain {a x : Expr} (conv : Converts Γ a x) (m : EnvModel V E)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E) (sa : Scoped r.available a)
    (sx : Scoped r.available x) (fa : Frame r.depth (term n r.index a))
    (fx : Frame r.depth (term n r.index x)) (oa : FvarsOk m.M φ σ (term n r.index a))
    (ox : FvarsOk m.M φ σ (term n r.index x))
    (wa : WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n r.index a))
    (wx : WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n r.index x)) :
    eval m.M φ σ ConLeche.ρ₀ (term n r.index a) = eval m.M φ σ ConLeche.ρ₀ (term n r.index x) := by
  rcases conv with rfl | step
  · rfl
  · exact (soundness V Γ.1 Γ.2 n E m φ ag r).2.1 a x false step sa sx fa fx σ oa ox
      wa.1 wx.1 wa.2.ne_pt wx.2.ne_pt

-- Align a parameter or field's actual domain with the annotation carried
-- by the free variable before instantiating the rest of the telescope.
theorem typedAnnotation {a x : Expr} (conv : Converts Γ a x)
    (typed : a = x ∨ ∃ u, HasSort Γ x u)
    (m : EnvModel V E) (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E)
    (sa : Scoped r.available a) (sx : Scoped r.available x)
    (fa : Frame r.depth (term n r.index a)) (fx : Frame r.depth (term n r.index x))
    (oa : FvarsOk m.M φ σ (term n r.index a)) (ox : FvarsOk m.M φ σ (term n r.index x))
    (wa : WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n r.index a)) :
    WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n r.index x) ∧
      eval m.M φ σ ConLeche.ρ₀ (term n r.index a) = eval m.M φ σ ConLeche.ρ₀ (term n r.index x) := by
  rcases typed with rfl | ⟨_,h⟩
  · exact ⟨wa,rfl⟩
  · have wx := (h.denotation m ag r φ σ sx fx ox).1
    exact ⟨wx,conv.sameDomain m ag sa sx fa fx oa ox wa wx⟩

-- At a fitting value the next opened type is well-denoted. The equality
-- uses the actual binder depth, so skipped local indices cause no change.
theorem openTypeValue {a A B body : Expr} {d : Nat} (opening : Inst B [.fvar d a] 0 body)
    {M : ConLeche.Name → List Nat → V} (names : Names) (index : Nat → Nat)
    (scope : (term names index B).WScoped (index d))
    (graded : WellDenoted M φ σ ConLeche.ρ₀ (term names index (.pi A B)))
    (domain : eval M φ σ ConLeche.ρ₀ (term names index A) = eval M φ σ ConLeche.ρ₀ (term names index a))
    (val : V) (fit : val ∈ˢ eval M φ σ ConLeche.ρ₀ (term names index a)) :
    WellDenotedTy M φ (setF σ (index d) val) ConLeche.ρ₀ (term names index body) ∧
      eval M φ (setF σ (index d) val) ConLeche.ρ₀ (term names index body) =
        eval M φ σ (ConLeche.push val ConLeche.ρ₀) (term names index B) := by
  have h := (WD_forallE M φ σ ConLeche.ρ₀ _ _).mp graded
  have ha := domain.symm ▸ fit
  rw [instOne opening names index]
  simp only [term,WellDenotedTy,WD_open scope.fvarsBelow,eval_open scope.fvarsBelow]
  exact ⟨⟨h.2.2.1 val ha,h.2.2.2 val ha⟩,trivial⟩

end VLean.Core.Families
