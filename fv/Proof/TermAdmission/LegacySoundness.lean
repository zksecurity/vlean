import Proof.TermAdmission.BasisHistory

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

theorem internalSoundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, Covered d) (noNested : NoNested h.declarations)
    (points : ∀ p, Declaration.point p ∈ h.declarations → p.name ∈ Reserved.protectedNames →
      p.name ∈ SmallBasis.PointNames)
    (ax : Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty)) :
    ∃ (a : Nat → List Nat → V) (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      CoreSoundness.Agreements Γ.1 Γ.2 n E ∧
      (∀ φ r, CoreSoundness.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Core.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by
  obtain ⟨a,⟨s⟩⟩ := SmallBasis.buildSequentialOnBasis h.reaches ax points
    (SmallBasis.familyExtensions h.reaches (fun b mem => coverage (.family b) mem))
    noNested
  obtain ⟨types,full,consistent⟩ := s.claims
  exact ⟨a,_,s.env,s.model,s.interprets,types,s.agreements,full,consistent⟩

end VLean.TermAdmission
