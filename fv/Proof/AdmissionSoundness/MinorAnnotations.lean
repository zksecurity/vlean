import Proof.AdmissionSoundness.ReopenBinders
import Proof.AdmissionSoundness.FamilyUniverses

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Sem ConLeche.SetTheory

private theorem typedClosure {abs} (decode : ∀ a xs d k b, abs a xs d k b → Abs a xs d k b)
    {e out : Expr} {xs : List Expr} (close : ClosePi abs e xs out) (ns : Names)
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (σ : Nat → V)
    (typed : WellDenoted M φ σ ConLeche.ρ₀ (term ns id out)) (placed : FvarsOk M φ σ (term ns id out))
    (values : ∀ d A, Expr.fvar d A ∈ xs → σ d ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id A)) :
    ∀ d A, Expr.fvar d A ∈ xs →
      WellDenotedTy M φ σ ConLeche.ρ₀ (term ns id A) ∧ FvarsOk M φ σ (term ns id A) := by
  have vars : ∀ d A, ConLeche.Expr.fvar d A ∈ xs.map (term ns id) → σ d ∈ˢ eval M φ σ ConLeche.ρ₀ A := by
    intro d A hit
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hit
    cases x <;> cases eq
    exact values _ _ hx
  intro d A h
  exact (reopenBinders decode close ns id).typedBinders typed placed vars _ _ (List.mem_map_of_mem h)

set_option maxHeartbeats 1500000 in
private theorem recursorPrefixCloses {s : Store} {j : Inputs s} {pubs : List Publication}
    (row : Admission s j pubs) {f : FamilyContext}
    (pub : (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs) :
    s.stored .slot f.recursor ∧ ∃ e, ClosePi j.abs e (s.terms f.pre) (s.term (s.slot f.recursor).ty) := by
  cases row <;> simp [MemberPublication.outputs] at pub
  case adm_family =>
    expose_names
    subst f
    rw [‹family = _›]
    exact ⟨‹s.allStored .slot _› r (by simp),_,‹j.read (.closePi recBody pre (s.slot r).ty)›.2⟩

-- Use the recursor type twice. The first opening gives the minor's
-- well-denoted type. Opening that type at its fields places their exact
-- annotations in the same valuation, including annotations on other fvars.
theorem MinorBinder.typedFields {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {pubs : List Publication} {f : FamilyContext} (member : Admission s j pubs)
    (pub : (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs)
    {slot fields minor : Cell} (m : MinorBinder s j f slot fields minor)
    (atMinor : s.term minor ∈ s.terms f.pre) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (σ : Nat → V) (wd : WellDenoted M φ σ ConLeche.ρ₀ (familyRecType s n f))
    (values : ∀ d A, Expr.fvar d A ∈ s.terms f.pre ++ s.terms fields →
      σ d ∈ˢ eval M φ σ ConLeche.ρ₀ (term (declarationNames n (familyRecFormals s f)) id A)) :
    ∀ d A, Expr.fvar d A ∈ s.terms fields →
      let ty := term (declarationNames n (familyRecFormals s f)) id A
      WellDenotedTy M φ σ ConLeche.ρ₀ ty ∧ FvarsOk M φ σ ty := by
  let ns := declarationNames n (familyRecFormals s f)
  obtain ⟨stored,e,close⟩ := recursorPrefixCloses member pub
  have closed := (namedTemplateBounds v stored (.inl rfl) n _ (familyUniverseLayout v member pub n).1).2.2.1
  have placed : FvarsOk M φ σ (familyRecType s n f) := by
    intro l hl
    change l ∈ (term ns id (s.term (s.slot f.recursor).ty)).fvarLeaves at hl
    rw [ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar closed] at hl
    contradiction
  have first := typedClosure decode close ns σ wd placed
    (fun d A h => values d A (List.mem_append_left _ h)) _ _ (m.binder ▸ atMinor)
  exact typedClosure decode m.close ns σ first.1.1 first.2 (fun d A h => values d A (List.mem_append_right _ h))

end VLean.AdmissionSoundness
