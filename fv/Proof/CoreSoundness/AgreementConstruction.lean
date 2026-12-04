import Spec.CoreSoundness.RecursiveRecursor

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core
open Recursive (Agreements)

theorem noLift {s : Environment} {n : Names} (h : ∀ c, s.quotAddress c = none) : QuotientLiftAgreement s n := by
  constructor <;> rintro c q ⟨_,pin,_⟩ <;> rw [h] at pin <;> cases pin

theorem noInd {s : Environment} {n : Names} (h : ∀ c, s.quotAddress c = none) : QuotientIndAgreement s n := by
  constructor; intro c q _ pin; rw [h] at pin; cases pin

theorem noFamilyRows {s : Environment} {n : Names} {env : ConLeche.Env}
    (a : EnvironmentAgreement s n env) (r : ∀ c p i q, ¬s.recData c p i q)
    (l : QuotientLiftAgreement s n) (k : QuotientIndAgreement s n) :
    Agreements s RecursorRows.emptyDeclarations n env := by
  refine ⟨a,?_,?_,?_,?_,?_,?_,l,k⟩
  · constructor; intros; contradiction
  · intro _ _ _ _ _ _ h; cases h
  · constructor; intros; contradiction
  · constructor
    · intro c p i q _ h; exact (r c p i q h).elim
    all_goals intros; contradiction
  · constructor; intros; contradiction
  · intro _ _ _ _ _ _ h; cases h

theorem emptyAgreement {s : Environment} {n : Names} {env : ConLeche.Env}
    (a : EnvironmentAgreement s n env) (r : ∀ c p i q, ¬s.recData c p i q)
    (pins : ∀ c, s.quotAddress c = none) : Agreements s RecursorRows.emptyDeclarations n env :=
  noFamilyRows a r (noLift pins) (noInd pins)

end VLean.CoreSoundness
