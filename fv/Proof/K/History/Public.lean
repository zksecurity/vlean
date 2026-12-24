import Proof.K.History.Batch
import Proof.K.Privacy

/-! Privacy observations in published histories. During checking of a nested
certificate there can also be private declarations. The induction below is
only for the contexts after each whole admission step. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl Core Core.Families Core.Admission
open FamilySoundness.NestedPublicContextFold

private theorem published_public {Γ : Context} (b : Block) (roles : Roles) (i : Nat)
    (prior : Γ.1.slotPrivate i = false) : (published roles Γ b).1.slotPrivate i = false := by
  simp only [published, withTypes]
  cases b.entries.find? (fun e => e.constant.index == i) <;> simp [prior]

private theorem auxiliary_public {Γ : Context} (p : Nested.PublicBlock) (i : Nat)
    (prior : Γ.1.slotPrivate i = false) : (p.auxTypes Γ true).1.slotPrivate i = false := by
  simp only [Nested.PublicBlock.auxTypes]
  cases p.auxiliary.find? (fun e => e.constant.index == i) <;> simp [prior]

theorem public_history : ∀ {ds Γ}, Admits ds Γ →
    (∀ i, Γ.1.slotPrivate i = false) ∧ (∀ e, Γ.2.exprPrivate e = false)
  | _, _, .empty => ⟨fun _ => rfl, fun _ => rfl⟩
  | _, _, .point previous _ step => by
    cases step
    have old := public_history previous
    exact old
  | _, _, @Admits.quotient _ _ _ d previous _ step => by
    cases step
    have old := public_history previous
    cases h : d.part <;> simp only [publishQuotient, h] <;> exact old
  | _, _, .family previous _ _ _ step => by
    obtain ⟨rfl, _⟩ := familyStep_published step
    obtain ⟨slots, terms⟩ := public_history previous
    exact ⟨fun i => published_public _ _ i (slots i), terms⟩
  | _, _, @Admits.nested _ _ _ p _ _ previous _ _ step => by
    have pub := step.publication
    subst pub
    obtain ⟨slots, terms⟩ := public_history previous
    exact ⟨fun i => auxiliary_public p i (published_public _ _ i (slots i)), terms⟩

variable {ds : List Declaration} {Γ : Context} {ids : Assignment} {log : J0.Log}

theorem Admitted.publicSlots (ok : Admitted ids log ds Γ)
    (slot : F → Nat) (traces : List (Option Trace)) : Privacy.PublicSlots Γ.1 slot traces :=
  fun _ _ => (public_history ok.reaches).1 _

theorem Admitted.exprPrivacy (ok : Admitted ids log ds Γ) : Privacy.ExprPrivacy Γ :=
  fun e _ => (public_history ok.reaches).2 e

end VLean.K.History
