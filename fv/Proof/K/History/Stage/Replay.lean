import Proof.K.History.Stage.Context
import Proof.K.History.Locality.Family
import Proof.Families.StageContexts

/-! Discard the extra observations needed by the batch's induction once the
family rule has been recovered. All three stages agree on the block and the
earlier history, and each is closed there by the premises of the rule. -/
set_option autoImplicit false
namespace VLean.K.History.Stage
open Swirl Core Core.Admission Core.Families

variable {Γ : Context} {ids : Assignment} {params : Array F} {log : J0.Log}
  {arity : Nat → Nat} {B : Core.Families.Block} {ds : List Declaration} {roles : Roles}
  {ann : Nat → Option Nat} {after : Context}

theorem replay (ok : Admits ds Γ)
    (step : FamilyStep roles ann (base Γ ids params log arity) B after) :
    FamilyStep roles ann Γ B (published roles Γ B) := by
  have move (es : List Core.Families.Entry) (inside : ∀ e ∈ es, e ∈ B.entries) :
      Locality.Transfer (Scope Γ B)
        (withTypes (base Γ ids params log arity) B roles es) (withTypes Γ B roles es) :=
    ⟨closed ok step inside, agree ..⟩
  apply Locality.familyStep (K := Scope Γ B) _ step
  refine ⟨receives, ?_, ?_, ?_⟩
  · simpa only [emptyStage] using move [] (by simp)
  · rw [columnsStage, columnsStage]
    exact move B.formers (by simp [Block.entries]; grind)
  · rw [columnsStage, columnsStage]
    exact move B.entries (fun _ h => h)

end VLean.K.History.Stage
