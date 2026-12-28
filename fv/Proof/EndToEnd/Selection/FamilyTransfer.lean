import Proof.EndToEnd.Selection
import Proof.EndToEnd.Selection.FamilyTransfer.Stages

/-! A family checked in a batch over the prefix of the full history is
admitted in the selected context. The selection can omit declarations of the
prefix, provided the terms of the block do not mention them. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core Core.Families Core.Admission TermAdmission
open K.History (Assignment)

variable {ds prior kept : List Declaration} {Γ Ξ Δ : Context} {B : Families.Block}
  {allow : Nat → Bool} {roles : Roles} {ann : Nat → Option Nat} {after : Context}

/-- Freshness in the selected context (`_new`) is not used: the block assigns
every observation of its own entries, and the prefix has no facts at them. -/
theorem transfer_family (ids : Assignment) (params : Array F) (log : J0.Log) (arity : Nat → Nat)
    (old : Admits prior Γ) (full : Admits ds Ξ) (selected : Selection ds kept Δ)
    (inc : List.IsSuffix prior ds)
    (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index)
    (_new : ∀ e ∈ B.entries, Fresh Δ e.constant.index)
    (mask : ∀ i, allow i = true ↔ K.History.Stage.Scope Δ B i)
    (keptTerms : ∀ m ∈ B.members, K.History.Closure.MemberKept (K.History.Stage.Scope Δ B) m)
    (step : FamilyStep roles ann
      (K.Judgment.masked (K.History.Stage.base Γ ids params log arity) allow) B after) :
    FamilyStep roles ann Δ B (published roles Δ B) :=
  FamilyTransfer.replay
    (FamilyTransfer.shared old full (fun _ mem => inc.subset mem) selected.projection selected.admitted)
    fresh mask keptTerms step

end VLean.EndToEnd.Selection
