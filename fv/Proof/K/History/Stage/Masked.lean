import Proof.K.Judgment.Eligible
import Proof.Families.StageContexts

/-! Hiding implicit addresses commutes with the stages of a family that
retains all its own slots. The columns of such a family are not masked, and
the mask of the earlier history does not change its types. -/
set_option autoImplicit false
namespace VLean.K.History.Stage
open Core Core.Families
open Judgment (masked)

variable {Γ : Context} {B : Core.Families.Block} {roles : Roles} {allow : Nat → Bool}

theorem masked_all (Γ : Context) : masked Γ (fun _ => true) = Γ := rfl

theorem masked_types (own : ∀ e ∈ B.entries, allow e.constant.index = true)
    (es : List Core.Families.Entry) :
    withTypes (masked Γ allow) B roles es = masked (withTypes Γ B roles es) allow := by
  have kept {i : Nat} {e : Core.Families.Entry}
      (hit : B.entries.find? (fun x => x.constant.index == i) = some e) : allow i = true := by
    have same : e.constant.index = i := by simpa using List.find?_some hit
    exact same ▸ own e (List.mem_of_find?_eq_some hit)
  unfold withTypes masked CoreSoundness.Locality.pinSource
  dsimp only
  congr 2
  all_goals
    funext i
    cases hit : B.entries.find? (fun x => x.constant.index == i) with
    | none => simp
    | some e => simp [kept hit]

theorem masked_columns (own : ∀ e ∈ B.entries, allow e.constant.index = true) :
    withColumns (masked Γ allow) B roles = masked (withColumns Γ B roles) allow := by
  rw [← emptyStage, ← emptyStage, masked_types own]

end VLean.K.History.Stage
