import Proof.K.History.Locality
import Proof.Families.PrefixReferences

/-! A point checked with extra observations about later slots can be
published in the earlier context. Its closed syntax and typing premises
ensure that neither its type nor its body can use an unpublished type. -/

set_option autoImplicit false
namespace VLean.K.History.Locality
open Core Core.Admission TermAdmission
open Core.Families (Context)
open CoreSoundness.Locality (Closed)

variable {Γ Δ : Context} {keep : Nat → Prop} {p : Point} {auth : Point → Prop}

/-- Every typing premise replays, including its reduction to a sort
and the conversion of the inferred body type. -/
theorem pointStep_of_kept (cl : Closed Δ.1 Δ.2 keep)
    (ag : Agreement Δ.1 Δ.2 Γ.1 Γ.2 keep)
    (subject : CoreSoundness.Locality.Kept keep p.type)
    (held : ∀ v, p.value.body? = some v → CoreSoundness.Locality.Kept keep v)
    (fresh : Fresh Γ p.index)
    (step : PointStep auth Δ p (publishPoint Δ p)) :
    PointStep auth Γ p (publishPoint Γ p) := by
  cases step with
  | admit _ authentic closed u formation body prop =>
    obtain ⟨t, check, reduce⟩ := formation
    obtain ⟨out, typed⟩ := replayChecked cl ag (f := .check p.type t) check subject
    refine .admit fresh authentic closed u ⟨t, typed, ?_⟩ ?_ prop
    · rcases reduce with eq | red
      · exact .inl eq
      · exact .inr (replayChecked cl ag (f := .red t (.sort u)) red out).2
    · intro v present
      obtain ⟨scope, a, value, convert⟩ := body v present
      obtain ⟨typedBody, checkValue⟩ := replayChecked cl ag (f := .check v a) value
        (held v present)
      refine ⟨scope, a, checkValue, ?_⟩
      rcases convert with eq | same
      · exact .inl eq
      · exact .inr (replayChecked cl ag (f := .defeq a p.type false) same ⟨typedBody, subject⟩).2

theorem pointStep (cl : Closed Δ.1 Δ.2 keep)
    (ag : Agreement Δ.1 Δ.2 Γ.1 Γ.2 keep)
    (known : ∀ i, HasType Δ i → keep i) (fresh : Fresh Γ p.index)
    (step : PointStep auth Δ p (publishPoint Δ p)) :
    PointStep auth Γ p (publishPoint Γ p) := by
  refine pointStep_of_kept cl ag ?_ ?_ fresh step
  · cases step with
    | admit _ _ closed _ formation _ _ =>
      obtain ⟨_, check, _⟩ := formation
      exact Families.closedCheckKept known check closed.1
  · intro v present
    cases step with
    | admit _ _ _ _ _ body _ =>
      obtain ⟨scope, _, check, _⟩ := body v present
      exact Families.closedCheckKept known check scope.1

end VLean.K.History.Locality
