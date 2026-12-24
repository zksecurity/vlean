import Proof.K.History.Locality
import Proof.TermAdmission.PublicSupport

/-! A point checked with extra observations about later slots can be
published in the earlier context. Its closed syntax and typing premises
ensure that neither its type nor its body can use an unpublished type. -/

set_option autoImplicit false
namespace VLean.K.History.Locality
open Core Core.Admission TermAdmission
open Core.Families (Context)
open CoreSoundness.Locality (Closed Kept)

variable {Γ Δ : Context} {keep : Nat → Prop} {p : Point} {auth : Point → Prop}

theorem kept_of_check {e t : Expr} (known : ∀ i, HasType Δ i → keep i)
    (typed : Check Δ.1 Δ.2 e t) (closed : e.fvb = 0) : Kept keep e := by
  have refs := closedCheckReferences known typed closed
  clear typed closed
  induction e <;> simp_all [References, Kept]

/-- Every typing premise replays, including its reduction to a sort
and the conversion of the inferred body type. -/
theorem pointStep (cl : Closed Δ.1 Δ.2 keep)
    (ag : Agreement Δ.1 Δ.2 Γ.1 Γ.2 keep)
    (known : ∀ i, HasType Δ i → keep i) (fresh : Fresh Γ p.index)
    (step : PointStep auth Δ p (publishPoint Δ p)) :
    PointStep auth Γ p (publishPoint Γ p) := by
  cases step with
  | admit _ authentic closed u formation body prop =>
    obtain ⟨t, check, reduce⟩ := formation
    have subject := kept_of_check known check closed.1
    obtain ⟨out, typed⟩ := replayChecked cl ag (f := .check p.type t) check subject
    refine .admit fresh authentic closed u ⟨t, typed, ?_⟩ ?_ prop
    · rcases reduce with eq | red
      · exact .inl eq
      · exact .inr (replayChecked cl ag (f := .red t (.sort u)) red out).2
    · intro v present
      obtain ⟨scope, a, value, convert⟩ := body v present
      obtain ⟨held, checkValue⟩ := replayChecked cl ag (f := .check v a) value
        (kept_of_check known value scope.1)
      refine ⟨scope, a, checkValue, ?_⟩
      rcases convert with eq | same
      · exact .inl eq
      · exact .inr (replayChecked cl ag (f := .defeq a p.type false) same ⟨held, subject⟩).2

end VLean.K.History.Locality
