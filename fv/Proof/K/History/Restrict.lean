import Proof.K.History.Replay

/-! Address evidence for a dependency subhistory. Restricting the
declarations preserves the recorded labels and bindings even if a point
was reused across several batches. This does not assume that deleting
an arbitrary declaration preserves admission. -/

set_option autoImplicit false
namespace VLean.K
open Core.Admission TermAdmission
open Core.Families (Context)

variable {log : J0.Log} {ds kept : List Declaration} {Γ : Context}
  {name : Nat → ConLeche.Name} {refs : Expressions.References}

theorem Point.Recorded.restrict (h : Point.Recorded log refs name ds)
    (admitted : Admits ds Γ) (inc : kept ⊆ ds) : Point.Recorded log refs name kept :=
  h.project admitted (.of_subset inc)

theorem History.Admitted.retains {ids : History.Assignment} {Δ : Context} {i : Nat}
    (h : History.Admitted ids log ds Γ)
    (inc : kept ⊆ ds) (admits : Admits kept Δ) (used : ¬Fresh Γ i)
    (keeps : ∀ d ∈ ds, ∀ n, (i, n) ∈ d.constants → d ∈ kept) :
    Point.Recorded log (Judgment.references log ids.slot) ids.name kept ∧ ¬Fresh Δ i :=
  h.project (.of_subset inc) admits used
    (fun d hd n owns => ⟨d, keeps d hd n owns, .same d⟩)

end VLean.K
