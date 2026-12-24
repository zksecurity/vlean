import Proof.K.Judgment.Stuck.Premises
import Spec.TermAdmission.PointDeclarations

/-! Regression for the interface between theorem admission and Stuck.
A declaration's own slot lookup is made before the declaration is
published. It cannot imply a theorem in the prior context. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Stuck
open Swirl Core Expressions

/-- A theorem slot record is compatible with a fresh slot in an empty
history, for every choice of semantic slot and remaining slot fields. -/
theorem fresh_theorem_read (d : Decoders) (i : F) (rest : List F) :
    Admission.Fresh Admission.empty (d.slot i) ∧
    ReadsDeclarations Admission.empty d [((7, i :: 2 :: rest), (1 : F))] := by
  refine ⟨fun _ _ _ h => h, ?_⟩
  constructor
  · intro j code tail kind req tag
    simp only [List.mem_singleton, Prod.mk.injEq, List.cons.injEq] at req
    have eq : code = 2 := by tauto
    subst code
    change none = some kind at tag
    contradiction
  · intro params r code tail active
    have read := active.record (bus := 3) (start := 60) (width := 9) (by decide)
    simp at read
  · intro params r tail active
    have read := active.record (bus := 3) (start := 141) (width := 9) (by decide)
    simp at read
  all_goals simp [Normal.ReadsPublic, Normal.ReadsRecData]

end VLean.K.Judgment.Stuck
