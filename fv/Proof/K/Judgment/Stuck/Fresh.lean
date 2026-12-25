import Proof.K.Judgment.Stuck.Ranked
import Spec.TermAdmission.PointDeclarations

/-! Regression for the interface between theorem admission and Stuck.
A declaration's own slot lookup is made before the declaration is
published. It cannot imply a theorem in the prior context. The ranked
interface also permits records of a family that is not yet published. -/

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

/-- The same slot record satisfies the ranked interface at every cut. -/
theorem fresh_theorem_ranked (d : Decoders) (i : F) (rest : List F) (limit : Nat) :
    RankedDeclarations Admission.empty d [((7, i :: 2 :: rest), (1 : F))] limit where
  kind := (fresh_theorem_read d i rest).2.kind
  pointHead := (fresh_theorem_read d i rest).2.pointHead
  theoremHead := (fresh_theorem_read d i rest).2.theoremHead
  inductiveSlot := (fresh_theorem_read d i rest).2.inductiveSlot
  publicSlot := (fresh_theorem_read d i rest).2.publicSlot
  recData := by simp [Normal.RankedRecData]
  indData := by simp
  ctorOf := by simp
  ctorData := by simp
  recK := by simp
  succ := by simp

/-- Recursor data at or above the cut need not hold in the prior history.
The unranked interface would require it there. -/
theorem future_recursor_read (d : Decoders) {i np ni rank : F} {limit : Nat}
    (small : rank.val < 2 ^ 28) (future : limit ≤ rank.val) :
    RankedDeclarations Admission.empty d [((81, [i, np, ni, rank]), (1 : F))] limit ∧
    ¬ ReadsDeclarations Admission.empty d [((81, [i, np, ni, rank]), (1 : F))] := by
  constructor
  · constructor
    case pointHead =>
      intro params r code tail active
      have read := active.record (bus := 3) (start := 60) (width := 9) (by decide)
      simp at read
    case theoremHead =>
      intro params r tail active
      have read := active.record (bus := 3) (start := 141) (width := 9) (by decide)
      simp at read
    case recData =>
      intro i' np' ni' rank' sent
      simp only [List.mem_singleton, Prod.mk.injEq, List.cons.injEq] at sent
      obtain ⟨⟨_, _, _, _, rfl, _⟩, _⟩ := sent
      exact ⟨small, fun lt => (Nat.not_lt.mpr future lt).elim⟩
    all_goals simp [Normal.ReadsPublic]
  · intro reads
    exact reads.recData (List.mem_singleton_self _)

end VLean.K.Judgment.Stuck
