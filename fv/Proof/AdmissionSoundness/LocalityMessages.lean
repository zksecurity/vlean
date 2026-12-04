import Spec.AdmissionSoundness.Dependencies

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

-- Replaying one enabled core read at the consuming declaration's set. The
-- prefix may contain other slots; it must contain every earlier slot whose
-- exported set is included in the consumer's set.
def LocalRead (s : Store) (slots : List Cell)
    (consumerSet : List Value) (f : Fact) : Prop :=
  ∀ prior : List Cell, prior.Sublist slots →
    let keep := fun r : Cell => ∀ k ∈ slots, (s.slot k).rank.val < r.val →
      slotSet s k ⊆ consumerSet → k ∈ prior
    match f with
    | .check e t r => keep r → Ranged r ∧ pointJudgments (source s prior) (.check (s.term e) (s.term t))
    | .infer e t r => keep r → Ranged r ∧ pointJudgments (source s prior) (.infer (s.term e) (s.term t))
    | .red e t r => keep r → Ranged r ∧ pointJudgments (source s prior) (.red (s.term e) (s.term t))
    | .defEq e t mode r => keep r → Ranged r ∧
        pointJudgments (source s prior) (.defeq (s.term e) (s.term t) (mode == 1))
    | _ => True

-- Every enabled read of the point row, including each optional conversion,
-- replays on a slice. PointLocality.messages proves this property
-- for every valid point trace from the global CoreMessages bridge.
def LocalCoreMessages (s : Store) (j : Inputs s) (slots : List Cell) : Prop :=
  ∀ i ∈ slots, ∃ core, Admission s
    { j with available := fun f => j.available f ∧ LocalRead s slots (slotSet s i) f }
    (publications s i core)

end VLean.AdmissionSoundness
