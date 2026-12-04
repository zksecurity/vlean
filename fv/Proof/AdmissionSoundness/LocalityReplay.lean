import Proof.AdmissionSoundness.LocalityMessages
import Proof.AdmissionSoundness.LocalitySlice

set_option autoImplicit false
namespace VLean.AdmissionSoundness.PointLocality
open VLean.AdmissionRules VLean.CoreSoundness

variable {s : Store} {j : Inputs s} {reserved : ConLeche.Name → Option Value} {b : StoreBuses}
variable {slots : List Cell} {members : List Value}

private def observed (j : Inputs s) (slots : List Cell) (members : List Value) : Inputs s :=
  { j with available := fun f => j.available f ∧ LocalRead s slots members f }

private theorem observe {f : Fact} (read : j.read f) (localRead : LocalRead s slots members f) :
    (observed j slots members).read f := by
  refine ⟨⟨read.1,localRead⟩,?_⟩
  cases f <;> exact read.2

private theorem check (valid : s.Valid j reserved b) (trace : PointTrace s j slots)
    (bridge : CoreMessages s j slots) {e t r : Cell} (ke : Locality.Kept (Keep s members) (s.term e))
    (h : j.read (.check e t r)) : (observed j slots members).read (.check e t r) :=
  observe h (onSlice (f := .check (s.term e) (s.term t)) valid trace
    (fun p sub all => (bridge p r sub all).1 _ _ h.1) ke)

private theorem red (valid : s.Valid j reserved b) (trace : PointTrace s j slots)
    (bridge : CoreMessages s j slots) {e t r : Cell} (ke : Locality.Kept (Keep s members) (s.term e))
    (h : j.read (.red e t r)) : (observed j slots members).read (.red e t r) :=
  observe h (onSlice (f := .red (s.term e) (s.term t)) valid trace
    (fun p sub all => (bridge p r sub all).2.2.1 _ _ h.1) ke)

private theorem defeq (valid : s.Valid j reserved b) (trace : PointTrace s j slots)
    (bridge : CoreMessages s j slots) {e t m r : Cell}
    (ke : Locality.Kept (Keep s members) (s.term e)) (kt : Locality.Kept (Keep s members) (s.term t))
    (h : j.read (.defEq e t m r)) : (observed j slots members).read (.defEq e t m r) :=
  observe h (onSlice (f := .defeq (s.term e) (s.term t) (m == 1)) valid trace
    (fun p sub all => (bridge p r sub all).2.2.2 _ _ _ h.1) ⟨ke,kt⟩)

-- Preserve the actual point row and every enabled read, including the output IDs
-- consumed by optional reductions and comparisons at their own provider ranks.
set_option maxHeartbeats 1000000 in
theorem messages (valid : s.Valid j reserved b) (trace : PointTrace s j slots)
    (bridge : CoreMessages s j slots) : LocalCoreMessages s j slots := by
  intro i hi
  obtain ⟨core,row⟩ := trace.rows i hi
  have kind := trace.ordinary i hi
  have sets := publishedSets kind row
  have slot := valid.slots i ((trace.slotsExact i).mpr hi)
  have kt := termKept valid (slotSet s i) _ slot.2.2.2.2.2.1.1 sets.1
  have kv (body : (s.slot i).kind ≠ 0) : Locality.Kept (Keep s (slotSet s i)) (s.term (s.slot i).value) :=
    termKept valid _ _ ((slot.2.2.2.2.2.2.2.1 (((readPoint kind row).body body).1)).1.1) (sets.2 body)
  refine ⟨core,?_⟩
  change Admission s (observed j slots (slotSet s i)) _
  have head : (publications s i core).head?.map Publication.fact = some (.address i (s.slot i).address) := rfl
  generalize he : publications s i core = out at row head ⊢
  cases row <;> try (cases head; done)
  all_goals
    injection head with eq
    injection eq with eqId eqAddr
    subst i
    try (rw [‹(s.slot _).kind = _›] at kind; exact (of_decide_eq_false rfl kind).elim)
  all_goals
    expose_names
    have sortKept := checkOutput valid trace bridge kt (‹j.read (.check _ S _)›.1)
    try
      have valueKept := kv (by rw [‹(s.slot _).kind = _›]; decide)
      have typeKept := checkOutput valid trace bridge valueKept (‹j.read (.check _ V _)›.1)
  all_goals first
    | apply Admission.adm_axiom c u t S sortL l ax rank premise0Rank premise1Rank singleton
        declarationTypeValue addrAxiomValue infoAxiomValue coreValue
    | apply Admission.adm_def c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank
        declarationTypeValue declaredBody addrDefValue infoDefValue coreValue
    | apply Admission.adm_thm c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank
        declarationTypeValue addrThmValue infoThmValue coreValue
    | apply Admission.adm_opaque c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank
        declarationTypeValue declaredBody addrOpaqueValue infoOpaqueValue coreValue
  all_goals first
    | assumption
    | (apply check valid trace bridge (by assumption); assumption)
    | (intro ne; apply red valid trace bridge sortKept; solve_by_elim)
    | (intro ne; apply defeq valid trace bridge typeKept kt; solve_by_elim)
    | (apply observe (by assumption); exact fun _ _ => trivial)

end VLean.AdmissionSoundness.PointLocality
