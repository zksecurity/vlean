import Spec.AdmissionSoundness.Dependencies
import Proof.AdmissionSoundness.Reads

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules

private theorem mapPoint {s : Store} {a b : Inputs s} {i : Cell} {core : Digest}
    (kind : (s.slot i).kind.val ≤ 3) (row : Admission s a (publications s i core))
    (map : ∀ f, a.read f → b.read f) : Admission s b (publications s i core) := by
  have head : (publications s i core).head?.map Publication.fact =
      some (.address i (s.slot i).address) := rfl
  generalize he : publications s i core = out at row head ⊢
  cases row <;> try (cases head; done)
  all_goals
    injection head with eq
    injection eq with eqId eqAddr
    subst i
    try (rw [‹(s.slot _).kind = _›] at kind; exact (of_decide_eq_false rfl kind).elim)
  case adm_axiom =>
    expose_names
    apply Admission.adm_axiom c u t S sortL l ax rank premise0Rank premise1Rank singleton declarationTypeDigest addrAxiomHash infoAxiomHash coreHash
    all_goals first | assumption | exact map _ ‹_› | exact fun h => map _ (‹_ → a.read _› h)
  case adm_def =>
    expose_names
    apply Admission.adm_def c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank declarationTypeDigest declarationValueDigest addrDefHash infoDefHash coreHash
    all_goals first | assumption | exact map _ ‹_› | exact fun h => map _ (‹_ → a.read _› h)
  case adm_thm =>
    expose_names
    apply Admission.adm_thm c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank declarationTypeDigest addrThmHash infoThmHash coreHash
    all_goals first | assumption | exact map _ ‹_› | exact fun h => map _ (‹_ → a.read _› h)
  case adm_opaque =>
    expose_names
    apply Admission.adm_opaque c u t S sortL l ax v V rank premise0Rank premise1Rank premise2Rank premise3Rank declarationTypeDigest declarationValueDigest addrOpaqueHash infoOpaqueHash coreHash
    all_goals first | assumption | exact map _ ‹_› | exact fun h => map _ (‹_ → a.read _› h)

private theorem replayLarger {s : Store} {slots : List Cell} {member : Digest → Digest → Prop}
    {small large : Digest} {f : Fact} (within : Included member small large)
    (read : LocalRead s slots member small f) : LocalRead s slots member large f := by
  intro ks sub
  specialize read ks sub
  cases f <;> try trivial
  all_goals exact fun keep => read fun k hk lt inside => keep k hk lt fun x hx => within x (inside x hx)

-- Each self-union can be supplied by union_air using its digest equality cases.
theorem equivalentLocality {s : Store} {j : Inputs s} {slots : List Cell} {b : StoreBuses}
    {member : Digest → Digest → Prop} (trace : PointTrace s j slots) (sets : AxiomSets s j b member)
    (selfUnion : ∀ i ∈ slots, j.available (.axiomUnion (s.slot i).axioms (s.slot i).axioms (s.slot i).axioms 0)) :
    (∃ annotation, SupportedRows s j slots annotation ∧ SupportedCoreMessages s j slots member annotation) ↔
    LocalCoreMessages s j slots member := by
  constructor
  · rintro ⟨ann, rows, replay⟩ i hi
    obtain ⟨core, row⟩ := rows i hi
    refine ⟨core,mapPoint (trace.ordinary i hi) row ?_⟩
    intro f h
    refine ⟨⟨h.1.1,?_⟩,?_⟩
    · have extra := h.1.2
      cases f <;> try exact fun _ _ => trivial
      all_goals
        obtain ⟨id, hAnn, hu⟩ := extra
        apply replayLarger (small := (s.axiomSet id).digest)
        · exact fun x hx => (sets.union _ _ _ _ hu x).mpr (Or.inr (Or.inl hx))
        · exact fun ks sub => replay ks sub _ _ h.1.1 hAnn
    · cases f <;> exact h.2
  · intro rows
    let ann := fun f id => LocalRead s slots member (s.axiomSet id).digest f
    refine ⟨ann,?_,fun ks sub f id _ replay => replay ks sub⟩
    intro i hi
    obtain ⟨core, row⟩ := rows i hi
    refine ⟨core,mapPoint (trace.ordinary i hi) row ?_⟩
    intro f h
    refine ⟨⟨h.1.1,?_⟩,?_⟩
    · cases f <;> first | trivial | exact ⟨_,h.1.2,selfUnion i hi⟩
    · cases f <;> exact h.2

end VLean.AdmissionSoundness
