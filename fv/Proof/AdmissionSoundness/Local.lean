import Spec.AdmissionSoundness.Dependencies
import Proof.AdmissionSoundness.References
import Proof.AdmissionSoundness.Install

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

variable {V : Type _} [ConLeche.SetTheory V] {s : Store} {j : Inputs s} {b : StoreBuses}
variable {slots : List Cell} {root i : Cell}
variable {reserved : ConLeche.Name → Option Value} {a : Value → List Nat → V}

theorem publishedMember {ks : List Cell} (m : ConLeche.Model.EnvModel V (target s ks))
    (hi : i ∈ ks) (vals : List Nat) (len : vals.length = (s.slot i).u.val) :
    ConLeche.SetTheory.Mem (m.M (slotNames.constant i.val) vals)
      (ConLeche.Sem.eval m.M (ConLeche.Level.assign (formals s i) vals)
        ConLeche.σ₀ ConLeche.ρ₀ (template s i (s.slot i).ty)) := by
  have ty := m.const_ty _ _ (foundSlot hi) vals
  rw [recordVal] at ty
  exact (ty (len.trans (formalLength s i).symm)).2

private theorem ownsAddress {core : Value}
    (row : Admission s j (publications s i core)) (kind : (s.slot i).kind = 0) :
    (s.slot i).address ∈ slotSet s i := by
  have head : (publications s i core).head?.map Publication.fact =
      some (.address i (s.slot i).address) := rfl
  generalize he : publications s i core = out at row head
  cases row <;> try (cases head; done)
  all_goals
    injection head with eq
    injection eq with eqId eqAddr
    subst i
    try solve | simp_all +decide only []
  case adm_axiom =>
    expose_names
    apply (‹j.read (.axiomUnion ..)›.2 _).mpr
    apply Or.inr ∘ Or.inl
    rw [‹j.read (.axiomSingleton ..)›.2]
    exact List.mem_singleton.mpr eqAddr.symm

theorem localModel (valid : s.Valid j reserved b) (trace : PointTrace s j slots)
    (locality : LocalCoreMessages s j slots) (admitted : root ∈ slots)
    (real : LocalRealizers V s (dependencySlice s slots root) root a) :
    let ks := dependencySlice s slots root
    root ∈ ks ∧ ∃ m : ConLeche.Model.EnvModel V (target s ks), Interprets V s ks a m.M := by
  classical
  let ks := dependencySlice s slots root
  have sub : ks.Sublist slots := List.filter_sublist
  have mem (k : Cell) : k ∈ ks ↔ k ∈ slots ∧ slotSet s k ⊆ slotSet s root := by
    simp [ks,dependencySlice]
    exact fun _ => ⟨fun h _ => h _, fun h _ hx => h hx⟩
  have liftReal : RealizesAxioms V s ks a := by
    intro pre i prior parts kind
    have hi := (mem i).mp (by simp [parts])
    obtain ⟨_,row⟩ := trace.rows i hi.1
    exact real _ _ _ parts kind (hi.2 (ownsAddress row kind))
  have batch : PointBatch s j ks := by
    refine ⟨fun i hi => (trace.slotsExact i).mpr (sub.subset hi),trace.distinct.sublist sub,?_,?_⟩
    · intro i hi kind
      have h := sub.subset hi
      obtain ⟨_,row⟩ := trace.rows i h
      exact ((readPoint (trace.ordinary i h) row).body kind).1
    · intro pre i prior parts
      have hi := (mem i).mp (by simp [parts])
      obtain ⟨_,row⟩ := locality i hi.1
      apply decodeReads (readPoint (trace.ordinary i hi.1) row) valid ((trace.slotsExact i).mpr hi.1)
        (trace.ranked.sublist sub) _ parts
      intro earlier r smaller complete
      have enough : ∀ k ∈ slots, (s.slot k).rank.val < r.val →
          slotSet s k ⊆ slotSet s i → k ∈ earlier := by
        intro k hk lt within
        exact complete k ((mem k).mpr ⟨hk,fun _ h => hi.2 (within h)⟩) lt
      refine ⟨?_,?_,?_,?_⟩
      all_goals
        intros
        rename_i read
        exact read.2 earlier (smaller.trans sub) enough
  exact ⟨(mem _).mpr ⟨admitted,fun _ => id⟩,
    modelOn valid batch (referencesOn valid batch.stored batch.checks) liftReal⟩

end VLean.AdmissionSoundness
