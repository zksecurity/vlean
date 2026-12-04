import Spec.AdmissionSoundness.Trace

set_option autoImplicit false

namespace VLean.AdmissionSoundness

open VLean.AdmissionRules

def EarlierRead (s : Store) (j : Inputs s) (i : Cell) (f : Cell → Fact) : Prop :=
  ∃ q, Lt28 q (s.slot i).rank ∧ j.available (f q)

structure Reads (s : Store) (j : Inputs s) (i : Cell) : Prop where
  formation : ∃ S sortId l, s.stored .expr sortId ∧ (s.expr sortId).kind = 2 ∧
    (s.expr sortId).x = l ∧ EarlierRead s j i (.check (s.slot i).ty S) ∧
    (S ≠ sortId → EarlierRead s j i (.red S sortId))
  body : (s.slot i).kind ≠ 0 → (s.slot i).hasValue = 1 ∧
    ∃ T, EarlierRead s j i (.check (s.slot i).value T) ∧
      (T ≠ (s.slot i).ty → EarlierRead s j i (.defEq T (s.slot i).ty 0))

structure RankedFormation (s : Store) (j : Inputs s) (i : Cell) : Prop where
  reads : ∃ S sortId l, s.stored .expr sortId ∧ (s.expr sortId).kind = 2 ∧
    (s.expr sortId).x = l ∧ s.stored .level l ∧
    ((s.slot i).kind = 2 → (s.level l).zero = 1) ∧
    EarlierRead s j i (.check (s.slot i).ty S) ∧ (S ≠ sortId → EarlierRead s j i (.red S sortId))

set_option maxHeartbeats 800000 in
theorem readPointFormation {s : Store} {j : Inputs s} {i : Cell} {core : Value}
    (kind : (s.slot i).kind.val ≤ 3) (h : Admission s j (publications s i core)) :
    RankedFormation s j i := by
  have head : (publications s i core).head?.map Publication.fact =
      some (.address i (s.slot i).address) := rfl
  generalize he : publications s i core = out at h head
  cases h <;> try (cases head; done)
  all_goals
    injection head with eq
    injection eq with eqId eqAddr
    subst i
  all_goals try (rw [‹(s.slot _).kind = _›] at kind; exact (of_decide_eq_false rfl kind).elim)
  all_goals
    expose_names
    refine ⟨S,sortL,l,‹s.allStored .expr _› _ (by simp), ‹_›, ‹_›,
      ‹s.allStored .level _› _ (by simp), ?_, ?_, ?_⟩
    · first | exact fun _ => ‹(s.level l).zero = 1›
            | rw [‹(s.slot c).kind = _›]; intro h; exact (of_decide_eq_false rfl h).elim
    · exact ⟨premise0Rank, by rwa [‹(s.slot c).rank = rank›], (‹j.read (.check _ S premise0Rank)›).1⟩
    · intro ne
      exact ⟨premise1Rank, by rw [‹(s.slot c).rank = rank›]; exact ‹_ → Lt28 premise1Rank rank› ne,
        (‹_ → j.read (.red S sortL premise1Rank)› ne).1⟩

set_option maxHeartbeats 800000 in
theorem readPoint {s : Store} {j : Inputs s} {i : Cell} {core : Value}
    (kind : (s.slot i).kind.val ≤ 3) (h : Admission s j (publications s i core)) : Reads s j i := by
  have head : (publications s i core).head?.map Publication.fact =
      some (.address i (s.slot i).address) := rfl
  generalize he : publications s i core = out at h head
  cases h <;> try (cases head; done)
  all_goals
    injection head with eq
    injection eq with eqId eqAddr
    subst i
  all_goals try (rw [‹(s.slot _).kind = _›] at kind; exact (of_decide_eq_false rfl kind).elim)
  all_goals
    expose_names
    constructor
    · refine ⟨S, sortL, l, ‹s.allStored .expr _› _ (by simp), ‹_›, ‹_›, ?_, ?_⟩
      · exact ⟨premise0Rank, by rwa [‹(s.slot c).rank = rank›], (‹j.read (.check _ S premise0Rank)›).1⟩
      · intro ne
        exact ⟨premise1Rank, by rw [‹(s.slot c).rank = rank›]; exact ‹_ → Lt28 premise1Rank rank› ne,
          (‹_ → j.read (.red S sortL premise1Rank)› ne).1⟩
    · first
      | exact fun ne => (ne ‹_›).elim
      | intro _
        refine ⟨‹_›, V, ⟨premise2Rank, by rwa [‹(s.slot c).rank = rank›], (‹j.read (.check _ V premise2Rank)›).1⟩, ?_⟩
        intro ne
        exact ⟨premise3Rank, by rw [‹(s.slot c).rank = rank›]; exact ‹_ → Lt28 premise3Rank rank› ne,
          (‹_ → j.read (.defEq V _ 0 premise3Rank)› ne).1⟩

theorem earlierRank {q r : Cell} (hq : Ranged q) (hr : Ranged r) (lt : Lt28 q r) : q.val < r.val := by
  simp only [Lt28, Ranged, Fin.val_sub] at *
  change (2013265920 + ((2013265921 - q.val + r.val) % 2013265921)) % 2013265921 < 268435456 at lt
  omega

end VLean.AdmissionSoundness
