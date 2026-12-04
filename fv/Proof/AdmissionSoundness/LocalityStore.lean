import Spec.AdmissionSoundness.Dependencies
import Spec.CoreSoundness.Locality
import Proof.AdmissionSoundness.Reads

set_option autoImplicit false
namespace VLean.AdmissionSoundness.PointLocality
open VLean.AdmissionRules VLean.CoreSoundness

variable {s : Store} {j : Inputs s} {reserved : ConLeche.Name → Option Value} {b : StoreBuses}
variable {slots : List Cell}

def Keep (s : Store) (members : List Value) (c : Nat) : Prop :=
  ∀ i : Cell, i.val = c → slotSet s i ⊆ members

def ExprSet (s : Store) (e : Cell) := (s.axiomSet (s.expr e).axioms).members

-- Each child has a smaller ranged expression ID. Projections inherit their
-- target's support; the owner's slot is present only in the privacy calculation.
theorem termKept (v : s.Valid j reserved b) (members : List Value) (e : Cell)
    (stored : s.stored .expr e) (included : ExprSet s e ⊆ members) :
    Locality.Kept (Keep s members) (s.term e) := by
  induction n : e.val using Nat.strongRecOn generalizing e with
  | ind n ih =>
    have child (i : Cell) (h : s.child e i) (sub : ExprSet s i ⊆ ExprSet s e) :=
      ih i.val (n ▸ earlierRank (v.ids _ i h.1) (v.ids _ e stored) h.2) i h.1 (sub.trans included) rfl
    have view := (v.expressions e stored).1
    have sets := v.expressionAxioms e stored
    simp only [Store.exprView] at view
    simp only [Store.exprAxioms] at sets
    split at view <;> rename_i tag <;> simp only [tag] at sets
    · rw [view]; trivial
    · rw [view.2.1]; exact child _ view.1 (by simp only [ExprSet,sets.2.2]; exact List.Subset.refl _)
    · rw [view.2]; trivial
    · rw [view.2.2]
      intro i eq
      obtain rfl : i = (s.expr e).x := Fin.ext eq
      simpa only [ExprSet,slotSet,sets.2.2] using included
    · rw [view.2.2]; exact ⟨child _ view.1 (fun _ hx => (sets.2 _).mpr (.inl hx)),
        child _ view.2.1 (fun _ hx => (sets.2 _).mpr (.inr (.inl hx)))⟩
    · rw [view.2.2]; exact ⟨child _ view.1 (fun _ hx => (sets.2 _).mpr (.inl hx)),
        child _ view.2.1 (fun _ hx => (sets.2 _).mpr (.inr (.inl hx)))⟩
    · rw [view.2.2]; exact ⟨child _ view.1 (fun _ hx => (sets.2 _).mpr (.inl hx)),
        child _ view.2.1 (fun _ hx => (sets.2 _).mpr (.inr (.inl hx)))⟩
    · rw [view.2.2.2]; exact ⟨child _ view.1 (fun _ hx => (sets.2 _).mpr (.inl hx)),
        child _ view.2.1 (fun _ hx => (sets.2 _).mpr (.inr (.inl hx))),
        child _ view.2.2.1 (fun _ hx => (sets.2 _).mpr (.inr (.inr hx)))⟩
    · rw [view.2.2.2.2]; exact child _ view.2.2.2.1 (by simp only [ExprSet,sets.2.2]; exact List.Subset.refl _)
    · obtain ⟨_,h⟩ := view; rw [h]; trivial
    · obtain ⟨_,h⟩ := view; rw [h]; trivial

set_option maxHeartbeats 800000 in
theorem publishedSets {i : Cell} {core : Value} (kind : (s.slot i).kind.val ≤ 3)
    (row : Admission s j (publications s i core)) :
    ExprSet s (s.slot i).ty ⊆ slotSet s i ∧
    ((s.slot i).kind ≠ 0 → ExprSet s (s.slot i).value ⊆ slotSet s i) := by
  have head : (publications s i core).head?.map Publication.fact =
      some (.address i (s.slot i).address) := rfl
  generalize he : publications s i core = out at row head
  cases row <;> try (cases head; done)
  all_goals
    injection head with eq
    injection eq with eqId eqAddr
    subst i
    try (rw [‹(s.slot _).kind = _›] at kind; exact (of_decide_eq_false rfl kind).elim)
  all_goals
    expose_names
    refine ⟨fun _ h => (‹j.read (.axiomUnion ..)›.2 _).mpr (.inl h),?_⟩
    first | exact fun ne => (ne ‹_›).elim | exact fun _ _ h => (‹j.read (.axiomUnion ..)›.2 _).mpr (.inr (.inl h))

theorem closure (v : s.Valid j reserved b) (trace : PointTrace s j slots)
    (members : List Value) {prior : List Cell} (sub : prior.Sublist slots) :
    Locality.Closed (source s prior) Core.RecursorRows.emptyDeclarations (Keep s members) := by
  have publication (i : Cell) (hi : i ∈ prior) : ExprSet s (s.slot i).ty ⊆ slotSet s i ∧
      ((s.slot i).kind ≠ 0 → ExprSet s (s.slot i).value ⊆ slotSet s i) := by
    obtain ⟨_,row⟩ := trace.rows i (sub.subset hi)
    exact publishedSets (trace.ordinary i (sub.subset hi)) row
  constructor
  · constructor
    · rintro _ _ _ _ kept ⟨i,hi,rfl,_,rfl,_⟩
      exact termKept v _ _ (v.slots i ((trace.slotsExact i).mpr (sub.subset hi))).2.2.2.2.2.1.1
        ((publication i hi).1.trans (kept i rfl))
    · rintro _ _ _ kept ⟨i,hi,rfl,kind,rfl,_⟩
      obtain ⟨_,row⟩ := trace.rows i (sub.subset hi)
      have ne : (s.slot i).kind ≠ 0 := by rw [kind]; decide
      have hv := ((readPoint (trace.ordinary i (sub.subset hi)) row).body ne).1
      have validSlot := v.slots i ((trace.slotsExact i).mpr (sub.subset hi))
      exact termKept v _ _ ((validSlot.2.2.2.2.2.2.2.1 hv).1.1)
        (((publication i hi).2 ne).trans (kept i rfl))
    -- All four implicit address classifiers in the point source are disabled.
    · intro c n _ _ pin _; simp [Locality.ImplicitPin,source] at pin
  -- Point admission publishes neither constructor links nor recursor items.
  · intro _ _ _ h; exact h.elim
  · intro _ _ _ _ _ _ h; exact h.elim

end VLean.AdmissionSoundness.PointLocality
