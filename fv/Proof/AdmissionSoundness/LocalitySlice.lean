import Proof.AdmissionSoundness.LocalityStore
import Proof.CoreSoundness.Solution

set_option autoImplicit false
namespace VLean.AdmissionSoundness.PointLocality
open VLean.AdmissionRules VLean.CoreSoundness

variable {s : Store} {j : Inputs s} {reserved : ConLeche.Name → Option Value} {b : StoreBuses}
variable {slots : List Cell}

private theorem restrictSource {big prior : List Cell} {available : Nat → Prop}
    (priorIn : ∀ i ∈ prior, i ∈ big) (cut : ∀ i ∈ big, available i.val ↔ i ∈ prior) :
    Locality.source (source s big) available = source s prior := by
  have providers (p : Cell → Prop) (n : Nat) :
      (available n ∧ ∃ i ∈ big, i.val = n ∧ p i) ↔ ∃ i ∈ prior, i.val = n ∧ p i := by
    constructor
    · rintro ⟨av,i,hi,rfl,h⟩; exact ⟨i,(cut _ hi).mp av,rfl,h⟩
    · rintro ⟨i,hi,rfl,h⟩; exact ⟨(cut _ (priorIn _ hi)).mpr hi,i,priorIn _ hi,rfl,h⟩
  unfold Locality.source source
  congr 1
  · funext n u t r; apply propext; exact providers _ _
  · funext n t r; apply propext; exact providers _ _
  · funext n p i r; apply propext; simp

private theorem emptyTables (a : Nat → Prop) :
    Locality.tables Core.RecursorRows.emptyDeclarations a = Core.RecursorRows.emptyDeclarations := by
  simp [Locality.tables,Core.RecursorRows.emptyDeclarations]

abbrev GlobalRead (s : Store) (slots : List Cell) (r : Cell) (f : Core.Recursive.Fact) :=
  ∀ prior, prior.Sublist slots → (∀ i ∈ slots, (s.slot i).rank.val < r.val → i ∈ prior) →
    Ranged r ∧ pointJudgments (source s prior) f

theorem onSlice (valid : s.Valid j reserved b) (trace : PointTrace s j slots)
    {r : Cell} {f : Core.Recursive.Fact} {members : List Value}
    (read : GlobalRead s slots r f) (subjects : Locality.Subjects (Keep s members) f)
    (prior : List Cell) (sub : prior.Sublist slots)
    (required : ∀ k ∈ slots, (s.slot k).rank.val < r.val → slotSet s k ⊆ members → k ∈ prior) :
    Ranged r ∧ pointJudgments (source s prior) f := by
  classical
  let big := slots.filter (fun i => decide (i ∈ prior ∨ (s.slot i).rank.val < r.val))
  have mem (i : Cell) : i ∈ big ↔ i ∈ slots ∧ (i ∈ prior ∨ (s.slot i).rank.val < r.val) := by simp [big]
  have subBig : big.Sublist slots := List.filter_sublist
  have full := read big subBig (fun i hi lt => (mem i).mpr ⟨hi,.inr lt⟩)
  let available := fun n => Keep s members n ∨ ∃ i ∈ prior, i.val = n
  have priorIn (i : Cell) (hi : i ∈ prior) := (mem i).mpr ⟨sub.subset hi,.inl hi⟩
  have cut (i : Cell) (hi : i ∈ big) : available i.val ↔ i ∈ prior := by
    constructor
    · rintro (kept | ⟨k,hk,eq⟩)
      · obtain ⟨hs,hp | lt⟩ := (mem i).mp hi
        · exact hp
        · exact required i hs lt (kept i rfl)
      · exact Fin.ext eq ▸ hk
    · exact fun hp => .inr ⟨i,hp,rfl⟩
  have replay := ((coreLocality _ _ _ available (closure valid trace members subBig)
    (fun _ h => .inl h) f subjects).2 full.2).2
  rw [restrictSource priorIn cut,emptyTables] at replay
  exact ⟨full.1,replay⟩

-- A formation check and its optional reduction can have different provider
-- ranks. Recover the check's output support once on the complete source.
theorem checkOutput (valid : s.Valid j reserved b) (trace : PointTrace s j slots)
    (messages : CoreMessages s j slots) {members : List Value} {e t r : Cell}
    (subj : Locality.Kept (Keep s members) (s.term e)) (h : j.available (.check e t r)) :
    Locality.Kept (Keep s members) (s.term t) := by
  have der := ((messages slots r (.refl _) (fun _ hi _ => hi)).1 e t h).2
  exact ((coreLocality _ _ _ _ (closure valid trace members (.refl _)) (fun _ => id)
    (.check (s.term e) (s.term t)) subj).2 der).1

end VLean.AdmissionSoundness.PointLocality
