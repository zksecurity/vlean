import Proof.AdmissionSoundness.Reads
import Proof.AdmissionSoundness.Records
import Proof.TermAdmission.Formation

set_option autoImplicit false

namespace VLean.AdmissionSoundness

open VLean.Core VLean.AdmissionRules VLean.CoreSoundness
variable {tables : RecursorRows.Declarations}
open ConLeche.Model ConLeche.Sem ConLeche.SetTheory ConLeche.SetModel

variable {s : Store} {j : Inputs s} {reserved : ConLeche.Name → Option Value} {buses : StoreBuses}
variable {slots before prior : List Cell} {i : Cell}

private theorem fromEarlier {f : Cell → Fact} {P : List Cell → Prop}
    (ordered : slots.Pairwise (fun i k => (s.slot k).rank.val ≤ (s.slot i).rank.val))
    (parts : slots = before ++ i :: prior) (range : Ranged (s.slot i).rank)
    (read : EarlierRead s j i f)
    (decode : ∀ q, j.available (f q) → ∀ ks, ks.Sublist slots →
      (∀ k ∈ slots, (s.slot k).rank.val < q.val → k ∈ ks) → Ranged q ∧ P ks) : P prior := by
  obtain ⟨q, lt, hq⟩ := read
  have rq := (decode q hq slots (.refl _) (fun _ hk _ => hk)).1
  have earlier := earlierRank rq range lt
  subst slots
  have tail : prior.Sublist (before ++ i :: prior) :=
    (List.Sublist.cons _ (.refl prior)).trans (List.sublist_append_right ..)
  apply (decode q hq prior tail ?_).2
  intro k hk hkq
  rcases List.mem_append.mp hk with hb | ht
  · have := (List.pairwise_append.mp ordered).2.2 k hb i List.mem_cons_self
    omega
  · rcases List.mem_cons.mp ht with rfl | hin
    · omega
    · exact hin

theorem decodeReads {msgs : Inputs s} (read : Reads s msgs i)
    (valid : s.Valid j reserved buses) (stored : s.stored .slot i)
    (ordered : slots.Pairwise (fun i k => (s.slot k).rank.val ≤ (s.slot i).rank.val))
    (bridge : CoreMessages s msgs slots) (parts : slots = before ++ i :: prior) :
    Typing (source s prior) RecursorRows.emptyDeclarations (s.term (s.slot i).ty) (s.term (s.slot i).value) ((s.slot i).kind ≠ 0) := by
  have range := (valid.slots i stored).2.2.2.1
  obtain ⟨T,sortId,l,hs,hk,hx,ht,hr⟩ := read.formation
  have view := (valid.expressions sortId hs).1
  simp only [Store.exprView, hk] at view
  have sort : s.term sortId = .sort (s.decodeLevel l) := by exact hx ▸ view.2
  constructor
  · refine ⟨s.term T,s.decodeLevel l, fromEarlier ordered parts range ht (fun q h ks sub all =>
        (bridge ks q sub all).1 _ _ h), ?_⟩
    by_cases eq : T = sortId
    · exact Or.inl (eq ▸ sort)
    · rw [← sort]
      exact Or.inr (fromEarlier ordered parts range (hr eq) fun q h ks sub all =>
        (bridge ks q sub all).2.2.1 _ _ h)
  · intro nonax
    obtain ⟨_,U,hu,he⟩ := read.body nonax
    refine ⟨_, fromEarlier ordered parts range hu (fun q h ks sub all =>
      (bridge ks q sub all).1 _ _ h), ?_⟩
    by_cases eq : U = (s.slot i).ty
    · exact Or.inl (congrArg s.term eq)
    · exact Or.inr (fromEarlier ordered parts range (he eq) fun q h ks sub all =>
        (bridge ks q sub all).2.2.2 _ _ _ h)

theorem decodePoint (valid : s.Valid j reserved buses) (trace : PointTrace s j slots)
    (bridge : CoreMessages s j slots) (parts : slots = before ++ i :: prior) :
    Typing (source s prior) RecursorRows.emptyDeclarations (s.term (s.slot i).ty) (s.term (s.slot i).value) ((s.slot i).kind ≠ 0) := by
  have hi : i ∈ slots := by simp [parts]
  obtain ⟨core, row⟩ := trace.rows i hi
  have read := readPoint (trace.ordinary i hi) row
  exact decodeReads read valid ((trace.slotsExact i).mpr hi) trace.ranked bridge parts

end VLean.AdmissionSoundness
