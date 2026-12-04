import Proof.AdmissionSoundness.LocalityMessages
import Proof.AdmissionSoundness.ConversionCore

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.AdmissionSoundness.Conversion
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules VLean.AdmissionRules.Examples

theorem meaning (f : Fact) (raw : available f) : inputs.meaning f := by
  have decode := fun r => messages slots r (.refl _) (fun _ hi _ => hi)
  cases f <;> try trivial <;> try contradiction
  case check e t r => exact ((decode r).1 _ _ raw).2
  case red e t r => exact ((decode r).2.2.1 _ _ raw).2
  case defEq e t mode r => exact ((decode r).2.2.2 _ _ _ raw).2
  case axiomSingleton =>
    change (_,_) ∈ _ at raw
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at raw
    rcases raw with h | h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl
  case axiomUnion =>
    change (_,_,_,_) ∈ _ at raw
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at raw
    rcases raw with h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;>
      simp [Inputs.meaning,store,members,or_self_left,or_assoc] <;> grind
  case slotPrivate i p => exact raw.2

private def observer (localSets : Bool) (i : Cell) :=
  if localSets then
    { inputs with available := fun f => available f ∧ LocalRead store slots (slotSet store i) f }
  else inputs

private def gate (i : Cell) (f : Fact) : Prop :=
  (readSlots f).flatMap (fun k => slotSet store k) ⊆ slotSet store i

private theorem readFor (localSets : Bool) {i : Cell} {f : Fact} (raw : available f)
    (allowed : gate i f) : (observer localSets i).read f := by
  cases localSets
  · exact ⟨raw,meaning _ raw⟩
  · refine ⟨⟨raw,?_⟩,?_⟩
    · intro prior _
      have within (k : Cell) (used : k ∈ readSlots f) : slotSet store k ⊆ slotSet store i :=
        fun _ hx => allowed (List.mem_flatMap.mpr ⟨k,used,hx⟩)
      have run := replay prior f raw
      cases f <;> try trivial
      all_goals exact fun keep => run fun k hk lt used => keep k hk lt (within k used)
    · cases f <;> exact meaning _ raw

private theorem storedCons (t : Table) (i : Cell) (is : List Cell) :
    store.allStored t (i :: is) ↔ store.stored t i ∧ store.allStored t is := by simp [Store.allStored]
private theorem storedNil (t : Table) : store.allStored t [] := fun _ h => nomatch h
private instance (t : Table) (i : Cell) : Decidable (store.stored t i) := inferInstanceAs (Decidable (i ∈ ids t))

-- Every witness below fixes the row's wires. The remaining goals are finite
-- store observations, core reads justified by readFor, or disabled gates.
local macro "checkPointWires" : tactic => `(tactic|
  all_goals first
    | rfl
    | solve | simp [Ranged,Lt28] <;> decide
    | solve | simp only [storedCons,storedNil,and_true] <;> decide
    | decide
    | (intro h; exact (h rfl).elim)
    | (intros; apply readFor <;> dsimp [available,gate,readSlots,slotSet,store,slot] <;> first | decide | trivial))

set_option maxHeartbeats 2500000 in
private theorem rowsFor (localSets : Bool) (i : Cell) (hi : i ∈ slots) :
    Admission store (observer localSets i) (publications store i (core i)) := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · apply Admission.adm_opaque 5 0 6 5 0 0 3 8 7 10 5 3 9 8 (store.termValue 6) (store.termValue 8)
      (slot 5).address (info 5) (core 5)
    checkPointWires
  · apply Admission.adm_thm 4 0 6 5 0 0 3 8 7 10 5 3 9 8 (store.termValue 6)
      (slot 4).address (info 4) (core 4)
    checkPointWires
  · apply Admission.adm_axiom 3 0 7 5 0 0 3 8 7 3 2 (store.termValue 7) (slot 3).address (info 3) (core 3)
    checkPointWires
  · apply Admission.adm_def 2 0 5 1 1 1 1 6 5 6 3 0 5 0 (store.termValue 5) (store.termValue 6)
      (slot 2).address (info 2) (core 2)
    checkPointWires
  · apply Admission.adm_axiom 1 0 5 1 1 1 1 4 3 0 1 (store.termValue 5) (slot 1).address (info 1) (core 1)
    checkPointWires
  · apply Admission.adm_def 0 1 3 4 4 4 0 2 3 2 1 0 1 0 (store.termValue 3) (store.termValue 2)
      (slot 0).address (info 0) (core 0)
    checkPointWires

theorem publishedRow (i : Cell) (hi : i ∈ slots) : Admission store inputs (publications store i (core i)) :=
  rowsFor false i hi

theorem locality : LocalCoreMessages store inputs slots := fun i hi => ⟨_,rowsFor true i hi⟩

theorem trace : PointTrace store inputs slots where
  slotsExact _ := Iff.rfl
  ordinary i hi := by simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  distinct := by decide
  ranked := by exact of_decide_eq_true rfl
  rows i hi := ⟨_,rowsFor false i hi⟩
  types _ _ _ _ := Iff.rfl
  values _ _ _ := Iff.rfl

end VLean.AdmissionSoundness.Conversion
