import Proof.AdmissionSoundness.ConversionCore

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.AdmissionSoundness.Conversion
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules VLean.AdmissionRules.Examples

private theorem meaning (f : Fact) (raw : available f) : inputs.meaning f := by
  have decode := fun r => messages slots r (.refl _) (fun _ hi _ => hi)
  cases f <;> try trivial <;> try contradiction
  case check e t r => exact ((decode r).1 _ _ raw).2
  case red e t r => exact ((decode r).2.2.1 _ _ raw).2
  case defEq e t mode r => exact ((decode r).2.2.2 _ _ _ raw).2
  case slotPrivate i p => exact raw.2

private def observer (localSets : Bool) (i : Cell) :=
  if localSets then
    { inputs with available := fun f => available f ∧ LocalRead store slots member (slotSet store i) f }
  else inputs

private def gate (i : Cell) (f : Fact) : Prop :=
  (readSlots f).flatMap (fun k => members (slotSet store k)) ⊆ members (slotSet store i)

private theorem readFor (localSets : Bool) {i : Cell} {f : Fact} (raw : available f)
    (allowed : gate i f) : (observer localSets i).read f := by
  cases localSets
  · exact ⟨raw,meaning _ raw⟩
  · refine ⟨⟨raw,?_⟩,?_⟩
    · intro prior _
      have within (k : Cell) (used : k ∈ readSlots f) : Included member (slotSet store k) (slotSet store i) :=
        fun x hx => allowed (List.mem_flatMap.mpr ⟨k,used,hx⟩)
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
    Admission store (observer localSets i) (publications store i (slot i).address) := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · apply Admission.adm_opaque 5 0 6 5 0 0 3 8 7 10 5 3 9 8 (label 46) (label 48)
      (label 15) (label 0) (label 15)
    checkPointWires
  · apply Admission.adm_thm 4 0 6 5 0 0 3 8 7 10 5 3 9 8 (label 46)
      (label 14) (label 0) (label 14)
    checkPointWires
  · apply Admission.adm_axiom 3 0 7 5 0 0 3 8 7 3 2 (label 47) (label 13) (label 0) (label 13)
    checkPointWires
  · apply Admission.adm_def 2 0 5 1 1 1 1 6 5 6 3 0 5 0 (label 45) (label 46) (label 12) (label 0) (label 12)
    checkPointWires
  · apply Admission.adm_axiom 1 0 5 1 1 1 1 4 3 0 1 (label 45) (label 11) (label 0) (label 11)
    checkPointWires
  · apply Admission.adm_def 0 1 3 4 4 4 0 2 3 2 1 0 1 0 (label 43) (label 42) (label 10) (label 0) (label 10)
    checkPointWires

theorem locality : LocalCoreMessages store inputs slots member := fun i hi => ⟨_,rowsFor true i hi⟩

theorem trace : PointTrace store inputs slots where
  slotsExact _ := Iff.rfl
  ordinary i hi := by simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  distinct := by decide
  ranked := by exact of_decide_eq_true rfl
  rows i hi := ⟨_,rowsFor false i hi⟩
  types _ _ _ _ := Iff.rfl
  values _ _ _ := Iff.rfl

end VLean.AdmissionSoundness.Conversion
