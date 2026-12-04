import Proof.AdmissionSoundness.ConversionCore

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.AdmissionSoundness.Conversion
open VLean.AdmissionRules VLean.AdmissionRules.Examples

private theorem membersAt (i : Cell) (x : Digest) :
    member (store.axiomSet i).digest x ↔ x ∈ members (setDigest i) := Iff.rfl

theorem sets : AxiomSets store inputs buses member where
  zeroStored := by change (0 : Cell) ∈ ids .axiomSet; decide
  empty x := by change x ∈ ([] : List Digest) → False; simp
  opened i hi _ x := by
    change i ∈ ids .axiomSet at hi
    simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    all_goals
      simp +decide [membersAt,members,setDigest,buses,Prod.mk.injEq,exists_or]
  singleton i addr h x := by
    change (_,_) ∈ _ at h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h | h <;> obtain ⟨rfl,rfl⟩ := h <;>
      simp +decide [membersAt,members,setDigest]
  union out a c d h x := by
    change (_,_,_,_) ∈ _ at h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;>
      simp +decide [membersAt,members,setDigest,or_self_left,or_assoc] <;> grind

theorem sliceEq (root : Cell) : dependencySlice store member slots root =
    slots.filter (fun i => decide (members (setDigest (slot i).axioms) ⊆ members (setDigest (slot root).axioms))) := by
  classical
  apply List.filter_congr
  intro i _
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; rfl)

theorem sliceCases {root : Cell} (mem : root ∈ slots) :
    dependencySlice store member slots root = slots ∨
    dependencySlice store member slots root = [2,1,0] ∨
    dependencySlice store member slots root = [0] := by
  rw [sliceEq]
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end VLean.AdmissionSoundness.Conversion
