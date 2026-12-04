import Proof.AdmissionSoundness.ConversionStore

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace VLean.AdmissionSoundness.Conversion
open VLean.Core VLean.AdmissionRules VLean.AdmissionRules.Examples

private instance (i : Cell) : Decidable (Ranged i) := inferInstanceAs (Decidable (_ < _))
private instance (i j : Cell) : Decidable (Lt28 i j) := inferInstanceAs (Decidable (Ranged _))
private instance (i j : Cell) : Decidable (Le28 i j) := inferInstanceAs (Decidable (Ranged _))
private instance (i : Cell) : Decidable (IsBit i) := inferInstanceAs (Decidable (_ ∨ _))
private instance (t : Table) (i : Cell) : Decidable (store.stored t i) := inferInstanceAs (Decidable (i ∈ ids t))

private theorem storedExprs (i : Cell) : store.stored .expr i ↔ i ∈ ids .expr := Iff.rfl
private theorem storedAt (t : Table) (i : Cell) : store.stored t i ↔ i ∈ ids t := Iff.rfl
private theorem toSlot (i : Cell) : store.slot i = slot i := rfl

theorem valid : store.Valid inputs (fun _ => none) buses := by
  constructor
  case emptyAxiomSet => exact ⟨by decide,rfl⟩
  case axiomSets =>
    intro i hi
    simp only [storedAt,ids,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> exact ⟨by decide,by decide,by decide,by decide,by decide⟩
  case canonicalAxiomOrder =>
    refine ⟨members 3,by decide,?_⟩
    intro i hi
    simp only [storedAt,ids,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> decide
  case expressionAxioms =>
    intro i h; simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by decide,rfl⟩
  case ids =>
    intro t i h
    cases t <;> simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at h <;> first
      | (rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      | (rcases h with rfl|rfl|rfl|rfl|rfl <;> decide)
      | (rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      | (rcases h with rfl|rfl <;> decide)
      | (rcases h with rfl|rfl|rfl|rfl <;> decide)
      | contradiction
  case expressions =>
    intro i hi; simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨?_,rfl,rfl,rfl,by decide,by decide,by decide⟩
    all_goals first | exact ⟨by decide,rfl⟩ | exact ⟨by decide,by decide,rfl⟩
  case expressionPrivacy =>
    intro i p
    have eq : store.privateTerm (store.term i) = false := by
      change store.privateTerm (expr i) = false
      unfold expr; split <;> rfl
    rw [eq]; rfl
  case levels =>
    intro i hi; simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> refine ⟨?_,by decide,rfl,rfl,rfl⟩
    all_goals first | rfl | exact ⟨⟨by decide,by decide⟩,rfl⟩
  case exprArrays => intro i hi; cases hi
  case levelArrays =>
    intro id hi; simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl
    · exact ⟨by decide,rfl,rfl,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    · exact ⟨by decide,rfl,rfl,Or.inr ⟨rfl,by decide,by decide,by decide,rfl⟩⟩
  case slotPrivacy => intros; rfl
  case slots =>
    intro i hi; simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      refine ⟨by decide,by decide,by decide,by decide,by decide,⟨by decide,rfl,rfl,by decide⟩,
        fun _ => ⟨⟨by decide,rfl⟩,trivial⟩,?_,by decide,?_,(fun _ h => nomatch h),
        fun _ => ⟨⟨by decide,rfl⟩,trivial⟩⟩
      · intro hv
        first | contradiction
              | exact ⟨⟨by decide,rfl,rfl,by decide⟩,⟨⟨by decide,rfl⟩,trivial⟩,by decide,by decide⟩
      · intro h; contradiction
  case importedSlots =>
    intro i hi; simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> intro h <;> contradiction
  case inductiveBatchMode =>
    intro i hi; simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> intro _ h <;> exact (of_decide_eq_false rfl h).elim
  case admittedNames =>
    intro i hi _; have hs := hi; simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals refine ⟨by decide,by decide,by decide,fun _ => ⟨rfl,rfl,_,hs,rfl⟩⟩
  case natPrimitivePublic =>
    intro i hi _
    simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  case exportedPublic => intro _ h; contradiction
  case publicNamesUnique =>
    intro i k hi hk _ _ eq
    simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi hk
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction
  case admittedRank => intro _ _ h; exact h
  case occurrenceBits => intro e a b h; rcases h with h | h | h | h <;> contradiction
  case annotationMatches =>
    intro i n hi
    have nonmember : ∀ pin ∈ Reserved.annotations, (store.signature i).name ≠ pin.1.name := by
      intro pin mem
      have names : Reserved.annotations.map (fun d => d.1.name) =
          ["optParam","autoParam","outParam","semiOutParam"].map (.str .anonymous ·) := by cbv
      have hn := List.mem_map_of_mem (f := fun d : Signature × Nat => d.1.name) mem
      rw [names] at hn
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hn
      simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases hn with h|h|h|h <;> rw [h] <;> decide
    change 0 = _
    symm
    apply List.countP_eq_zero.mpr
    intro pin mem both
    exact nonmember pin mem (congrArg Signature.name (eq_of_beq (Bool.and_eq_true_iff.mp both).1))
  case annotationEarlier => intros; rfl

end VLean.AdmissionSoundness.Conversion
