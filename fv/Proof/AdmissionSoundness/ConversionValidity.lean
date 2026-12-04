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

private instance (i n : Cell) (a h : Digest) : Decidable (buses.axiomPrefix i n a h) :=
  inferInstanceAs (Decidable ((i,n,a,h) ∈ _))

theorem valid : store.Valid inputs (fun _ => none) buses := by
  constructor
  case emptyAxiomsHash => rfl
  case emptyAxiomSet => intro _; rfl
  case axiomSets => intro i hi; simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl <;> exact ⟨by decide,by decide,by decide,by decide⟩
  case nonemptyAxiomSet =>
    intro i hi
    dsimp only
    intro _ nonempty
    simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl
    all_goals first | exact (nonempty rfl).elim | refine ⟨label 11,?_⟩; decide
                    | refine ⟨label 13,?_⟩; decide
  case axiomPrefixes =>
    intro i k a h mem
    change (_,_,_,_) ∈ _ at mem
    simp only [buses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with h' | h' | h' | h' <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h'
    all_goals refine ⟨by decide,rfl,by decide,by decide,by decide,by decide,?_⟩
    all_goals first | exact fun ne => (ne rfl).elim
                    | exact fun _ => ⟨label 11,label 23,by decide,by decide,rfl⟩
  case axiomPrefixUnique =>
    intro _ _ _ _ _ _ x y
    simp only [buses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at x y
    rcases x with h|h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;> rcases y with h|h|h|h <;> simp_all +decide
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
  case natPrimitivePublic => intros; rfl
  case exportedPublic => intro _ h; contradiction
  case publicNamesUnique =>
    intro i k _ _ _ _ eq
    have name (x : Cell) : (store.slot x).name = label (x + 10) := by
      rw [toSlot]; unfold slot; split <;> rfl
    have eq' := congrArg (fun (v : Digest) => v[0]) eq
    simp only [name,label,Vector.getElem_replicate] at eq'
    apply Fin.ext
    have he := congrArg Fin.val eq'
    simp only [Fin.val_add] at he
    change (i.val + 10) % 2013265921 = (k.val + 10) % 2013265921 at he
    omega
  case admittedRank => intro _ _ h; exact h
  case occurrenceBits => intro e a b h; rcases h with h | h | h | h <;> contradiction
  case annotationMatches =>
    intro i n hi; simp only [storedAt,ids,slots,List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide [Store.binderAnnotationCount,store,slot,annotationPins,label,exampleStore]
  case annotationEarlier => intros; rfl

end VLean.AdmissionSoundness.Conversion
