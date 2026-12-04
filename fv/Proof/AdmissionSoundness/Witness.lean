import Proof.CoreSoundness.FamilyEmbedding
import Proof.AdmissionSoundness.StoreWitness
import Spec.AdmissionSoundness.Declarations

set_option autoImplicit false
set_option maxRecDepth 8192

namespace VLean.AdmissionSoundness.Witness
open VLean.AdmissionRules VLean.AdmissionRules.Examples VLean.Core

private theorem covers (ks : List Cell) (hk : (0 : Cell) ∈ ks) :
    (source store ks).constType 0 0 (Expr.sort (.succ .zero)) 2 :=
  ⟨0,hk,rfl,rfl,rfl,rfl⟩

private theorem constCheck : VLean.Core.Check (source store [1,0]) (store.term 3) (store.term 1) :=
  .check_const 0 0 2 [] _ _ rfl (covers _ (by simp)) (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩

private theorem storedCons (t : Table) (i : Cell) (is : List Cell) :
    store.allStored t (i :: is) ↔ store.stored t i ∧ store.allStored t is := by
  simp [Store.allStored]

private theorem storedNil (t : Table) : store.allStored t [] := fun _ h => nomatch h

private instance (t : Table) (i : Cell) : Decidable (store.stored t i) := by
  cases t <;> simp only [store,exprId] <;> infer_instance

private theorem definitionRow : Admission store inputs (publications store 0 (label 15)) := by
  apply Admission.adm_def 0 0 1 2 2 2 0 0 1 2 1 0 1 0 (label 31) (label 30)
    (label 11) (label 13) (label 15)
  all_goals first
    | rfl
    | solve | simp [Ranged,Lt28] <;> decide
    | solve | simp only [storedCons, storedNil, and_true] <;> decide
    | decide
    | solve | intro h; exact (h rfl).elim
    | apply And.intro
      · simp +decide [inputs,available,store,label,exampleStore]
      · first | trivial | exact VLean.Core.Check.check_sort _ ⟨rfl,rfl⟩

private theorem axiomRow : Admission store inputs (publications store 1 (label 14)) := by
  apply Admission.adm_axiom 1 0 3 1 1 1 1 4 3 0 1 (label 32) (label 10) (label 12) (label 14)
  all_goals first
    | rfl
    | solve | simp [Ranged,Lt28] <;> decide
    | solve | simp only [storedCons, storedNil, and_true] <;> decide
    | decide
    | solve | intro h; exact (h rfl).elim
    | apply And.intro
      · simp +decide [inputs,available,store,label,exampleStore]
      · first | trivial | exact constCheck

theorem pointTrace : PointTrace store inputs [1,0] where
  slotsExact i := by change (i = 0 ∨ i = 1) ↔ _; simp [or_comm]
  ordinary i hi := by simp at hi; rcases hi with rfl | rfl <;> decide
  distinct := by decide
  ranked := by simp only [List.pairwise_cons, List.mem_singleton, forall_eq,
    List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]; decide
  rows i hi := by
    simp at hi
    rcases hi with rfl | rfl
    · exact ⟨_,axiomRow⟩
    · exact ⟨_,definitionRow⟩
  types _ _ _ _ := Iff.rfl
  values _ _ _ := Iff.rfl

theorem coreMessages : CoreMessages store inputs [1,0] := by
  intro prior r _ complete
  refine ⟨?_, fun _ _ h => False.elim h, fun _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩
  intro e t h
  rcases h with ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨by decide +revert, VLean.CoreSoundness.Recursive.fullLegacy (f := .check _ _) (VLean.CoreSoundness.Check.check_sort .zero ⟨rfl,rfl⟩)⟩
  · exact ⟨by decide +revert, VLean.CoreSoundness.Recursive.fullLegacy (f := .check _ _) (VLean.CoreSoundness.Check.check_sort (.succ .zero) ⟨rfl,rfl⟩)⟩
  · refine ⟨?_, VLean.CoreSoundness.Recursive.fullLegacy (f := .check _ _) (VLean.CoreSoundness.Check.check_const 0 0 2 [] _ _ rfl (covers _ (complete 0 (by simp) (by decide)))
        (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)⟩
    decide +revert

private theorem splitSlots {pre post : List Cell} {i : Cell} (parts : [1,0] = pre ++ i :: post) :
    (i = 1 ∧ post = [0]) ∨ (i = 0 ∧ post = []) := by
  cases pre with
  | nil => simp_all
  | cons p ps =>
    simp only [List.cons_append, List.cons.injEq] at parts
    cases ps <;> simp_all

theorem syntaxOk : PrefixSyntax store [1,0] := by
  intro pre i prior parts e he
  rcases splitSlots parts with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases he with rfl | ⟨h,rfl⟩ <;> first | rfl | contradiction

theorem axiomsOk (V : Type _) [ConLeche.SetTheory V] :
    RealizesAxioms V store [1,0] (fun _ _ => ConLeche.SetTheory.empty) := by
  intro pre i prior parts kind m old vals len
  rcases splitSlots parts with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h := old 0 (by simp) []
    change m.M (slotNames.constant 0) [] = ConLeche.SetTheory.univ 0 at h
    change ConLeche.SetTheory.Mem _ (m.M (slotNames.constant 0) [])
    rw [h]; exact ConLeche.SetTheory.empty_mem_univ 0
  · contradiction

end VLean.AdmissionSoundness.Witness
