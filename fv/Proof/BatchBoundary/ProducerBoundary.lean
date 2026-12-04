import Proof.AdmissionSoundness.ConversionWitness
import Proof.BatchBoundary.Fold
import Proof.BatchBoundary.ConsumerBoundary

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.AdmissionSoundness.PointProducer
open VLean.AdmissionRules VLean.AdmissionRules.Boundary VLean.Core VLean.CoreSoundness
open Conversion (store inputs core slot slots valid trace)
open PointConsumer (imports occurrences)

def buses : StoreBuses := { Conversion.buses with exportOccurrence := fun i => i ∈ imports }
def ports : Ports := ⟨fun _ _ _ => False,fun _ _ => False,fun _ _ => False,fun _ _ => False⟩
def st : Statement := ⟨[],.branch (.branch (.leaf (core 0)) (.leaf (core 1)))
  (.branch (.leaf (core 2)) (.leaf (core 3)))⟩

private theorem slotCase {i : Cell} (mem : i ∈ slots) : i = 5 ∨ i = 4 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨ i = 0 := by
  simpa only [slots,List.mem_cons,List.not_mem_nil,or_false] using mem

theorem positive (i : Cell) (h : i ∈ slots) : (store.slot i).rank ≠ 0 := by
  rcases slotCase h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem validStore : store.Valid inputs (fun _ => none) buses := by
  refine { valid with exportedPublic := ?_ }
  intro i h
  change i ∈ imports at h
  simp only [imports,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> exact ⟨by decide,by decide,rfl⟩

theorem rows : StoreRows store inputs buses ports [] (occurrences imports) st := by
  refine ⟨⟨by decide,by simp⟩,rfl,⟨by decide,Or.inr ?_⟩,by simp,by simp [ports],by simp [buses,Conversion.buses],?_,?_⟩
  · have leaf (i : Cell) (hi : i ∈ imports) (mem : i ∈ slots) (k : Nat) (rk : k < 2 ^ 28) :
        ExportTree (storeBuses store inputs buses ports) k [.declaration i (core i)] (.leaf (core i)) :=
      .leaf _ _ rk ⟨hi,mem,rfl⟩
    apply ExportTree.node 0 (occurrences [0,1]) (occurrences [2,3]) _ _ (by decide)
      ⟨1,by decide,rfl⟩ (by decide)
    · exact .node 0 [_] [_] _ _ (by decide) ⟨0,by decide,rfl⟩ (by decide)
        (leaf 0 (by decide) (by decide) 0 (by decide)) (leaf 1 (by decide) (by decide) 1 (by decide))
    · exact .node 2 [_] [_] _ _ (by decide) ⟨0,by decide,rfl⟩ (by decide)
        (leaf 2 (by decide) (by decide) 2 (by decide)) (leaf 3 (by decide) (by decide) 3 (by decide))
  · intro f i owner rank read
    cases f <;> simp [importOwner] at owner
    all_goals first
      | (rintro h; contradiction)
      | (try split at owner <;> simp_all only [reduceCtorEq, Option.some.injEq])
    all_goals first
      | contradiction
      | (subst i; exact False.elim (positive _ read.1 rank))
      | (obtain ⟨_,_⟩ := owner; subst i; exact False.elim (positive _ read.1 rank))
  · rintro i v ⟨hi,rfl⟩
    exact ⟨_,by simp [publications],.inl (Conversion.publishedRow i hi)⟩

theorem points : PointBatchRows store inputs slots where
  ordinary i h := ⟨trace.ordinary i h,Conversion.unpinned i h⟩
  exactSlots i := ⟨fun h => ⟨h,positive i h⟩,And.left⟩
  distinct := trace.distinct
  ranked := trace.ranked
  admission := trace.rows

private theorem noImportsType (c u t r) : ¬(importSource store inputs).constType c u t r := by
  rintro ⟨i,_,zero,_,_,_,read⟩
  exact positive i read.1 zero

private theorem noImportsValue (c v r) : ¬(importSource store inputs).constValue c v r := by
  rintro ⟨i,_,zero,_,_,read⟩
  exact positive i read.1 zero

theorem sourceEq (ks : List Cell) : publishPoints (importSource store inputs) store ks = source store ks := by
  unfold publishPoints
  simp only [noImportsType,noImportsValue,false_or]
  rfl

theorem bridge : BatchCoreMessages store inputs slots := by
  intro prior r sub earlier
  simp only [sourceEq]
  exact Conversion.messages prior r sub earlier

end VLean.AdmissionSoundness.PointProducer
