import Proof.BatchBoundary.ConsumerStore
import Spec.Rules.BatchBoundary

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.AdmissionSoundness.PointConsumer
open VLean.AdmissionRules VLean.AdmissionRules.Boundary
open Conversion (core slots ids)

def imports : List Cell := [0,1,2,3]
def exports : List Cell := [4,5]
def occurrences (ks : List Cell) := ks.map fun i => Occurrence.declaration i (core i)
def opening (i : Cell) : Opening :=
  let c := store.slot i
  { type := store.termValue c.ty
    fields := if c.kind = 1 then .definition (store.termValue c.value) else .axiomSlot
    axioms := (store.axiomSet c.axioms).members
    bindType := true, bindValue := c.kind == 1 }
def ports : Ports where
  opened i v o := i ∈ imports ∧ v = core i ∧ o = opening i
  verified i v := i ∈ imports ∧ v = core i
  judgmentImport _ _ := False
  judgmentExport _ _ := False

def st : Statement :=
  ⟨imports.map core,.branch (.leaf (core 4)) (.leaf (core 5))⟩

private theorem openSlot (i : Cell) (h : store.stored .slot i) :
    (storeColumns store).slot i = some (slotView store i) := by simp [storeColumns,h]
private theorem openExpr (i : Cell) (h : store.stored .expr i) :
    (storeColumns store).expression i = some (store.termValue i) := by simp [storeColumns,h]
private theorem openSet (i : Cell) (h : store.stored .axiomSet i) :
    (storeColumns store).members i = some (store.axiomSet i).members := by simp [storeColumns,h]
private instance (t : Table) (i : Cell) : Decidable (store.stored t i) := inferInstanceAs (Decidable (i ∈ ids t))

private theorem importSubset (i : Cell) (h : i ∈ imports) : i ∈ slots := by
  simp only [imports,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide

private theorem low {i : Cell} (mem : i ∈ slots) (rank : (store.slot i).rank = 0) : i ∈ imports := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction

set_option maxHeartbeats 800000 in
private theorem checkOpening (i : Cell) (hi : i ∈ imports) :
    ImportOpening (storeColumns store) i (opening i) (core i) := by
  refine ⟨slotView store i,openSlot _ (importSubset _ hi),?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [imports,List.mem_cons,List.not_mem_nil,or_false] at hi
  all_goals rcases hi with rfl|rfl|rfl|rfl
  all_goals first
    | rfl
    | exact openSet _ (by decide)
    | exact fun _ => openExpr _ (by decide)
    | exact fun _ => ⟨_,rfl,rfl,openExpr _ (by decide)⟩
    | (intro h; contradiction)

private theorem provides {i : Cell} (hi : i ∈ imports) {msg : Message}
    (pub : PublishedMessage i (slotView store i) (opening i) msg) : OnBus store inputs buses ports msg := by
  have hs := importSubset _ hi
  obtain ⟨col,hcol,rank,_,_,_,hc,_⟩ := checkOpening i hi
  rw [openSlot i hs] at hcol
  obtain rfl := Option.some.inj hcol
  cases pub with
  | verified => exact ⟨hi,hc.symm⟩
  | imported => exact ⟨hs, by
      simp only [imports,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> decide⟩
  | fact h =>
    cases h with
    | address => exact ⟨hs,rfl⟩
    | type => exact ⟨hs,rfl,rfl,rank.symm⟩
    | body enabled =>
      refine ⟨hs,beq_iff_eq.mp enabled,rfl,?_⟩
      simp only [imports,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> rfl
    | former | ctor | recData | recK | item =>
      by_cases h : (store.slot i).kind = 1 <;> simp [opening,h] at *

private theorem underlying {f : Fact} {i : Cell} (owner : importOwner f = some i) (rank : (store.slot i).rank = 0)
    (read : inputs.available f) : ∃ v o, ports.opened i v o ∧ PublishedMessage i (slotView store i) o (.fact f) := by
  cases f <;> first | contradiction | skip
  case address k addr =>
    obtain rfl := Option.some.inj owner
    obtain ⟨hk,rfl⟩ := read
    exact ⟨_,_,⟨low hk rank,rfl,rfl⟩,.fact .address⟩
  case constType k u t r =>
    by_cases hz : r = 0
    · subst r
      obtain rfl := Option.some.inj owner
      obtain ⟨hk,rfl,rfl,_⟩ := read
      exact ⟨_,_,⟨low hk rank,rfl,rfl⟩,.fact (.type rfl)⟩
    · simp [importOwner,hz] at owner
  case constValue k val r =>
    by_cases hz : r = 0
    · subst r
      obtain rfl := Option.some.inj owner
      obtain ⟨hk,defn,rfl,_⟩ := read
      exact ⟨_,_,⟨low hk rank,rfl,rfl⟩,.fact (.body (beq_iff_eq.mpr defn))⟩
    · simp [importOwner,hz] at owner
  all_goals simp [importOwner] at owner

private theorem exported {i : Cell} {v : Value} (read : inputs.available (.exportCore i v)) :
    ExportProvider store inputs i v := by
  obtain ⟨hi,late,rfl⟩ := read
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,by simp [publications],.inl consumerOpaque⟩
  · exact ⟨_,by simp [publications],.inl consumerTheorem⟩
  all_goals exact (of_decide_eq_false rfl late).elim

set_option maxHeartbeats 1500000 in
theorem rows : StoreRows store inputs buses ports (occurrences imports) (occurrences exports) st := by
  constructor
  case imports =>
    refine ⟨by decide,?_⟩
    intro k x h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    have hs := importSubset i hi
    have rz : (store.slot i).rank = 0 := by
      simp only [imports,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> rfl
    exact ⟨⟨hs,rz⟩,hi,rfl⟩
  case values => rfl
  case exports =>
    refine ⟨by decide,Or.inr ?_⟩
    apply ExportTree.node 0 [Occurrence.declaration 4 (core 4)] [Occurrence.declaration 5 (core 5)]
    · decide
    · exact ⟨0,by decide,rfl⟩
    · decide
    · exact .leaf 0 _ (by decide) ⟨⟨by decide,by decide⟩,by decide,by decide,rfl⟩
    · exact .leaf 1 _ (by decide) ⟨⟨by decide,by decide⟩,by decide,by decide,rfl⟩
  case opening =>
    intro i v h
    obtain ⟨k,hi,eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨_,hi,rfl,rfl⟩
  case openingRow =>
    rintro i v o ⟨hi,rfl,rfl⟩
    exact ⟨List.mem_map_of_mem hi,checkOpening i hi,fun _ => provides hi⟩
  case importOrigin =>
    rintro i ⟨hi,lo⟩
    refine ⟨_,List.mem_map_of_mem ?_⟩
    exact low hi (ite_eq_left lo)
  case factOrigin => exact fun _ _ => underlying
  case exportOrigin => exact fun _ _ => exported

end VLean.AdmissionSoundness.PointConsumer
