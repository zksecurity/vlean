import Proof.K.History.Reuse.Block
import Proof.EndToEnd.Readback.Recursors.Nested

/-! The recursor coordinates of a nested block that a batch checks.

An original recursor has number zero under the former of its own member. The
auxiliary at position `i` has number `i + 1` under the first former. The bound
on the number of auxiliaries comes from the rows that publish their names. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions
open Nested Nested.Formation
open Family.Parent (ParentChecks)
open EndToEnd.Recursors (Link Number Positions)
open Header (ofNat_val val_ofNat)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {H : Header.Tables} {r : Frame} {j : Nat}

section Header
variable (layout : Layout key) (setup : Setup params log) (checks : ParentChecks key)
  (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
  (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
include layout setup checks row base

/-- The original and the auxiliary recursors have their coordinates at the
addresses of their local slots. -/
theorem nested_reuse_links (names : NameChecks key) :
    Reuse.Links ids log (b.nestedBlock ids H r) where
  original := by
    intro m mem
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    simp only [nestedBlock, Header.Tables.publicBlock, List.getElem?_zipWith_eq_some] at at_
    obtain ⟨m, x, memAt, recAt, rfl⟩ := at_
    have lt := (List.getElem?_eq_some_iff.mp memAt).1
    have pos : Positions (ofNat H.members.length) (ofNat i) (ofNat i) 0 := by
      rw [base.members_length, ofNat_val]
      rw [base.members_length] at lt
      exact .inl ⟨by rwa [val_ofNat lt], rfl, rfl⟩
    obtain ⟨p, c, f, g, h⟩ := b.nested_link ids layout setup checks row base memAt recAt pos
    change Link log (ids.address ((b.localReader ids).slot m.slot))
      (ids.address ((b.localReader ids).slot x.slot)) 0
    rw [← f, ← g, ids.address_slot, ids.address_slot]
    exact h
  auxiliary := by
    intro i a at_
    simp only [nestedBlock, Header.Tables.publicBlock, List.getElem?_map, List.getElem?_drop,
      Option.map_eq_some_iff] at at_
    obtain ⟨x, recAt, rfl⟩ := at_
    have store : Judgment.Application.Store key params b.w.publicValues b.w.heights b.w.traces b.events
        (b.localReader ids) :=
      ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, (b.store ids layout setup).agrees⟩
    have nonempty : 0 < H.members.length := by
      rw [base.members_length]
      exact (Header.header_facts store row).members_pos
    have memAt := List.getElem?_eq_getElem nonempty
    have recs := (List.getElem?_eq_some_iff.mp recAt).1
    have firstRec := List.getElem?_eq_getElem (l := H.recs) (i := 0) (by omega)
    obtain ⟨_, replay⟩ := setup.replay
    have short := ((Names.recursorNames b.evaluated names.publication names.arrays names.get names.chains
      b.logged replay row base names.heads).auxiliary memAt recAt).1
    let n : Number := ⟨i + 1, by omega⟩
    have pos : Positions (ofNat H.members.length) (ofNat 0) (ofNat (H.members.length + i)) n := by
      rw [base.recs_length] at recs
      refine .inr ⟨?_, rfl, ?_⟩
      · rw [val_ofNat recs, base.members_length, ofNat_val]; simp
      · rw [val_ofNat recs, base.members_length, ofNat_val]; simp [n]
    obtain ⟨p, c, f, g, h⟩ := b.nested_link ids layout setup checks row base memAt recAt pos
    refine ⟨_, List.getElem?_zipWith_eq_some.mpr ⟨_, _, memAt, firstRec, rfl⟩, n, rfl, ?_⟩
    change Link log (ids.address ((b.localReader ids).slot H.members[0].slot))
      (ids.address ((b.localReader ids).slot x.slot)) n
    rw [← f, ← g, ids.address_slot, ids.address_slot]
    exact h

end Header
end VLean.K.History.Batch

#print axioms VLean.K.History.Batch.nested_reuse_links
