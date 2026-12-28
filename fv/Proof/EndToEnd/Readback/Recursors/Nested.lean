import Proof.EndToEnd.Readback.Recursors.Assignment
import Proof.K.Family.Parent
import Proof.K.Nested.Formation.Admission
import Proof.K.Nested.Formation.Distinct.History

/-! The original and auxiliary recursors published by a nested header
are linked to the former that supplies their name. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions
open Nested Nested.Formation
open Family.Parent (ParentChecks blockHashes interface_unique checkInterface)
open EndToEnd.Recursors (Link Linked Number Positions suffix)
open Header (MemData RecData ofNat_val val_ofNat)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {H : Header.Tables} {r : Frame} {j : Nat}

section Header
variable (layout : Layout key) (setup : Setup params log) (checks : ParentChecks key)
  (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
  (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)

include layout setup checks row base

/-- All entries are addressed relative to the same header and publication rank. -/
theorem nested_link {i t : Nat} {m : MemData} {x : RecData} {n : Number}
    (memAt : H.members[i]? = some m) (recAt : H.recs[t]? = some x)
    (position : Positions (ofNat H.members.length) (ofNat i) (ofNat t) n) :
    ∃ p c, ids.slot p = (b.localReader ids).slot m.slot ∧
      ids.slot c = (b.localReader ids).slot x.slot ∧ Link log p c n := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := checks.publication
  have header := Publication.header_checked inv
  have ei : (ofNat i).val = i :=
    val_ofNat (i := cell r.cur 99) (by rw [← base.members_length]; exact (List.getElem?_eq_some_iff.mp memAt).1)
  have et : (ofNat t).val = t :=
    val_ofNat (i := cell r.cur 124) (by rw [← base.recs_length]; exact (List.getElem?_eq_some_iff.mp recAt).1)
  obtain ⟨p, plen, former⟩ :=
    entries_published_width b.evaluated inv layout.judgments.arrays layout.judgments.get
      b.logged replay row base (.former (i := ofNat i) (x := m) (by rwa [ei]))
  obtain ⟨c, clen, child⟩ :=
    entries_published_width b.evaluated inv layout.judgments.arrays layout.judgments.get
      b.logged replay row base (.recursor (i := ofNat t) (x := x) (by rwa [et]))
  have pi := (published_opens b.evaluated (b.local_addresses ids) plen former).1
  have ci := (published_opens b.evaluated (b.local_addresses ids) clen child).1
  obtain ⟨root, _, opened, interfaces, bound, sent, payload, parent⟩ := former.opens
  obtain ⟨_, _, opened', _, _, sent', payload', recursor⟩ := child.opens
  have same : Publication.BlockHashes b.events :=
    blockHashes b.evaluated checks.relative layout.judgments replay setup.functional b.logged
  obtain rfl := opened.same b.evaluated same setup.functional opened'
  have interface : checkInterface key = true := by
    have rows := checks.rows
    simp only [Family.Parent.checkInventory, Bool.and_eq_true] at rows
    exact rows.1.1.1
  obtain rfl := interface_unique b.evaluated interface header sent sent'
  obtain rfl := Slot.CtorPositions.absorb_functional setup.functional payload payload'
  obtain ⟨_, _, chain, _⟩ := opened
  exact ⟨p, c, pi.symm, ci.symm, _, _, _, _, ⟨_, _, _, _, _, payload, chain⟩, position, parent,
    recursor⟩

theorem nested_names (inv : NameChecks key) (linked : Linked log ids) :
    RecursorFields (b.nestedBlock ids H r) where
  originalNames := by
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
    refine ⟨?_, rfl⟩
    change ids.name ((b.localReader ids).slot x.slot) = .str (ids.name ((b.localReader ids).slot m.slot)) "rec"
    rw [← f, ← g]
    exact linked p c 0 h
  auxNames := by
    intro i a first at_ firstAt
    simp only [nestedBlock, Header.Tables.publicBlock, List.getElem?_map, List.getElem?_drop,
      Option.map_eq_some_iff] at at_
    obtain ⟨x, recAt, rfl⟩ := at_
    simp only [nestedBlock, Header.Tables.publicBlock, List.head?_eq_getElem?,
      List.getElem?_zipWith_eq_some] at firstAt
    obtain ⟨m, y, memAt, _, rfl⟩ := firstAt
    obtain ⟨_, replay⟩ := setup.replay
    have names := Names.recursorNames b.evaluated inv.publication inv.arrays inv.get inv.chains
      b.logged replay row base inv.heads
    have short := (names.auxiliary memAt recAt).1
    let n : Number := ⟨i + 1, by omega⟩
    have pos : Positions (ofNat H.members.length) (ofNat 0) (ofNat (H.members.length + i)) n := by
      have lt := (List.getElem?_eq_some_iff.mp recAt).1
      rw [base.recs_length] at lt
      refine .inr ⟨?_, rfl, ?_⟩
      · rw [val_ofNat lt, base.members_length, ofNat_val]; simp
      · rw [val_ofNat lt, base.members_length, ofNat_val]; simp [n]
    obtain ⟨p, c, f, g, h⟩ := b.nested_link ids layout setup checks row base memAt recAt pos
    change ids.name ((b.localReader ids).slot x.slot) = .str (ids.name ((b.localReader ids).slot m.slot)) _
    rw [← f, ← g]
    simpa only [suffix, n, Nat.succ_ne_zero, ↓reduceIte] using linked p c n h

end Header
end VLean.K.History.Batch
