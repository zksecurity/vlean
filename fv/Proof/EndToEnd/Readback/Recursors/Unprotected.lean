import Proof.EndToEnd.Readback.Recursors.Unprotected.Interface
import Proof.K.History.Installation

/-! A nested block has no constant with a reserved name.

The address of a constant with a reserved name is a pinned address of the
setup. A pinned address that opens to a member of a block has an interface root
whose members all have index zero. A checked nested header has at least one
auxiliary recursor after the recursors of its original members. The interface
root of the block lists this recursor at a positive index, and all constants of
the block are addressed under this root. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions Core.Admission Core.Families Core.Families.Nested
open Nested Nested.Formation
open Header (val_ofNat ofNat_val)
open EndToEnd.Pins (Named Single address_single)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {H : Header.Tables} {r : Frame} {j : Nat}

/-- Every constant of a nested block has an entry in the header tables. -/
theorem nested_entry
    (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
    {c : Constant} (mem : c ∈ (b.nestedBlock ids H r).constants) :
    ∃ role i n kind id arity type, Publication.Entry r H role i n kind id arity type ∧
      c.index = (b.localReader ids).slot id := by
  rcases List.mem_append.mp mem with original | auxiliary
  · obtain ⟨e, hit, rfl⟩ := List.mem_map.mp original
    rcases List.mem_append.mp hit with others | recursor
    · rcases List.mem_append.mp others with former | ctor
      · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp former
        obtain ⟨x, y, memAt, _, _, rfl⟩ :=
          b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
        exact ⟨_, _, _, _, _, _, _, .former memAt, rfl⟩
      · obtain ⟨⟨m, i⟩, listed, inside⟩ := List.mem_flatMap.mp ctor
        obtain ⟨⟨k, n⟩, kth, rfl⟩ := List.mem_map.mp inside
        obtain ⟨x, y, memAt, _, _, rfl⟩ :=
          b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
        obtain ⟨z, ctorAt, index⟩ :=
          b.nested_ctor ids base memAt (List.mem_zipIdx_iff_getElem?.mp kth)
        exact ⟨_, _, _, _, _, _, _, .ctor memAt ctorAt, index⟩
    · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp recursor
      obtain ⟨x, y, _, recAt, _, rfl⟩ :=
        b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
      exact ⟨_, _, _, _, _, _, _, .recursor recAt, rfl⟩
  · obtain ⟨a, hit, rfl⟩ := List.mem_map.mp auxiliary
    simp only [nestedBlock, Header.Tables.publicBlock, List.mem_map] at hit
    obtain ⟨x, inside, rfl⟩ := hit
    obtain ⟨i, recAt⟩ := List.getElem?_of_mem (List.mem_of_mem_drop inside)
    have index : (ofNat i).val = i :=
      val_ofNat (i := cell r.cur 124) (by
        rw [← base.recs_length]
        exact (List.getElem?_eq_some_iff.mp recAt).1)
    exact ⟨_, _, _, _, _, _, _, .recursor (i := ofNat i) (x := x) (by rwa [index]), rfl⟩

section Header
variable (layout : Layout key) (setup : Setup params log)
  (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
  (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
include layout setup row base

include ids in
/-- The first auxiliary recursor follows the recursors of the original members. -/
theorem nested_auxiliary : ∃ i x, H.recs[i.val]? = some x ∧ i ≠ (0 : F) := by
  have store : Judgment.Application.Store key params b.w.publicValues b.w.heights b.w.traces b.events
      (b.localReader ids) :=
    ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, (b.store ids layout setup).agrees⟩
  have facts := Header.header_facts store row
  have inside : (cell r.cur 99).val < H.recs.length := by
    rw [base.recs_length, facts.numRecs]
    exact Nat.lt_add_of_pos_right facts.aux_pos
  refine ⟨cell r.cur 99, _, List.getElem?_eq_getElem inside, fun zero => ?_⟩
  have pos := facts.members_pos
  rw [zero] at pos
  exact Nat.lt_irrefl _ pos

/-- No entry of a nested header has the address of a setup pin. -/
theorem nested_not_single (parents : Family.Parent.ParentChecks key)
    (interfaces : Slot.FamilyIds.Checks key) {role i n kind id arity type : F}
    (entry : Publication.Entry r H role i n kind id arity type) :
    ¬Single log (ids.address ((b.localReader ids).slot id)) := by
  obtain ⟨_, roots, bound, _, _, _, payload, opens⟩ :=
    b.nested_bound_root ids layout setup parents row base
  obtain ⟨t, x, recAt, positive⟩ := b.nested_auxiliary ids layout setup row base
  have auxiliary : Publication.Entry r H 2 t 0 6 x.slot (cell r.cur 102 + cell r.cur 136) x.type :=
    .recursor recAt
  obtain ⟨kind', arity', type', name, entry', ⟨v, hv, ax, sent⟩, _⟩ :=
    (b.nested_published ids layout setup row base parents.publication auxiliary).entry
  obtain ⟨_, _, member⟩ := entry_columns auxiliary entry'
  obtain ⟨_, at_, block, interface, bound', _, _, items, address, root, fold, y, among, coords, _⟩ :=
    Slot.FamilyIds.slot_names b layout setup interfaces sent member
  have own := opens auxiliary
  change Absorb log zero _ (ids.address (ids.slot (Address.read b.w.traces x.slot))) at own
  rw [ids.address_slot] at own
  have same := (blocks_of_absorb setup.good own).symm.trans (blocks_of_absorb setup.good address)
  simp only [List.cons.injEq, and_true, true_and] at same
  obtain ⟨⟨_, index, _⟩, rfl⟩ := same
  rintro (other | ⟨_, _, _, _, _, first, second, zeros⟩)
  · rw [blocks_of_absorb setup.good (opens entry)] at other
    exact other rfl
  · rw [blocks_of_absorb setup.good (opens entry)] at first
    simp only [List.cons.injEq, and_true] at first
    obtain ⟨_, rfl⟩ := first
    rw [blocks_of_absorb setup.good root] at second
    simp only [List.cons.injEq, and_true] at second
    obtain ⟨_, _, rfl⟩ := second
    have zero := zeros y.digest (by
      rw [blocks_of_absorb setup.good fold.chain]
      exact List.mem_map_of_mem among)
    rw [blocks_of_absorb setup.good (fold.opens y among), coords, ← index] at zero
    exact positive zero

/-- No constant of a checked nested block has a reserved name. -/
theorem nested_unprotected (checks : PackageChecks key) (named : Named params ids) :
    ∀ c ∈ (b.nestedBlock ids H r).constants, c.name ∉ Reserved.protectedNames := by
  intro c mem reserved
  obtain ⟨_, _, _, _, id, _, _, entry, index⟩ := b.nested_entry ids base mem
  have name : ids.name (ids.slot (Address.read b.w.traces id)) = c.name :=
    (congrArg ids.name index).symm.trans (public_labels ids.name (fun _ => false) c mem)
  obtain ⟨i, pin⟩ := named.protected.mp (name ▸ reserved)
  obtain ⟨_, replay⟩ := setup.replay
  apply b.nested_not_single ids layout setup row base checks.parents checks.interfaces entry
  change Single log (ids.address (ids.slot (Address.read b.w.traces id)))
  rw [ids.address_slot, pin]
  exact address_single replay setup.good i

end Header
end VLean.K.History.Batch

#print axioms VLean.K.History.Batch.nested_unprotected
