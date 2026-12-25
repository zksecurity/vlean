import Proof.K.History.Reuse.Block
import Proof.K.History.Evidence.Nested
import Proof.K.Spans

/-! The slot records of a nested block that a batch checks.

The publication row of each entry reads its slot record at the rank of the
header. This rank is the end of the admission span of the block, which starts
at a positive rank, so it is not zero. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions Core.Families Core.Families.Nested
open Nested Nested.Formation
open Header (ofNat_val val_ofNat)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {H : Header.Tables} {r : Frame} {j : Nat}

/-- The position of an entry in the tables determines its type. -/
private theorem entry_type {role i n kind kind' id id' arity arity' type type' : F}
    (left : Publication.Entry r H role i n kind id arity type)
    (right : Publication.Entry r H role i n kind' id' arity' type') : type = type' := by
  cases left with
  | former at_ =>
    cases right with
    | former at' => rw [at_] at at'; cases at'; rfl
  | ctor at_ ctorAt =>
    cases right with
    | ctor at' ctorAt' => rw [at_] at at'; cases at'; rw [ctorAt] at ctorAt'; cases ctorAt'; rfl
  | recursor at_ =>
    cases right with
    | recursor at' => rw [at_] at at'; cases at'; rfl

/-- The rank of a certified header is not zero. -/
theorem nested_rank_ne (spans : Spans.checkInventory key = true)
    (certified : Publication.Certified b.events r) : cell r.cur 167 ≠ (0 : F) := by
  intro zero
  have bounds := (Spans.staged_bounds b.evaluated spans certified.span).2.1
  rw [zero] at bounds
  exact absurd bounds (Nat.not_lt_zero _)

section Header
variable (layout : Layout key) (setup : Setup params log)
  (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
  (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
include layout setup row base

/-- Every entry of the header tables has a slot record of nonzero rank with
the universe count and the type that the tables give. -/
theorem nested_stored (publication : Publication.checkInventory key = true)
    (spans : Spans.checkInventory key = true) {role i n kind id arity type : F}
    (entry : Publication.Entry r H role i n kind id arity type) :
    Reuse.Stored b ids ((b.localReader ids).slot id) arity.val
      (readExpr (b.localReader ids) b.w.traces type) := by
  have own := b.nested_published ids layout setup row base publication entry
  obtain ⟨kind', arity', type', _, entry', ⟨v, hv, ax, sent⟩, _⟩ := own.entry
  obtain ⟨rfl, rfl, member⟩ := entry_columns entry entry'
  obtain rfl := entry_type entry entry'
  exact ⟨id, kind, arity, type, v, hv, ax, _, _, member, b.nested_rank_ne spans own.certified, sent,
    rfl, rfl, rfl⟩

/-- The slot records of all entries of the block, with the auxiliary recursors. -/
theorem nested_reuse_slots (publication : Publication.checkInventory key = true)
    (spans : Spans.checkInventory key = true) :
    Reuse.Slots b ids (b.nestedBlock ids H r) := by
  have stored := fun {role i n kind id arity type} =>
    b.nested_stored ids layout setup row base publication spans
      (role := role) (i := i) (n := n) (kind := kind) (id := id) (arity := arity) (type := type)
  have store : Judgment.Application.Store key params b.w.publicValues b.w.heights b.w.traces b.events
      (b.localReader ids) :=
    ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, (b.store ids layout setup).agrees⟩
  have large := (Syntax.recursor_arity (H := H) store ids.name (fun _ => false) row).2
  constructor
  · intro e mem
    rcases List.mem_append.mp mem with others | recursor
    · rcases List.mem_append.mp others with former | ctor
      · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp former
        obtain ⟨x, y, memAt, _, _, rfl⟩ :=
          b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
        exact stored (.former memAt)
      · obtain ⟨⟨m, i⟩, listed, inside⟩ := List.mem_flatMap.mp ctor
        obtain ⟨⟨k, n⟩, kth, rfl⟩ := List.mem_map.mp inside
        obtain ⟨x, y, memAt, _, _, rfl⟩ :=
          b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
        have at_ := List.mem_zipIdx_iff_getElem?.mp kth
        simp only [Header.memberOf, List.getElem?_zipWith_eq_some] at at_
        obtain ⟨z, _, ctorAt, _, rfl⟩ := at_
        obtain ⟨count, size, _⟩ := (base.members memAt).row
        have index : (ofNat n).val = n :=
          val_ofNat (i := count) (by rw [size]; exact (List.getElem?_eq_some_iff.mp ctorAt).1)
        exact stored (.ctor (n := ofNat n) memAt (by rwa [index]))
    · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp recursor
      obtain ⟨x, y, _, recAt, _, rfl⟩ :=
        b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
      have own := stored (.recursor recAt)
      rw [large] at own
      exact own
  · intro a mem
    simp only [nestedBlock, Header.Tables.publicBlock, List.mem_map] at mem
    obtain ⟨x, inside, rfl⟩ := mem
    obtain ⟨i, recAt⟩ := List.getElem?_of_mem (List.mem_of_mem_drop inside)
    have index : (ofNat i).val = i :=
      val_ofNat (i := cell r.cur 124) (by
        rw [← base.recs_length]
        exact (List.getElem?_eq_some_iff.mp recAt).1)
    have own := stored (.recursor (i := ofNat i) (x := x) (by rwa [index]))
    rw [large] at own
    exact own

end Header
end VLean.K.History.Batch

#print axioms VLean.K.History.Batch.nested_rank_ne
#print axioms VLean.K.History.Batch.nested_stored
#print axioms VLean.K.History.Batch.nested_reuse_slots
