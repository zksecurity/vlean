import Proof.K.Nested.Publication.Address

/-! Slot records of the table entries. A slot index has one record, so the
record that a publication row reads is the record that the header read. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions ExportCore
open LevelNorm (on eq need natural)
open Judgment.Normal (Active record)
open Header (Row hdr mem hdrArrays member scalars Recovers Tables MemData CtorData RecData SlotRead header_read
  ofNat_val val_ofNat bus226 bus228 recOrig recAux)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {j : Nat} {T : Tables}

theorem record_agree (batch : Batch key params pvs heights traces events) {bus : Nat} {id : F} {xs ys : List F}
    (kind : bus ∈ Stores.storeBuses) (left : ((bus, id :: xs), (1 : F)) ∈ events)
    (right : ((bus, id :: ys), (1 : F)) ∈ events) : xs = ys := by
  obtain ⟨_, balance, onlyBus⟩ := batch.balance
  exact Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance onlyBus kind left right

/-- The unit record of a slot: kind, universe count, type, rank, name and address. -/
def SlotAt (events : List Event) (slot kind arity type rank : F) (name address : Digest) : Prop :=
  ∃ value hasValue axioms : F, ((7, slot :: kind :: arity :: type :: value :: hasValue :: axioms :: rank ::
    (name ++ address)), (1 : F)) ∈ events

theorem slot_cols (r : Frame) (start : Nat) : L.cols r.cur start 24 =
    cell r.cur start :: cell r.cur (start + 1) :: cell r.cur (start + 2) :: cell r.cur (start + 3) ::
      cell r.cur (start + 4) :: cell r.cur (start + 5) :: cell r.cur (start + 6) :: cell r.cur (start + 7) ::
      (rowDigest r (start + 8) ++ rowDigest r (start + 16)) := by
  rfl

theorem slot_at {m : LevelNorm.Member} (live : Active params events m r) {start : Nat}
    (mem : record m.selector 7 start 24 ∈ m.reads) :
    SlotAt events (cell r.cur start) (cell r.cur (start + 1)) (cell r.cur (start + 2)) (cell r.cur (start + 3))
      (cell r.cur (start + 7)) (rowDigest r (start + 8)) (rowDigest r (start + 16)) :=
  ⟨_, _, _, slot_cols r start ▸ live.record mem⟩

/-- A slot record and a header read of the same slot have the same type, and
the same kind, universe count and rank where the header read gives them. -/
theorem SlotAt.agrees (batch : Batch key params pvs heights traces events)
    {slot kind arity type rank arity' type' : F} {kind' rank' : Option F} {name address : Digest}
    (h : SlotAt events slot kind arity type rank name address)
    (read : SlotRead events slot kind' arity' type' rank') :
    type = type' ∧ arity = arity' ∧ (∀ x, kind' = some x → kind = x) ∧ ∀ x, rank' = some x → rank = x := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨kd, a, b, e, q, tail, read, kindEq, rankEq⟩ := read
  have same := record_agree batch (by decide) h read
  simp only [List.cons.injEq] at same
  obtain ⟨rfl, rfl, rfl, _, _, _, rfl, _⟩ := same
  exact ⟨rfl, rfl, kindEq, rankEq⟩

private theorem index_lt {α : Type} {l : List α} {i : Nat} {x : α} (at_ : l[i]? = some x) {n : F}
    (len : l.length = n.val) : (ofNat i).val = i :=
  val_ofNat (len ▸ (List.getElem?_eq_some_iff.mp at_).1)

/-- The entry of the block array at a member's index is the constant of its
slot, and this slot is inductive (kind 4). -/
theorem member_slot (batch : Batch key params pvs heights traces events)
    (checked : Header.checkInventory key = true) (h : Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T) {t : Nat} {x : MemData} (at_ : T.members[t]? = some x) :
    (∃ entry rest, ((8, [cell r.cur 56, ofNat t, entry]), (1 : F)) ∈ events ∧
      ((3, entry :: 3 :: x.slot :: rest), (1 : F)) ∈ events) ∧
    SlotRead events x.slot (some 4) (cell r.cur 136) x.type none := by
  obtain ⟨count, len, m, among, j', r', row, msg⟩ := (tables.members at_).row
  simp only [bus226, List.mem_singleton] at among
  subst among
  simp only [mem, member, MemData.message, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨block, first, index, slot, _, _, type, _⟩ := msg
  have live := row.active
  have scalar := header_read batch checked h (live.request (bus := 222)
    (message := [c 65, c 86, c 180, c 163, c 148, c 117, c 114, c 151, c 133, c 157, c 136, c 145, c 154, c 160,
      c 189, c 232, c 111, c 199]) (by decide)) first
  simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
  have nu : cell r'.cur 163 = cell r.cur 136 := scalar.2.2.2.1
  have entry := live.request (bus := 8) (message := [c 65, c 239, c 276]) (by decide)
  have const := live.record (bus := 3) (start := 276) (width := 9) (by decide)
  have tag := live.column (col := 277) (rhs := k 3) (by decide)
  have target := live.column (col := 278) (rhs := c 208) (by decide)
  have kind := live.column (col := 209) (rhs := k 4) (by decide)
  have arity := live.column (col := 210) (rhs := c 163) (by decide)
  have ty := live.column (col := 211) (rhs := c 258) (by decide)
  simp only [List.map_cons, List.map_nil, total, block, index] at entry
  simp only [total] at tag target kind arity ty
  change ((3, cell r'.cur 276 :: cell r'.cur 277 :: cell r'.cur 278 :: L.cols r'.cur 279 6), (1 : F)) ∈ events at const
  rw [tag, target, slot] at const
  refine ⟨⟨_, _, entry, const⟩, cell r'.cur 209, cell r'.cur 212, cell r'.cur 213, cell r'.cur 214,
    cell r'.cur 215, L.cols r'.cur 216 16, ?_, fun _ eq => kind.trans (Option.some.inj eq), fun _ eq => (nomatch eq)⟩
  rw [← slot, ← nu, ← arity, ← type, ← ty]
  exact live.record (bus := 7) (start := 208) (width := 24) (by decide)

/-- The slot of a recursor entry. -/
theorem recursor_slot (batch : Batch key params pvs heights traces events)
    (checked : Header.checkInventory key = true) (h : Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T) {i : Nat} {x : RecData} (at_ : T.recs[i]? = some x) :
    SlotRead events x.slot none (cell r.cur 102 + cell r.cur 136) x.type none := by
  obtain ⟨count, len, m, among, j', r', row, msg⟩ := (tables.recs at_).row
  simp only [bus228, List.mem_cons, List.not_mem_nil, or_false] at among
  have live := row.active
  rcases among with rfl | rfl
  · simp only [recOrig, member, RecData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨_, first, _, slot, _, _, _, type, _⟩ := msg
    have scalar := header_read batch checked h (live.request (bus := 222)
      (message := [c 59, c 83, c 219, c 202, c 184, c 114, c 111, c 187, c 172, c 196, c 175, c 181, c 193,
        c 199, c 231, c 274, c 108, c 241]) (by decide)) first
    simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
    obtain ⟨_, _, _, nu, _, large, _⟩ := scalar
    have arity := live.column (col := 252) (rhs := c 114 +ₑ c 202) (by decide)
    have ty := live.column (col := 253) (rhs := c 291) (by decide)
    simp only [total] at arity ty
    refine ⟨cell r'.cur 251, cell r'.cur 254, cell r'.cur 255, cell r'.cur 256, cell r'.cur 257,
      L.cols r'.cur 258 16, ?_, fun _ eq => (nomatch eq), fun _ eq => (nomatch eq)⟩
    rw [← slot, ← nu, ← large, ← arity, ← type, ← ty]
    exact live.record (bus := 7) (start := 250) (width := 24) (by decide)
  · simp only [recAux, member, RecData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨_, first, _, slot, _, _, _, type, _⟩ := msg
    have scalar := header_read batch checked h (live.request (bus := 222)
      (message := [c 59, c 83, c 177, c 160, c 142, c 114, c 111, c 145, c 130, c 154, c 133, c 139, c 151,
        c 157, c 189, c 232, c 108, c 199]) (by decide)) first
    simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
    obtain ⟨_, _, _, nu, _, large, _⟩ := scalar
    have arity := live.column (col := 210) (rhs := c 114 +ₑ c 160) (by decide)
    have ty := live.column (col := 211) (rhs := c 249) (by decide)
    simp only [total] at arity ty
    refine ⟨cell r'.cur 209, cell r'.cur 212, cell r'.cur 213, cell r'.cur 214, cell r'.cur 215,
      L.cols r'.cur 216 16, ?_, fun _ eq => (nomatch eq), fun _ eq => (nomatch eq)⟩
    rw [← slot, ← nu, ← large, ← arity, ← type, ← ty]
    exact live.record (bus := 7) (start := 208) (width := 24) (by decide)

/-- An array has one entry at an index. -/
theorem entry_unique (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (get : Arrays.checkGet key = true) {arr i x y : F}
    (left : ((8, [arr, i, x]), (1 : F)) ∈ events) (right : ((8, [arr, i, y]), (1 : F)) ∈ events) : x = y := by
  have at_ : ∀ {xs : List F} {i : Nat} {x : F}, Arrays.Indexed xs i x → xs[i]? = some x := by
    intro xs i x h
    induction h with
    | last p x i len => simp only [List.length_append, List.length_singleton] at len; simp [show i = p.length by omega]
    | prev p x tail i before _ ih =>
      simp only [List.length_append, List.length_singleton] at before
      rwa [List.getElem?_append_left (by omega)]
  exact Option.some.inj ((at_ (Arrays.indexed (b := .expr) batch arrays get left)).symm.trans
    (at_ (Arrays.indexed (b := .expr) batch arrays get right)))

end VLean.K.Nested.Publication
