import Proof.K.Nested.Header.Tables
import Proof.K.Nested.View.Rows
import Proof.K.Arrays.Get

/-! The checked data of the table entries.

The columns of the header, member, constructor, recursor and rule rows are
read from the expression, level array, array and slot stores. The facts are
stated for the entries of the recovered tables. The constructor lookup
(bus 86) and the level instantiation (bus 174) remain requests here. -/

set_option autoImplicit false
namespace VLean.K.Nested.Header
open Swirl Expressions
open LevelNorm (Member need natural on eq)
open Judgment.Normal (Active record)
open Judgment.Application (Store)
open Core.Families.Nested.PublicCheck (Syntax)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat} {T : Tables}

/-! ## Arithmetic of the checked differences -/

private theorem lt_of_diff {a b x : F} (hb : b.val < 2 ^ 28) (hx : x.val < 2 ^ 28) (same : b + x + 1 = a) :
    b.val < a.val := by
  have h := congrArg Fin.val same
  rw [Fin.val_add, Fin.val_add] at h
  change ((b.val + x.val) % 2013265921 + 1) % 2013265921 = a.val at h
  omega

private theorem add_val {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) : (x + y).val = x.val + y.val := by
  rw [Fin.val_add]
  omega

private theorem get_index {xs : List VLean.Expr} {i : Nat} {e : VLean.Expr} (h : Core.Get xs i e) :
    xs[i]? = some e := by
  induction h with
  | get_last p x i len =>
    have : i = p.length := by simpa using len.symm
    subst this
    simp
  | get_prev p x tail i before _ ih =>
    have : i < p.length := by simpa using before
    rw [List.getElem?_append_left this]
    exact ih

/-! ## The header row -/

/-- The counts of the header and the sizes of its block and recursor arrays. -/
structure HeaderFacts (d : Decoders) (traces : List (Option Trace)) (r : Frame) : Prop where
  numRecs : (cell r.cur 124).val = (cell r.cur 99).val + (cell r.cur 112).val
  recPrefix : (cell r.cur 176).val = (cell r.cur 121).val + (cell r.cur 124).val + (cell r.cur 127).val
  members_pos : 0 < (cell r.cur 99).val
  aux_pos : 0 < (cell r.cur 112).val
  large : (cell r.cur 102).val = 0 ∨ (cell r.cur 102).val = 1
  block_length : (Arrays.readArray d traces (cell r.cur 56)).length = (cell r.cur 99).val
  recs_length : (Arrays.readArray d traces (cell r.cur 179)).length = (cell r.cur 124).val
  arity_bound : (cell r.cur 136).val < 2 ^ 28

private theorem array_length (store : Store key params pvs heights traces events d)
    {m : Member} (live : Active params events m r) {start : Nat} (mem : record m.selector 5 start 7 ∈ m.reads) :
    (Arrays.readArray d traces (cell r.cur start)).length = (cell r.cur (start+4)).val := by
  have view := Arrays.view (b := .expr) (id := cell r.cur start) (len := cell r.cur (start+4))
    store.batch store.arrays (live.record mem)
  simpa [Arrays.readArray] using view.length

theorem header_facts (store : Store key params pvs heights traces events d)
    (h : Row key params pvs traces events hdr j r) : HeaderFacts d traces r := by
  have live := h.active
  have kB := live.natBound (col := 99) (by decide)
  have aB := live.natBound (col := 112) (by decide)
  have pB := live.natBound (col := 121) (by decide)
  have nB := live.natBound (col := 124) (by decide)
  have rB := live.natBound (col := 127) (by decide)
  have recs := live.column (col := 124) (rhs := c 99 +ₑ c 112) (by decide)
  have pre := live.column (col := 176) (rhs := (c 121 +ₑ c 124) +ₑ c 127) (by decide)
  have blockLen := live.column (col := 60) (rhs := c 99) (by decide)
  have recsLen := live.column (col := 183) (rhs := c 124) (by decide)
  have bit := live.poly (e := c 102 *ₑ (k (-1) +ₑ c 102)) (by decide)
  have memPos := live.bound (s := splitAt 0 (k (-1) +ₑ c 99) 216) (by decide) live.live
  have auxPos := live.bound (s := splitAt 0 (k (-1) +ₑ c 112) 218) (by decide) live.live
  simp only [total, splitAt] at recs pre blockLen recsLen bit memPos auxPos
  have pos : ∀ x : F, (-1 + x).val < 2 ^ 28 → 0 < x.val := by
    intro x small
    have := lt_of_diff (a := x) (b := 0) (x := -1 + x) (by decide) small (by grind)
    omega
  refine ⟨by rw [recs, add_val kB aB], ?_, pos _ memPos, pos _ auxPos, ?_, ?_, ?_,
    live.natBound (col := 136) (by decide)⟩
  · rw [pre, Fin.val_add, add_val pB nB]
    omega
  · rcases (babyBear_mul_eq_zero _ _).mp bit with z | one
    · exact .inl (by rw [z]; rfl)
    · exact .inr (by rw [show cell r.cur 102 = 1 by grind]; rfl)
  · exact (array_length store live (start := 56) (by decide)).trans (congrArg Fin.val blockLen)
  · exact (array_length store live (start := 179) (by decide)).trans (congrArg Fin.val recsLen)

/-! ## The entry rows -/

/-- An entry of the block or recursor array is a constant without levels. -/
private theorem slot_at (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (reader : d.readLevels = Arrays.readLevels traces)
    {m : Member} (live : Active params events m r) {arr i start slot levels : Nat}
    (sent : need m.selector 8 [c arr, c i, c start] ∈ m.reads)
    (read : record m.selector 3 start 9 ∈ m.reads) (levelRead : record m.selector 6 levels 6 ∈ m.reads)
    (tag : eq m.selector (start+1) (k 3) ∈ m.zeros) (target : eq m.selector (start+2) (c slot) ∈ m.zeros)
    (args : eq m.selector (start+3) (c levels) ∈ m.zeros) (nil : on m.selector (c (levels+1)) ∈ m.zeros) :
    (Arrays.readArray d traces (cell r.cur arr))[(cell r.cur i).val]? =
      some (.const (d.slot (cell r.cur slot)) []) := by
  have request := live.request sent
  simp only [List.map_cons, List.map_nil, total] at request
  have at_ := get_index (Arrays.get store.batch store.arrays get request (readExpr d traces))
  rw [View.const_nil store live read levelRead tag target args nil reader] at at_
  exact at_

/-- A unit slot record with this universe count and type, and with the kind
and the rank where they are given. -/
def SlotRead (events : List Event) (slot : F) (kind : Option F) (arity type : F) (rank : Option F) : Prop :=
  ∃ kd a b e q tail, ((7, slot :: kd :: arity :: type :: a :: b :: e :: q :: tail), (1 : F)) ∈ events ∧
    (∀ x, kind = some x → kd = x) ∧ ∀ x, rank = some x → q = x

/-- The slot of a member is an inductive slot (kind 4). -/
structure MemberFacts (events : List Event) (d : Decoders) (traces : List (Option Trace)) (r : Frame)
    (t : Nat) (x : MemData) : Prop where
  former : (Arrays.readArray d traces (cell r.cur 56))[t]? = some (.const (d.slot x.slot) [])
  slot : SlotRead events x.slot (some 4) (cell r.cur 136) x.type none
  instantiated : ((174, [x.type, cell r.cur 189, x.typeR]), (1 : F)) ∈ events

/-- The row behind a member entry, with the entry written in its columns. -/
private theorem member_row (tables : Recovers key params pvs traces events r T) {t : Nat} {x : MemData}
    (at_ : T.members[t]? = some x) : ∃ j' r', Row key params pvs traces events mem j' r' ∧
      cell r'.cur 65 = cell r.cur 56 ∧ cell r'.cur 86 = cell r.cur 80 ∧ cell r'.cur 239 = ofNat t ∧
      cell r'.cur 208 = x.slot ∧ cell r'.cur 142 = x.numIndices ∧
      (cell r'.cur 139).val = x.ctors.length ∧ cell r'.cur 258 = x.type ∧ cell r'.cur 267 = x.typeR := by
  obtain ⟨count, len, m, among, j', r', row, msg⟩ := (tables.members at_).row
  simp only [bus226, List.mem_singleton] at among
  subst among
  simp only [mem, member, MemData.message, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := msg
  exact ⟨j', r', row, h1, h2, h3, h4, h5, h6 ▸ len, h7⟩

private theorem index_lt {α : Type} {l : List α} {i : Nat} {x : α} (at_ : l[i]? = some x) {n : F}
    (len : l.length = n.val) : (ofNat i).val = i :=
  val_ofNat (len ▸ (List.getElem?_eq_some_iff.mp at_).1)

theorem member_facts (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (reader : d.readLevels = Arrays.readLevels traces) (h : Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T) {t : Nat} {x : MemData}
    (at_ : T.members[t]? = some x) : MemberFacts events d traces r t x := by
  obtain ⟨j', r', row, block, first, index, slot, _, _, type, typeR⟩ := member_row tables at_
  have live := row.active
  have scalar := header_read store.batch checked h (live.request (bus := 222)
    (message := [c 65, c 86, c 180, c 163, c 148, c 117, c 114, c 151, c 133, c 157, c 136, c 145, c 154, c 160,
      c 189, c 232, c 111, c 199]) (by decide)) first
  have arrays_ := header_arrays_read store.batch checked h (live.request (bus := 223)
    (message := [c 65, c 86, c 166, c 98, c 251, c 173, c 72, c 105, c 202, c 183, c 79, c 65, c 192, c 126])
    (by decide)) first
  simp only [hdr, hdrArrays, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar arrays_
  have nu : cell r'.cur 163 = cell r.cur 136 := scalar.2.2.2.1
  have shLv : cell r'.cur 202 = cell r.cur 189 := arrays_.2.2.2.2.2.2.2.2.1
  have former := slot_at store get reader live (arr := 65) (i := 239) (start := 276) (slot := 208)
    (levels := 120) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [block, index, slot, index_lt at_ tables.members_length] at former
  have kind := live.column (col := 209) (rhs := k 4) (by decide)
  have arity := live.column (col := 210) (rhs := c 163) (by decide)
  have ty := live.column (col := 211) (rhs := c 258) (by decide)
  simp only [total] at kind arity ty
  have record_ := live.record (bus := 7) (start := 208) (width := 24) (by decide)
  have inst := live.request (bus := 174) (message := [c 258, c 202, c 267]) (by decide)
  simp only [List.map_cons, List.map_nil, total, type, typeR, shLv] at inst
  refine ⟨former, ⟨cell r'.cur 209, cell r'.cur 212, cell r'.cur 213, cell r'.cur 214, cell r'.cur 215,
    L.cols r'.cur 216 16, ?_, fun _ eq => kind.trans (Option.some.inj eq), fun _ eq => (nomatch eq)⟩, inst⟩
  rw [← slot, ← nu, ← arity, ← type, ← ty]
  exact record_

structure CtorFacts (events : List Event) (r : Frame) (x : MemData) (n : Nat) (y : CtorData) : Prop where
  owner : ((86, [y.slot, x.slot, ofNat n]), (1 : F)) ∈ events
  slot : SlotRead events y.slot none (cell r.cur 136) y.type (some (cell r.cur 167))
  instantiated : ((174, [y.type, cell r.cur 189, y.typeR]), (1 : F)) ∈ events

/-- Each constructor belongs to the slot of its member at its index, and its
slot has the rank `q` of the header. -/
theorem ctor_facts (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (h : Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T) {t n : Nat} {x : MemData} {y : CtorData}
    (at_ : T.members[t]? = some x) (ctorAt : x.ctors[n]? = some y) : CtorFacts events r x n y := by
  obtain ⟨m, among, j', r', row, msg⟩ := (tables.members at_).ctors ctorAt
  simp only [bus227, List.mem_singleton] at among
  subst among
  simp only [ctor, member, CtorData.message, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨block, first, index, ordinal, slot, _, type, typeR⟩ := msg
  have live := row.active
  have scalar := header_read batch checked h (live.request (bus := 222)
    (message := [c 56, c 77, c 204, c 187, c 172, c 102, c 99, c 175, c 160, c 181, c 163, c 169, c 178, c 184,
      c 213, c 256, c 93, c 223]) (by decide)) first
  have arrays_ := header_arrays_read batch checked h (live.request (bus := 223)
    (message := [c 56, c 77, c 190, c 80, c 266, c 197, c 63, c 87, c 226, c 207, c 70, c 56, c 216, c 105])
    (by decide)) first
  simp only [hdr, hdrArrays, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar arrays_
  have q : cell r'.cur 204 = cell r.cur 167 := scalar.2.2.1
  have nu : cell r'.cur 187 = cell r.cur 136 := scalar.2.2.2.1
  have shLv : cell r'.cur 226 = cell r.cur 189 := arrays_.2.2.2.2.2.2.2.2.1
  -- The parent slot is the slot of the member entry.
  have parent := live.request (bus := 226)
    (message := [c 56, c 77, c 263, c 118, c 115, c 112, c 142, c 151]) (by decide)
  simp only [List.map_cons, List.map_nil, total, block, first, index] at parent
  obtain ⟨x', at', slot', _⟩ := tables.member_read batch checked h parent
  rw [index_lt at_ tables.members_length, at_] at at'
  cases at'
  have owner := live.request (bus := 86) (message := [c 232, c 118, c 96]) (by decide)
  have inst := live.request (bus := 174) (message := [c 273, c 226, c 282]) (by decide)
  simp only [List.map_cons, List.map_nil, total, type, typeR, shLv, slot, ← slot', ordinal] at owner inst
  have rank := live.column (col := 239) (rhs := c 204) (by decide)
  have arity := live.column (col := 234) (rhs := c 187) (by decide)
  have ty := live.column (col := 235) (rhs := c 273) (by decide)
  simp only [total] at rank arity ty
  refine ⟨owner, ⟨cell r'.cur 233, cell r'.cur 236, cell r'.cur 237, cell r'.cur 238, cell r'.cur 239,
    L.cols r'.cur 240 16, ?_, fun _ eq => (nomatch eq), fun _ eq => (rank.trans q).trans (Option.some.inj eq)⟩, inst⟩
  rw [← slot, ← nu, ← arity, ← type, ← ty]
  exact live.record (bus := 7) (start := 232) (width := 24) (by decide)

structure RecFacts (events : List Event) (d : Decoders) (traces : List (Option Trace)) (r : Frame)
    (T : Tables) (i : Nat) (x : RecData) : Prop where
  constant : (Arrays.readArray d traces (cell r.cur 179))[i]? = some (.const (d.slot x.slot) [])
  slot : SlotRead events x.slot none (cell r.cur 102 + cell r.cur 136) x.type none
  target : x.target.val = min i (cell r.cur 99).val
  cls : x.cls.val < (cell r.cur 115).val
  original : i < (cell r.cur 99).val → ∃ m, T.members[i]? = some m ∧ x.numIndices = m.numIndices ∧
    x.rules.length = m.ctors.length

/-- A recursor before the member count belongs to its member. The others
have the member count as their target. -/
theorem rec_facts (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (reader : d.readLevels = Arrays.readLevels traces) (h : Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T) {i : Nat} {x : RecData}
    (at_ : T.recs[i]? = some x) : RecFacts events d traces r T i x := by
  obtain ⟨count, len, m, among, j', r', row, msg⟩ := (tables.recs at_).row
  have indexVal := index_lt at_ tables.recs_length
  simp only [bus228, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · simp only [recOrig, member, RecData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨block, first, index, slot, numIndices, target, rules, type, cls, _⟩ := msg
    have live := row.active
    have scalar := header_read store.batch checked h (live.request (bus := 222)
      (message := [c 59, c 83, c 219, c 202, c 184, c 114, c 111, c 187, c 172, c 196, c 175, c 181, c 193,
        c 199, c 231, c 274, c 108, c 241]) (by decide)) first
    have arrays_ := header_arrays_read store.batch checked h (live.request (bus := 223)
      (message := [c 59, c 83, c 205, c 95, c 284, c 212, c 66, c 102, c 244, c 225, c 76, c 59, c 234, c 123])
      (by decide)) first
    simp only [hdr, hdrArrays, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar arrays_
    obtain ⟨_, _, _, nu, _, large, size, _, _, _, classes, _⟩ := scalar
    have recs : cell r'.cur 234 = cell r.cur 179 := arrays_.2.2.2.2.2.2.2.2.2.2.2.2.1
    have constant := slot_at store get reader live (arr := 234) (i := 222) (start := 300) (slot := 250)
      (levels := 117) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [recs, index, slot, indexVal] at constant
    have arity := live.column (col := 252) (rhs := c 114 +ₑ c 202) (by decide)
    have ty := live.column (col := 253) (rhs := c 291) (by decide)
    have tgt := live.column (col := 281) (rhs := c 222) (by decide)
    simp only [total] at arity ty tgt
    have clsDiff := live.bound (s := splitAt 4 ((k (-1) +ₑ (c 73 *ₑ k (-1))) +ₑ c 175) 309) (by decide) live.live
    have recDiff := live.bound (s := splitAt 4 ((k (-1) +ₑ c 111) +ₑ (c 222 *ₑ k (-1))) 311) (by decide) live.live
    have clsLt := lt_of_diff (a := cell r'.cur 175) (live.natBound (col := 73) (by decide)) clsDiff
      (by simp only [splitAt, total]; grind)
    have recLt := lt_of_diff (a := cell r'.cur 111) (live.natBound (col := 222) (by decide)) recDiff
      (by simp only [splitAt, total]; grind)
    rw [index, indexVal, size] at recLt
    have parent := live.request (bus := 226)
      (message := [c 59, c 83, c 222, c 130, c 178, c 190, c 154, c 163]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, first, index] at parent
    obtain ⟨m, memAt, _, sameIndices, sameCount, _⟩ := tables.member_read store.batch checked h parent
    rw [indexVal] at memAt
    refine ⟨constant, ⟨cell r'.cur 251, cell r'.cur 254, cell r'.cur 255, cell r'.cur 256, cell r'.cur 257,
      L.cols r'.cur 258 16, ?_, fun _ eq => (nomatch eq), fun _ eq => (nomatch eq)⟩, ?_, ?_, fun _ =>
        ⟨m, memAt, numIndices.symm.trans sameIndices.symm, ?_⟩⟩
    · rw [← slot, ← nu, ← large, ← arity, ← type, ← ty]
      exact live.record (bus := 7) (start := 250) (width := 24) (by decide)
    · rw [← target, tgt, index, indexVal]
      omega
    · rw [← cls, ← classes]
      exact clsLt
    · rw [sameCount, ← len, rules]
  · simp only [recAux, member, RecData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨block, first, index, slot, numIndices, target, rules, type, cls, _⟩ := msg
    have live := row.active
    have scalar := header_read store.batch checked h (live.request (bus := 222)
      (message := [c 59, c 83, c 177, c 160, c 142, c 114, c 111, c 145, c 130, c 154, c 133, c 139, c 151,
        c 157, c 189, c 232, c 108, c 199]) (by decide)) first
    have arrays_ := header_arrays_read store.batch checked h (live.request (bus := 223)
      (message := [c 59, c 83, c 163, c 95, c 242, c 170, c 66, c 102, c 202, c 183, c 76, c 59, c 192, c 123])
      (by decide)) first
    simp only [hdr, hdrArrays, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar arrays_
    obtain ⟨_, _, _, nu, _, large, size, _, _, _, classes, _⟩ := scalar
    have recs : cell r'.cur 192 = cell r.cur 179 := arrays_.2.2.2.2.2.2.2.2.2.2.2.2.1
    have constant := slot_at store get reader live (arr := 192) (i := 180) (start := 258) (slot := 208)
      (levels := 117) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [recs, index, slot, indexVal] at constant
    have arity := live.column (col := 210) (rhs := c 114 +ₑ c 160) (by decide)
    have ty := live.column (col := 211) (rhs := c 249) (by decide)
    have tgt := live.column (col := 239) (rhs := c 111) (by decide)
    simp only [total] at arity ty tgt
    have clsDiff := live.bound (s := splitAt 5 ((k (-1) +ₑ (c 73 *ₑ k (-1))) +ₑ c 133) 267) (by decide) live.live
    have recDiff := live.bound (s := splitAt 5 ((c 111 *ₑ k (-1)) +ₑ c 180) 269) (by decide) live.live
    have clsLt := lt_of_diff (a := cell r'.cur 133) (live.natBound (col := 73) (by decide)) clsDiff
      (by simp only [splitAt, total]; grind)
    have recLe := le28 (right := cell r'.cur 180) (live.natBound (col := 111) (by decide)) recDiff
      (by simp only [splitAt, total]; grind)
    rw [index, indexVal, size] at recLe
    refine ⟨constant, ⟨cell r'.cur 209, cell r'.cur 212, cell r'.cur 213, cell r'.cur 214, cell r'.cur 215,
      L.cols r'.cur 216 16, ?_, fun _ eq => (nomatch eq), fun _ eq => (nomatch eq)⟩, ?_, ?_,
        fun lt => absurd lt (by omega)⟩
    · rw [← slot, ← nu, ← large, ← arity, ← type, ← ty]
      exact live.record (bus := 7) (start := 208) (width := 24) (by decide)
    · rw [← target, tgt, size]
      omega
    · rw [← cls, ← classes]
      exact clsLt

structure RuleFacts (d : Decoders) (traces : List (Option Trace)) (r : Frame) (T : Tables)
    (i n : Nat) (y : RuleData) : Prop where
  closed : Syntax ((cell r.cur 102).val + (cell r.cur 136).val) (readExpr d traces y.rhs)
  original : i < (cell r.cur 99).val → ∃ m z, T.members[i]? = some m ∧ m.ctors[n]? = some z ∧
    y.ctor = z.slot ∧ y.numFields = z.numFields

/-- Every rule has a closed right-hand side over the universes of the
recursor. A rule of an original recursor names its constructor. -/
theorem rule_facts (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (h : Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T) {i n : Nat} {x : RecData} {y : RuleData}
    (at_ : T.recs[i]? = some x) (ruleAt : x.rules[n]? = some y) : RuleFacts d traces r T i n y := by
  obtain ⟨count, len, _⟩ := (tables.recs at_).row
  have indexVal := index_lt at_ tables.recs_length
  have ordinalVal := index_lt ruleAt len.symm
  have arityVal : (cell r.cur 102 + cell r.cur 136).val = (cell r.cur 102).val + (cell r.cur 136).val :=
    add_val (h.active.natBound (col := 102) (by decide)) (h.active.natBound (col := 136) (by decide))
  obtain ⟨m, among, j', r', row, msg⟩ := (tables.recs at_).rules ruleAt
  simp only [bus229, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · simp only [ruleOrig, member, RuleData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨block, first, index, ordinal, ctorEq, nf, rhs, _⟩ := msg
    have live := row.active
    have scalar := header_read store.batch checked h (live.request (bus := 222)
      (message := [c 56, c 105, c 159, c 156, c 141, c 126, c 123, c 144, c 129, c 150, c 132, c 138, c 147,
        c 153, c 165, c 180, c 117, c 168]) (by decide)) first
    simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
    obtain ⟨_, _, _, nu, _, large, _⟩ := scalar
    have closed := View.syntax_of_live store live (start := 171) (lo := 187) (arity := c 126 +ₑ c 156)
      (diff := (c 126 +ₑ c 156) +ₑ (c 178 *ₑ k (-1))) (by decide) (by decide) (by decide) (by decide)
      (by simp only [total]; grind)
    simp only [total, nu, large, rhs, arityVal] at closed
    have parent := live.request (bus := 227)
      (message := [c 56, c 105, c 162, c 120, c 63, c 135, c 87, c 96]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, first, index, ordinal] at parent
    obtain ⟨m, z, memAt, ctorAt, slot, fields, _⟩ := tables.ctor_read store.batch checked h parent
    rw [indexVal] at memAt
    rw [ordinalVal] at ctorAt
    exact ⟨closed, fun _ => ⟨m, z, memAt, ctorAt, ctorEq.symm.trans slot.symm, nf.symm.trans fields.symm⟩⟩
  · simp only [ruleAux, member, RuleData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨_, first, index, _, _, _, rhs, _⟩ := msg
    have live := row.active
    have scalar := header_read store.batch checked h (live.request (bus := 222)
      (message := [c 56, c 87, c 141, c 138, c 123, c 108, c 105, c 126, c 111, c 132, c 114, c 120, c 129,
        c 135, c 147, c 162, c 99, c 150]) (by decide)) first
    simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
    obtain ⟨_, _, _, nu, _, large, size, _⟩ := scalar
    have closed := View.syntax_of_live store live (start := 153) (lo := 169) (arity := c 108 +ₑ c 138)
      (diff := (c 108 +ₑ c 138) +ₑ (c 160 *ₑ k (-1))) (by decide) (by decide) (by decide) (by decide)
      (by simp only [total]; grind)
    simp only [total, nu, large, rhs, arityVal] at closed
    have recDiff := live.bound (s := splitAt 7 ((c 105 *ₑ k (-1)) +ₑ c 144) 171) (by decide) live.live
    have recLe := le28 (right := cell r'.cur 144) (live.natBound (col := 105) (by decide)) recDiff
      (by simp only [splitAt, total]; grind)
    rw [index, indexVal, size] at recLe
    exact ⟨closed, fun lt => absurd lt (by omega)⟩

end VLean.K.Nested.Header
