import Proof.K.Family.Seal.Conditions
import Proof.K.Arrays.Get
import Proof.K.Judgment.Normal.Premises

/-! The recovered rows and the arrays of the block.

Each member row reads its entries of the arrays `block`, `rec_entries` and
`motives` at its index, and each constructor row reads its entries of
`ctors`, `rhses` and `minors`. With one row for each index the arrays are
exactly the lists of these entries, in the order of the rows. -/

set_option autoImplicit false
namespace VLean.K.Family.Seal
open Swirl Expressions
open LevelNorm (Member on eq need)
open Judgment.Normal (Active record const_read)
open Judgment.Application (Store)
open Arrays (Kind Indexed)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}

/-! ## Lists -/

theorem indexed_at {xs : List F} {i : Nat} {x : F} (h : Indexed xs i x) : xs[i]? = some x := by
  induction h with
  | last p x i len =>
    have : i = p.length := by simpa using len.symm
    subst this
    simp
  | prev p x tail i before _ ih =>
    have : i < p.length := by simpa using before
    rwa [List.getElem?_append_left this]

/-- A list is determined by its length and its entries. -/
theorem eq_map {α β : Type} {xs : List β} {ys : List α} {f : α → β} (length : xs.length = ys.length)
    (at_ : ∀ (i : Nat) y, ys[i]? = some y → xs[i]? = some (f y)) : xs = ys.map f := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  cases h : ys[i]? with
  | none => simpa [length] using h
  | some y => exact at_ i y h

/-- A list whose blocks have the given lengths and entries is their concatenation. -/
theorem eq_flatten {α : Type} {xs : List α} {ls : List (List α)} (length : xs.length = (ls.map List.length).sum)
    (at_ : ∀ (i j : Nat) l x, ls[i]? = some l → l[j]? = some x →
      xs[((ls.take i).map List.length).sum + j]? = some x) : xs = ls.flatten := by
  induction ls generalizing xs with
  | nil => simpa using length
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons] at length
    have front : xs.take l.length = l := by
      rw [eq_map (xs := xs.take l.length) (ys := l) (f := id) (by simp; omega) ?_, List.map_id]
      intro j x h
      have lt := (List.getElem?_eq_some_iff.mp h).1
      rw [List.getElem?_take_of_lt lt]
      simpa using at_ 0 j l x (by simp) h
    have back : xs.drop l.length = ls.flatten := by
      refine ih (by rw [List.length_drop]; omega) fun i j l' x h h' => ?_
      have := at_ (i+1) j l' x (by simpa using h) h'
      rw [List.getElem?_drop]
      simpa [Nat.add_assoc] using this
    rw [List.flatten_cons, ← back, ← front, List.length_take]
    simp only [List.take_append_drop, Nat.min_eq_left (show l.length ≤ xs.length by omega)]

/-! ## Array reads -/

/-- The identifiers that an expression array holds. -/
noncomputable abbrev ids (traces : List (Option Trace)) (id : F) : List F := Kind.expr.read traces id

theorem ids_length (store : Store key params pvs heights traces events d) {m : Member} {r : Frame}
    (live : Active params events m r) {start : Nat} (mem : record m.selector 5 start 7 ∈ m.reads) :
    (ids traces (cell r.cur start)).length = (cell r.cur (start + 4)).val :=
  (Arrays.view (b := .expr) (id := cell r.cur start) (len := cell r.cur (start + 4)) store.batch store.arrays
    (live.record mem)).length

theorem ids_at (store : Store key params pvs heights traces events d) (get : Arrays.checkGet key = true)
    {m : Member} {r : Frame} (live : Active params events m r) {arr x : Nat} {i : Swirl.Expr}
    (mem : need m.selector 8 [c arr, i, c x] ∈ m.reads) :
    (ids traces (cell r.cur arr))[(total params r i).val]? = some (cell r.cur x) :=
  indexed_at (Arrays.indexed (b := .expr) store.batch store.arrays get (live.request mem))

/-- An expression that is a constant without universe levels. -/
private theorem bare (store : Store key params pvs heights traces events d)
    (levels : d.readLevels = Arrays.readLevels traces) {m : Member} {r : Frame} (live : Active params events m r)
    {start slot us : Nat} (read : record m.selector 3 start 9 ∈ m.reads)
    (tag : eq m.selector (start+1) (k 3) ∈ m.zeros) (target : eq m.selector (start+2) (c slot) ∈ m.zeros)
    (array : need m.selector 6 [c (start+3), c us, c (us+1), c (us+2), c (us+3), c (us+4)] ∈ m.reads)
    (nil : on m.selector (c (us+3)) ∈ m.zeros) :
    readExpr d traces (cell r.cur start) = .const (d.slot (cell r.cur slot)) [] := by
  have constant := const_read store (live.expr read) (live.column tag)
  have empty : d.readLevels (cell r.cur (start+3)) = [] := by
    have view := Arrays.view (b := .level) (id := cell r.cur (start+3)) (len := cell r.cur (us+3))
      store.batch store.arrays (live.request array)
    have zero := live.poly nil
    simp only [total] at zero
    rw [levels, ← List.length_eq_zero_iff]
    simpa [Arrays.readLevels, zero] using view.length
  rw [live.column target, empty] at constant
  exact constant

/-! ## The entries of a member -/

/-- The entries that a member row reads at its index: `c 29` is the
inductive type, `c 233` the recursor and `c 166` the motive. -/
structure MemberReads (d : Decoders) (traces : List (Option Trace)) (r : Frame) : Prop where
  former_at : (ids traces (cell r.cur 22))[(cell r.cur 89).val]? = some (cell r.cur 101)
  recursor_at : (ids traces (cell r.cur 296))[(cell r.cur 89).val]? = some (cell r.cur 303)
  motive_at : (ids traces (cell r.cur 202))[(cell r.cur 89).val]? = some (cell r.cur 166)
  former : readExpr d traces (cell r.cur 101) = .const (d.slot (cell r.cur 29)) []
  recursor : readExpr d traces (cell r.cur 303) = .const (d.slot (cell r.cur 233)) []
  ctors_length : (ids traces (cell r.cur 62)).length = count r
  rhses_length : (ids traces (cell r.cur 334)).length = count r

theorem member_reads (store : Store key params pvs heights traces events d) (get : Arrays.checkGet key = true)
    (levels : d.readLevels = Arrays.readLevels traces) {j : Nat} {r : Frame}
    (row : Row key params pvs traces events member j r) : MemberReads d traces r := by
  have live := row.active
  refine ⟨ids_at store get live (i := c 89) (by decide), ids_at store get live (i := c 89) (by decide),
    ids_at store get live (i := c 89) (by decide), bare store levels live (us := 377) (by decide) (by decide)
    (by decide) (by decide) (by decide), bare store levels live (us := 382) (by decide) (by decide) (by decide)
    (by decide) (by decide), ids_length store live (by decide), ?_⟩
  have same := live.column (col := 66) (rhs := c 338) (by decide)
  simp only [total] at same
  rw [ids_length store live (by decide), count, same]

/-! ## The entries of a constructor -/

/-- The entries that a constructor row reads at its index: `c 166` is the
constructor, `c 368` its computation rule and `c 209` its minor premise. -/
structure CtorReads (d : Decoders) (traces : List (Option Trace)) (r : Frame) : Prop where
  ctor_at : (ids traces (cell r.cur 96))[(cell r.cur 163).val]? = some (cell r.cur 87)
  rhs_at : (ids traces (cell r.cur 402))[(cell r.cur 163).val]? = some (cell r.cur 368)
  minor_at : (ids traces (cell r.cur 243))[(cell r.cur 269).val + (cell r.cur 163).val]? = some (cell r.cur 209)
  ctor : readExpr d traces (cell r.cur 87) = .const (d.slot (cell r.cur 166)) []

theorem ctor_reads (store : Store key params pvs heights traces events d) (get : Arrays.checkGet key = true)
    (levels : d.readLevels = Arrays.readLevels traces) {j : Nat} {r : Frame}
    (row : Row key params pvs traces events ctor j r) : CtorReads d traces r := by
  have live := row.active
  refine ⟨ids_at store get live (i := c 163) (by decide), ids_at store get live (i := c 163) (by decide), ?_,
    bare store levels live (us := 439) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have at_ := ids_at (d := d) store get live (arr := 243) (x := 209) (i := c 163 +ₑ c 269) (by decide)
  have b1 := live.natBound (col := 163) (by decide)
  have b2 := live.natBound (col := 269) (by decide)
  simp only [total] at at_
  rwa [Fin.val_add, Nat.mod_eq_of_lt (by omega), Nat.add_comm] at at_

/-- Two constructor rows that read one entry admit the same slot. -/
theorem slot_of_entry (batch : Batch key params pvs heights traces events) {j j' : Nat} {r r' : Frame}
    (h : Row key params pvs traces events ctor j r) (h' : Row key params pvs traces events ctor j' r')
    (same : cell r.cur 87 = cell r'.cur 87) : cell r.cur 166 = cell r'.cur 166 := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  have left := h.active.expr (start := 87) (by decide)
  have right := h'.active.expr (start := 87) (by decide)
  have fields := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext (by decide : 3 ∈ _)
    left.fields (same ▸ right.fields)
  have at_ := h.active.column (col := 89) (rhs := c 166) (by decide)
  have at' := h'.active.column (col := 89) (rhs := c 166) (by decide)
  simp only [List.cons.injEq, total] at fields at_ at'
  exact at_.symm.trans (fields.2.1.trans at')

end VLean.K.Family.Seal
