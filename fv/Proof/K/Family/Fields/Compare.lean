import Proof.K.Family.Fields.Inventory
import Proof.K.LevelNorm
import Proof.K.LevelMax
import Proof.K.Judgment.Stuck.Premises

/-! Universe comparison requests (LvlLeq, bus 22) of a checked batch.

Each member of AIR 230 applies the rule of `Core.Leq` with its name. Its
normal forms and offsets are read from the checked level buses, and its
comparison premises have smaller ranks. A request can also be answered by an
import of AIR 44, whose rank is zero: that provider reads a fact exported by
an earlier batch, and `Fields/Import.lean` interprets it. -/

set_option autoImplicit false
namespace VLean.K.Family.Fields
open Swirl Core Expressions
open LevelNorm (Member Shape on eq need natural notKind)
open Judgment.Normal (Active record provider_of_request)
open Judgment.Stuck (child smaller)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The facts of the level buses that the comparison rules read. -/
structure LevelReads (traces : List (Option Trace)) (events : List Event) : Prop where
  shape : ∀ {a : Array F} {start : Nat}, ((4, L.cols a start 7), (1 : F)) ∈ events →
    Shape (Levels.read traces) (cell a start) (cell a (start + 1)) (cell a (start + 2))
      (cell a (start + 3))
  norm : ∀ {u n : F}, ((142, [u, n]), (1 : F)) ∈ events →
    LNorm (Levels.read traces u) (Levels.read traces n)
  offset : ∀ {l b n : F}, ((112, [l, b, n]), (1 : F)) ∈ events →
    LOffset (Levels.read traces l) (Levels.read traces b) n.val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame} {m : Member}

/-- The checked level buses supply all three. -/
theorem levelReads_of_batch (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true) (norm : LevelNorm.checkInventory key = true)
    (levelMax : LevelMax.checkInventory key = true) : LevelReads traces events := by
  simp only [LevelMax.checkInventory, Bool.and_eq_true] at levelMax
  obtain ⟨⟨⟨offset, order⟩, max⟩, imax⟩ := levelMax
  exact {
    shape := LevelNorm.shape_of_record batch levels
    norm := LevelNorm.levelNorms batch levels arrays get norm
      (LevelMax.max_of_request batch levels offset order max)
      (LevelMax.imax_of_request batch levels offset order max imax)
    offset := LevelNorm.Checked.offsets ⟨batch, levels, arrays, get, norm⟩ }

/-- A comparison that an import row of this batch provides at rank zero. -/
def ImportRow (params : Array F) (events : List Event) (u v ku kv : F) : Prop :=
  ∃ r, Active params events imported r ∧
    cell r.cur 2 = u ∧ cell r.cur 4 = ku ∧ cell r.cur 3 = v ∧ cell r.cur 5 = kv

/-- What the proof needs of imports: at zero offsets the imported fact is a
comparison of the levels that this batch reads. -/
def ImportedLeq (params : Array F) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {u v : F}, ImportRow params events u v 0 0 → Leq (Levels.read traces u) (Levels.read traces v)

theorem kind_ne (h : Active params events m r) {kind ind : Nat} {tag : F}
    (mem : ∀ e ∈ notKind m.selector kind tag ind, e ∈ m.zeros) : cell r.cur kind ≠ tag := by
  have inverse := h.poly (e := .sub (.mul (.add (k (-tag)) (c kind)) (c (ind + 1)))
    (.add (k 1) (.mul (c ind) (k (-1))))) (mem _ (by simp [notKind]))
  have indicator := h.poly (e := c ind) (mem _ (by simp [notKind]))
  simp only [total] at inverse indicator
  intro same
  rw [same, indicator] at inverse
  exact absurd (show (1 : F) = 0 by grind) (by decide)

theorem node (h : Active params events m r) (reads : LevelReads traces events) {start : Nat}
    (mem : record m.selector 4 start 7 ∈ m.reads) :
    Shape (Levels.read traces) (cell r.cur start) (cell r.cur (start + 1))
      (cell r.cur (start + 2)) (cell r.cur (start + 3)) :=
  reads.shape (h.record mem)

theorem not_imax {read : F → Level} {id kind x y : F} (s : Shape read id kind x y)
    (tag : kind ≠ 4) : nonIMax (read id) := by
  intro a b level
  cases s with
  | imax t _ => exact tag t
  | zero _ eq | param _ eq | succ _ eq | max _ eq => rw [eq] at level; cases level

theorem le_of_difference {a b : F} (small : b.val < 2 ^ 28)
    (diff : (a + b * -1).val < 2 ^ 28) : b.val ≤ a.val := by
  have eq : b + (a + b * -1) = a := by grind
  have vals := congrArg Fin.val eq
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)] at vals
  omega

/-- The rank of a comparison request is bounded by its provider, which is a
rule with a range-checked rank or an import at rank zero. -/
theorem comparison_bound (batch : Batch key params pvs heights traces events)
    (checked : checkComparisons key = true) {u ku v kv rank : F}
    (sent : ((22, [u, ku, v, kv, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request batch checked (by decide : 22 ≠ 2) sent
  rcases List.mem_cons.mp among with rfl | listed
  · have last := congrArg (fun l => l[4]?) payload
    simp only [imported, List.map_cons, total, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at last
    rw [← last]
    decide
  · simp only [comparisons, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have last := congrArg (fun l => l[4]?) payload
      simp only [geqEq, geqZero, geqRight, geqMaxLeft, geqIMaxLeft, geqOffset, geqSucc,
        comparison, List.map_cons, total, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at last
      rw [← last]
      exact live.natBound (by decide)

/-- A local rule compares at zero offsets. A nonzero offset comes from an import. -/
theorem comparison_offsets (batch : Batch key params pvs heights traces events)
    (checked : checkComparisons key = true) {u ku v kv rank : F} (positive : rank ≠ 0)
    (sent : ((22, [u, ku, v, kv, rank]), (1 : F)) ∈ events) : ku = 0 ∧ kv = 0 := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request batch checked (by decide : 22 ≠ 2) sent
  rcases List.mem_cons.mp among with rfl | listed
  · have last := congrArg (fun l => l[4]?) payload
    simp only [imported, List.map_cons, total, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at last
    exact absurd last.symm positive
  · simp only [comparisons, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change [_, (0 : F), _, (0 : F), _] = _ at payload
      simp only [List.cons.injEq, and_true] at payload
      exact ⟨payload.2.1.symm, payload.2.2.2.1.symm⟩

/-- Every unit comparison request at zero offsets is a derivation of `Leq`,
given the comparisons that import rows provide. -/
theorem leq_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkComparisons key = true) (reads : LevelReads traces events)
    (imports : ImportedLeq params traces events) {u v rank : F}
    (sent : ((22, [u, 0, v, 0, rank]), (1 : F)) ∈ events) :
    Leq (Levels.read traces u) (Levels.read traces v) := by
  induction size : rank.val using Nat.strong_induction_on generalizing u v rank with
  | ind _ ih =>
    subst size
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request batch checked (by decide : 22 ≠ 2) sent
    have premise {m : Member} {r : Frame} (live : Active params events m r)
        {u v own parent : Nat} (same : cell r.cur parent = rank)
        (mem : leq m.selector u v own ∈ m.reads) (natural : natural m.selector parent ∈ m.splits)
        (split : child (c m.selector) parent own ∈ m.splits) :
        Leq (Levels.read traces (cell r.cur u)) (Levels.read traces (cell r.cur v)) := by
      have asked := live.request (bus := 22) (message := [c u, k 0, c v, k 0, c own]) mem
      exact ih _ (same ▸ smaller live natural split live.live
        (comparison_bound batch checked asked)) asked rfl
    rcases List.mem_cons.mp among with rfl | listed
    · change [cell r.cur 2, cell r.cur 4, cell r.cur 3, cell r.cur 5, 0] = _ at payload
      simp only [List.cons.injEq, and_true] at payload
      exact imports ⟨r, live, payload.1, payload.2.1, payload.2.2.1, payload.2.2.2.1⟩
    simp only [comparisons, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change [cell r.cur 15, 0, cell r.cur 22, 0, cell r.cur 29] = _ at payload
      simp only [List.cons.injEq, and_true, true_and] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      exact .geq_eq _ _ _
        (reads.norm (live.request (bus := 142) (message := [c 22, c 8]) (by decide)))
        (reads.norm (live.request (bus := 142) (message := [c 15, c 8]) (by decide)))
    · change [cell r.cur 15, 0, cell r.cur 22, 0, cell r.cur 29] = _ at payload
      simp only [List.cons.injEq, and_true, true_and] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      have norm := reads.norm (live.request (bus := 142) (message := [c 15, c 8]) (by decide))
      simp only [total] at norm
      rw [(node live reads (start := 8) (by decide)).zero_of_tag
        (live.poly (e := c 9) (by decide))] at norm
      exact .geq_zero _ _ norm
    · change [cell r.cur 36, 0, cell r.cur 43, 0, cell r.cur 50] = _ at payload
      simp only [List.cons.injEq, and_true, true_and] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      have small := reads.norm
        (live.request (bus := 142) (message := [c 36, c 29]) (by decide))
      simp only [total] at small
      rw [(node live reads (start := 29) (by decide)).max_of_tag
        (live.column (rhs := k 3) (by decide)), live.column (col := 31) (rhs := c 8) (by decide),
        live.column (col := 32) (rhs := c 15) (by decide)] at small
      exact .geq_max_r _ _ _ _ _
        (reads.norm (live.request (bus := 142) (message := [c 43, c 22]) (by decide))) small
        (premise live rfl (u := 8) (v := 22) (own := 55) (parent := 50)
          (by decide) (by decide) (by decide))
        (premise live rfl (u := 15) (v := 22) (own := 58) (parent := 50)
          (by decide) (by decide) (by decide))
    · change [cell r.cur 43, 0, cell r.cur 50, 0, cell r.cur 57] = _ at payload
      simp only [List.cons.injEq, and_true, true_and] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      have big := reads.norm (live.request (bus := 142) (message := [c 50, c 29]) (by decide))
      simp only [total] at big
      rw [(node live reads (start := 29) (by decide)).max_of_tag
        (live.column (rhs := k 3) (by decide)), live.column (col := 31) (rhs := c 8) (by decide),
        live.column (col := 32) (rhs := c 15) (by decide)] at big
      have choice := live.poly
        (e := (c 8 *ₑ k (-1) +ₑ c 22) *ₑ (c 15 *ₑ k (-1) +ₑ c 22)) (by decide)
      simp only [total] at choice
      refine .geq_max_l _ _ _ _ _ (Levels.read traces (cell r.cur 22)) big
        (reads.norm (live.request (bus := 142) (message := [c 43, c 36]) (by decide)))
        ((node live reads (start := 36) (by decide)).not_max
          (kind_ne live (kind := 37) (tag := 3) (ind := 62) (by decide))) ?_
        (premise live rfl (u := 36) (v := 22) (own := 64) (parent := 57)
          (by decide) (by decide) (by decide))
      rcases (babyBear_mul_eq_zero _ _).mp choice with left | right
      · exact .inl (congrArg _ (show cell r.cur 22 = cell r.cur 8 by clear ih premise; grind))
      · exact .inr (congrArg _ (show cell r.cur 22 = cell r.cur 15 by clear ih premise; grind))
    · change [cell r.cur 36, 0, cell r.cur 43, 0, cell r.cur 50] = _ at payload
      simp only [List.cons.injEq, and_true, true_and] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      have small := reads.norm
        (live.request (bus := 142) (message := [c 36, c 29]) (by decide))
      simp only [total] at small
      rw [(node live reads (start := 29) (by decide)).imax_of_tag
        (live.column (rhs := k 4) (by decide)), live.column (col := 31) (rhs := c 8) (by decide),
        live.column (col := 32) (rhs := c 15) (by decide)] at small
      exact .geq_imax_r _ _ _ _ _
        (reads.norm (live.request (bus := 142) (message := [c 43, c 22]) (by decide))) small
        (premise live rfl (u := 8) (v := 22) (own := 55) (parent := 50)
          (by decide) (by decide) (by decide))
        (premise live rfl (u := 15) (v := 22) (own := 58) (parent := 50)
          (by decide) (by decide) (by decide))
    · change [cell r.cur 36, 0, cell r.cur 43, 0, cell r.cur 50] = _ at payload
      simp only [List.cons.injEq, and_true, true_and] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      have big := reads.norm (live.request (bus := 142) (message := [c 43, c 22]) (by decide))
      simp only [total] at big
      rw [(node live reads (start := 22) (by decide)).imax_of_tag
        (live.column (rhs := k 4) (by decide)), live.column (col := 24) (rhs := c 8) (by decide),
        live.column (col := 25) (rhs := c 15) (by decide)] at big
      have small := node live reads (start := 29) (by decide)
      exact .geq_imax_l _ _ _ _ _ big
        (reads.norm (live.request (bus := 142) (message := [c 36, c 29]) (by decide)))
        (small.not_max (kind_ne live (kind := 30) (tag := 3) (ind := 55) (by decide)))
        (not_imax small (kind_ne live (kind := 30) (tag := 4) (ind := 57) (by decide)))
        (premise live rfl (u := 29) (v := 15) (own := 59) (parent := 50)
          (by decide) (by decide) (by decide))
    · change [cell r.cur 42, 0, cell r.cur 49, 0, cell r.cur 56] = _ at payload
      simp only [List.cons.injEq, and_true, true_and] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      have small := node live reads (start := 35) (by decide)
      have numeral := live.poly (e := c 16 *ₑ c 67) (by decide)
      have bases := live.poly
        (e := (k 1 +ₑ c 67 *ₑ k (-1)) *ₑ (c 8 +ₑ c 15 *ₑ k (-1))) (by decide)
      simp only [total] at numeral bases
      refine .geq_offset _ _ _ _ _ _ _ _
        (reads.norm (live.request (bus := 142) (message := [c 49, c 28]) (by decide)))
        (reads.norm (live.request (bus := 142) (message := [c 42, c 35]) (by decide)))
        (small.not_max (kind_ne live (kind := 36) (tag := 3) (ind := 61) (by decide)))
        (not_imax small (kind_ne live (kind := 36) (tag := 4) (ind := 63) (by decide)))
        (not_imax (node live reads (start := 28) (by decide))
          (kind_ne live (kind := 29) (tag := 4) (ind := 65) (by decide)))
        (reads.offset (live.request (bus := 112) (message := [c 28, c 8, c 22]) (by decide)))
        (reads.offset (live.request (bus := 112) (message := [c 35, c 15, c 25]) (by decide)))
        ?_ (le_of_difference (live.natBound (col := 25) (by decide))
          (live.bound (s := ⟨c 6, c 22 +ₑ c 25 *ₑ k (-1), 69, 70⟩) (by decide) live.live))
      rcases (babyBear_mul_eq_zero _ _).mp numeral with zero | off
      · exact .inl ((node live reads (start := 15) (by decide)).zero_of_tag zero)
      · refine .inr (congrArg _ ?_)
        rw [off] at bases
        change cell r.cur 8 = cell r.cur 15
        grind
    · change [cell r.cur 39, 0, cell r.cur 46, 0, cell r.cur 53] = _ at payload
      simp only [List.cons.injEq, and_true, true_and] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      have small := node live reads (start := 32) (by decide)
      have positive := live.bound (s := ⟨c 7, k (-1) +ₑ c 22, 64, 65⟩) (by decide) live.live
      refine .geq_succ _ _ _ _ _ _ (cell r.cur 22).val
        (reads.norm (live.request (bus := 142) (message := [c 46, c 25]) (by decide)))
        (reads.norm (live.request (bus := 142) (message := [c 39, c 32]) (by decide)))
        (small.not_max (kind_ne live (kind := 33) (tag := 3) (ind := 58) (by decide)))
        (not_imax small (kind_ne live (kind := 33) (tag := 4) (ind := 60) (by decide)))
        (not_imax (node live reads (start := 25) (by decide))
          (kind_ne live (kind := 26) (tag := 4) (ind := 62) (by decide)))
        (reads.offset (live.request (bus := 112) (message := [c 25, c 8, c 22]) (by decide)))
        (reads.offset (live.request (bus := 112) (message := [c 32, c 15, c 22]) (by decide)))
        ?_ (premise live rfl (u := 15) (v := 8) (own := 66) (parent := 53)
          (by decide) (by decide) (by decide))
      refine Nat.pos_of_ne_zero fun none => ?_
      have zero : cell r.cur 22 = 0 := Fin.ext none
      simp only [total, zero] at positive
      exact absurd positive (by decide)

end VLean.K.Family.Fields
