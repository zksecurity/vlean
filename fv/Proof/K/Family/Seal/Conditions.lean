import Proof.K.Family.Seal.Flags
import Proof.K.Arrays.Levels

/-! The conditions that the seal and the member rows check on the recovered
rows: the rank interval, large elimination, the universe count of a recursor
and the K flag. The zero and positive flags of the block level are the
attributes of the level that the level store holds. -/

set_option autoImplicit false
namespace VLean.K.Family.Seal
open Swirl Expressions
open LevelNorm (Member natural)
open Judgment.Normal (Active record tagTests)
open Nested.Header (splitAt)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

private theorem flag_one (b : Bool) : ((if b then 1 else 0 : F) = 1) ↔ b = true := by
  cases b <;> decide

/-- The two flags of a level record. -/
theorem level_flags (batch : Batch key params pvs heights traces events) (level : Levels.checkAir key = true)
    {id kind x y lpb zero pos : F} (sent : ((4, [id, kind, x, y, lpb, zero, pos]), (1 : F)) ∈ events) :
    (zero = 0 ∨ zero = 1) ∧ (pos = 0 ∨ pos = 1) ∧
      (zero = 1 ↔ (Levels.read traces id).isZero = true) ∧
      (pos = 1 ↔ Core.positive (Levels.read traces id) = true) := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨row, _, eq, den⟩ := (Arrays.levels batch level).lookup batch.decoded batch.stores
    batch.evaluation balance ext sent
  simp only [List.cons.injEq, and_true] at eq
  rw [eq.2.2.2.2.1, eq.2.2.2.2.2, den.isZero, den.positive, flag_one, flag_one]
  refine ⟨?_, ?_, Iff.rfl, Iff.rfl⟩
  · cases (Levels.read traces id).isZero <;> simp
  · cases Core.positive (Levels.read traces id) <;> simp

private theorem shift_zero {x : F} : -1 + x = 0 ↔ x = 1 := by
  constructor <;> intro h <;> grind

private theorem val_one {x : F} : x = 1 ↔ x.val = 1 :=
  ⟨fun h => h ▸ rfl, fun h => Fin.ext h⟩

private theorem val_zero {x : F} : x = 0 ↔ x.val = 0 :=
  ⟨fun h => h ▸ rfl, fun h => Fin.ext h⟩

/-- The interval of a seal, the sizes of its arrays, and large elimination. -/
structure SealFacts (traces : List (Option Trace)) (events : List Event) (r : Frame) : Prop where
  span : ((59, [1, cell r.cur 19, cell r.cur 26, cell r.cur 90]), (1 : F)) ∈ events
  first_pos : 0 < (cell r.cur 26).val
  first_le : (cell r.cur 26).val ≤ (cell r.cur 74).val
  ready_lt : (cell r.cur 74).val < (cell r.cur 90).val
  rank_bound : (cell r.cur 90).val < 2 ^ 28
  nonempty : 0 < (cell r.cur 23).val
  recursors : cell r.cur 81 = cell r.cur 23
  motives : cell r.cur 50 = cell r.cur 23
  large_bit : cell r.cur 36 = 0 ∨ cell r.cur 36 = 1
  large : cell r.cur 36 = 1 ↔ Core.positive (Levels.read traces (cell r.cur 29)) = true ∨
    ((cell r.cur 23).val = 1 ∧
      ((cell r.cur 43).val = 0 ∨ ((cell r.cur 43).val = 1 ∧ cell r.cur 121 = 1)))

theorem seal_facts (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (level : Levels.checkAir key = true) {j : Nat} {r : Frame}
    (row : Row key params pvs traces events group j r) : SealFacts traces events r := by
  have live := row.active
  have span := live.request (bus := 59) (message := [k 1, c 19, c 26, c 90]) (by decide)
  have staged := Spans.staged_bounds batch (spans_check checked) span
  have b26 := live.natBound (col := 26) (by decide)
  have b74 := live.natBound (col := 74) (by decide)
  have d1 := live.bound (s := splitAt 4 (c 26 *ₑ k (-1) +ₑ c 74) 95) (by decide) live.live
  have d2 := live.bound (s := splitAt 4 ((k (-1) +ₑ c 74 *ₑ k (-1)) +ₑ c 90) 97) (by decide) live.live
  have d3 := live.bound (s := splitAt 4 (k (-1) +ₑ c 23) 99) (by decide) live.live
  simp only [splitAt, total] at d1 d2 d3 staged
  have eqLarge := live.column (col := 36) (rhs := (c 35 +ₑ c 140) +ₑ c 141 *ₑ k (-1)) (by decide)
  have p1 := live.poly (e := c 137 *ₑ c 121 -ₑ c 139) (by decide)
  have p2 := live.poly (e := c 133 *ₑ (c 135 +ₑ c 139) -ₑ c 140) (by decide)
  have p3 := live.poly (e := c 35 *ₑ c 140 -ₑ c 141) (by decide)
  have b121 := live.poly (e := c 121 *ₑ (k (-1) +ₑ c 121)) (by decide)
  have single := live.test (value := k (-1) +ₑ c 23) (bit := 133) (inverse := 134) (by decide)
  have empty := live.test (value := c 43) (bit := 135) (inverse := 136) (by decide)
  have one := live.test (value := k (-1) +ₑ c 43) (bit := 137) (inverse := 138) (by decide)
  obtain ⟨_, bpos, _, pos⟩ := level_flags batch level
    (live.record (bus := 4) (start := 29) (width := 7) (by decide))
  simp only [total] at eqLarge p1 p2 p3 b121 single empty one
  replace b121 : cell r.cur 121 = 0 ∨ cell r.cur 121 = 1 :=
    ((babyBear_mul_eq_zero _ _).mp b121).imp_right fun h => by grind
  have recs := live.column (col := 81) (rhs := c 23) (by decide)
  have mots := live.column (col := 50) (rhs := c 23) (by decide)
  simp only [shift_zero] at single one
  have side : cell r.cur 140 = 0 ∨ cell r.cur 140 = 1 := by
    rw [← show cell r.cur 133 * (cell r.cur 135 + cell r.cur 139) = cell r.cur 140 by grind,
      ← show cell r.cur 137 * cell r.cur 121 = cell r.cur 139 by grind, single, empty, one]
    by_cases h1 : cell r.cur 23 = 1 <;> by_cases h2 : cell r.cur 43 = 0 <;>
      by_cases h3 : cell r.cur 43 = 1 <;> rcases b121 with h4 | h4 <;> simp [h1, h2, h3, h4]
  have sideIff : cell r.cur 140 = 1 ↔ cell r.cur 23 = 1 ∧
      (cell r.cur 43 = 0 ∨ (cell r.cur 43 = 1 ∧ cell r.cur 121 = 1)) := by
    rw [← show cell r.cur 133 * (cell r.cur 135 + cell r.cur 139) = cell r.cur 140 by grind,
      ← show cell r.cur 137 * cell r.cur 121 = cell r.cur 139 by grind, single, empty, one]
    by_cases h1 : cell r.cur 23 = 1 <;> by_cases h2 : cell r.cur 43 = 0 <;>
      by_cases h3 : cell r.cur 43 = 1 <;> rcases b121 with h4 | h4 <;> simp [h1, h2, h3, h4]
  have product : cell r.cur 141 = cell r.cur 35 * cell r.cur 140 := by grind
  refine ⟨span, staged.1, le28 b26 d1 (by grind), (Range.lt28 b74 staged.2.2 d2 (by grind)).1,
    staged.2.2, ?_, recs, mots, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (cell r.cur 23).val with z | pos
    · rw [val_zero.mpr z] at d3
      exact absurd d3 (by decide)
    · exact pos
  · rw [eqLarge, product]
    rcases bpos with h | h <;> rcases side with h' | h' <;> rw [h, h'] <;> decide
  · rw [← pos, ← val_one, ← val_zero, ← val_one, ← sideIff, eqLarge, product]
    rcases bpos with h | h <;> rcases side with h' | h' <;> rw [h, h'] <;> decide

/-- The conditions of a member row on its own fields. `c 31` and `c 235` are
the universe counts of the inductive type and its recursor. -/
structure MemberFacts (traces : List (Option Trace)) (r : Frame) : Prop where
  large_bit : cell r.cur 124 = 0 ∨ cell r.cur 124 = 1
  universes : cell r.cur 235 = cell r.cur 31 + cell r.cur 124
  shifted : cell r.cur 352 = cell r.cur 31
  former : cell r.cur 30 = 4
  recursor : cell r.cur 234 = 6
  former_rank : cell r.cur 36 = cell r.cur 372
  recursor_rank : cell r.cur 240 = cell r.cur 372
  former_value : cell r.cur 34 = 0
  recursor_value : cell r.cur 238 = 0
  rules : cell r.cur 338 = cell r.cur 66
  isK_bit : cell r.cur 86 = 0 ∨ cell r.cur 86 = 1
  isK : cell r.cur 86 = 1 ↔ (Levels.read traces (cell r.cur 117)).isZero = true ∧
    (cell r.cur 26).val = 1 ∧ count r = 1 ∧ cell r.cur 408 = 1

theorem member_facts (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) {j : Nat} {r : Frame}
    (row : Row key params pvs traces events member j r) : MemberFacts traces r := by
  have live := row.active
  have b124 := live.poly (e := c 124 *ₑ (k (-1) +ₑ c 124)) (by decide)
  have b408 := live.poly (e := c 408 *ₑ (k (-1) +ₑ c 408)) (by decide)
  have p1 := live.poly (e := c 408 *ₑ c 460 -ₑ c 462) (by decide)
  have p2 := live.poly (e := c 462 *ₑ c 458 -ₑ c 463) (by decide)
  have p3 := live.poly (e := c 122 *ₑ c 463 -ₑ c 464) (by decide)
  have eqK := live.column (col := 86) (rhs := c 464) (by decide)
  have single := live.test (value := k (-1) +ₑ c 26) (bit := 458) (inverse := 459) (by decide)
  have one := live.test (value := k (-1) +ₑ c 66) (bit := 460) (inverse := 461) (by decide)
  obtain ⟨bzero, _, zero, _⟩ := level_flags batch level
    (live.record (bus := 4) (start := 117) (width := 7) (by decide))
  simp only [total] at b124 b408 p1 p2 p3 eqK single one
  have b : ∀ {x : F}, x * (-1 + x) = 0 → x = 0 ∨ x = 1 := fun h =>
    ((babyBear_mul_eq_zero _ _).mp h).imp_right fun h => by grind
  have value : cell r.cur 86 = cell r.cur 122 * (cell r.cur 408 * cell r.cur 460 * cell r.cur 458) := by
    rw [eqK]; grind
  simp only [shift_zero] at single one
  rw [single, one] at value
  have isK : (cell r.cur 86 = 0 ∨ cell r.cur 86 = 1) ∧ (cell r.cur 86 = 1 ↔ cell r.cur 122 = 1 ∧
      cell r.cur 26 = 1 ∧ cell r.cur 66 = 1 ∧ cell r.cur 408 = 1) := by
    rw [value]
    by_cases h1 : cell r.cur 26 = 1 <;> by_cases h2 : cell r.cur 66 = 1 <;>
      rcases b b408 with h3 | h3 <;> rcases bzero with h4 | h4 <;> simp [h1, h2, h3, h4]
  refine ⟨b b124, live.column (col := 235) (rhs := c 31 +ₑ c 124) (by decide),
    live.column (col := 352) (rhs := c 31) (by decide), live.column (col := 30) (rhs := k 4) (by decide),
    live.column (col := 234) (rhs := k 6) (by decide), live.column (col := 36) (rhs := c 372) (by decide),
    live.column (col := 240) (rhs := c 372) (by decide), live.poly (e := c 34) (by decide),
    live.poly (e := c 238) (by decide), (live.column (col := 66) (rhs := c 338) (by decide)).symm,
    isK.1, ?_⟩
  rw [isK.2, zero, val_one, val_one]
  rfl

/-- The type telescope (premise 0) and the reduction of its result (premise
1) are ranked at most `ready`. The bound on the premise rank itself comes
from the provider of the premise. -/
theorem member_premises {j : Nat} {r : Frame} (row : Row key params pvs traces events member j r) :
    ∀ i ∈ [393, 399], (cell r.cur i).val < 2 ^ 28 → (cell r.cur i).val ≤ (cell r.cur 257).val := by
  have live := row.active
  have d0 := live.bound (s := splitAt 0 (c 257 +ₑ c 393 *ₑ k (-1)) 402) (by decide) live.live
  have d1 := live.bound (s := splitAt 0 (c 257 +ₑ c 399 *ₑ k (-1)) 404) (by decide) live.live
  simp only [splitAt, total] at d0 d1
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro i (rfl | rfl) bound
  · exact le28 bound d0 (by grind)
  · exact le28 bound d1 (by grind)

/-- The same for the five premises of a constructor row: its type check, the
reduction of the type's sort, its field check, its telescope and its field
fold. -/
theorem ctor_premises {j : Nat} {r : Frame} (row : Row key params pvs traces events ctor j r) :
    ∀ i ∈ [444, 450, 456, 453, 465], (cell r.cur i).val < 2 ^ 28 →
      (cell r.cur i).val ≤ (cell r.cur 317).val := by
  have live := row.active
  have d : ∀ i lo, splitAt 1 (c 317 +ₑ c i *ₑ k (-1)) lo ∈ ctor.splits →
      (cell r.cur i).val < 2 ^ 28 → (cell r.cur i).val ≤ (cell r.cur 317).val := by
    intro i lo mem bound
    have small := live.bound mem live.live
    simp only [splitAt, total] at small
    exact le28 bound small (by grind)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro i (rfl | rfl | rfl | rfl | rfl)
  · exact d 444 468 (by decide)
  · exact d 450 470 (by decide)
  · exact d 456 472 (by decide)
  · exact d 453 474 (by decide)
  · exact d 465 476 (by decide)

/-- The slot of a constructor row: a constructor without a value at the
admission rank, with the universe count of its inductive type. -/
structure CtorFacts (r : Frame) : Prop where
  kind : cell r.cur 167 = 5
  universes : cell r.cur 168 = cell r.cur 40
  rank : cell r.cur 173 = cell r.cur 424
  value : cell r.cur 171 = 0

theorem ctor_facts {j : Nat} {r : Frame} (row : Row key params pvs traces events ctor j r) : CtorFacts r :=
  have live := row.active
  ⟨live.column (col := 167) (rhs := k 5) (by decide), live.column (col := 168) (rhs := c 40) (by decide),
    live.column (col := 173) (rhs := c 424) (by decide), live.poly (e := c 171) (by decide)⟩

end VLean.K.Family.Seal
