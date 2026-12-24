import Proof.K.LevelMax.Provider
import Proof.K.Arrays.Levels
import Spec.Rules.LevelConstruction

/-! What a unit lookup of a level record says about the level read at its
index, and the shared arithmetic of the kind tests, the `max_by` selection
and the direction bit of `Rule::distinct`. -/

set_option autoImplicit false
namespace VLean.K.LevelMax
open Swirl Stores Expressions

/-- The constructor of the level read at `id`, by the kind of its record
`[id, kind, x, y, lpb, zero, positive]`. Children have smaller indices. -/
inductive Shape (read : F → Level) (id kind x y : F) : Prop
  | zero (tag : kind = 0) (level : read id = .zero)
  | param (tag : kind = 1) (level : read id = .param x.val)
  | succ (tag : kind = 2) (before : x.val < id.val) (level : read id = .succ (read x))
  | max (tag : kind = 3) (left : x.val < id.val) (right : y.val < id.val)
      (level : read id = .max (read x) (read y))
  | imax (tag : kind = 4) (left : x.val < id.val) (right : y.val < id.val)
      (level : read id = .imax (read x) (read y))

/-- A level record requested on bus 4: the shape of the level at its index,
its positive flag and the 28-bit bound of the index. -/
structure Record (traces : List (Option Trace)) (id kind x y positive : F) : Prop where
  shape : Shape (Levels.read traces) id kind x y
  positive : positive = if Core.positive (Levels.read traces id) then 1 else 0
  bound : id.val < 2 ^ 28

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- A unit request on the level bus is answered by the live row at its
index, which the level reader denotes. -/
theorem record (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) {id kind x y lpb zero positive : F}
    (sent : ((4, [id, kind, x, y, lpb, zero, positive]), (1 : F)) ∈ events) :
    Record traces id kind x y positive := by
  obtain ⟨s, trace, j, bus, found⟩ := batch.lookup (.inr rfl) sent
  have isLevel : s = .level := by cases s <;> simp [Store.bus] at bus ⊢
  subst s
  have denoted := Arrays.levels batch level trace j id _ found
  have fields := (Levels.record_of_read found).2
  simp only [List.cons.injEq, and_true] at fields
  obtain ⟨kindEq, xEq, yEq, _, _, positiveEq⟩ := fields
  refine ⟨?_, positiveEq ▸ denoted.positive,
    (Levels.bounds_of_read level batch.evaluation batch.bounds found).1⟩
  rw [kindEq, xEq, yEq]
  cases denoted.constructor with
  | zero tag value => exact .zero tag value
  | param tag value => exact .param tag value
  | succ tag _ before value => exact .succ tag before value
  | max tag _ _ left right value => exact .max tag left right value
  | imax tag _ _ left right value => exact .imax tag left right value

/-- The seven cells of a level record from its index column, requested under a gate. -/
def levelRecord (gate : Swirl.Expr) (start : Nat) : Interaction :=
  ⟨4, (List.range' start 7).map Swirl.Expr.cur, gate, 1⟩

/-- An active record request of a live member reads the level at its index column. -/
theorem Live.record {m : Member} {r : Frame} (h : Live events m params r)
    (batch : Batch key params pvs heights traces events) (level : Levels.checkAir key = true)
    {gate : Swirl.Expr} {start : Nat} (listed : levelRecord gate start ∈ m.requests)
    (active : total params r gate = 1) :
    Record traces (cell r.cur start) (cell r.cur (start + 1)) (cell r.cur (start + 2))
      (cell r.cur (start + 3)) (cell r.cur (start + 6)) :=
  LevelMax.record batch level (h.request listed active)

variable {read : F → Level} {id kind x y : F}

theorem Shape.isZero (h : Shape read id kind x y) (tag : kind = 0) : read id = .zero := by
  cases h with
  | zero _ level => exact level
  | param other | succ other | max other | imax other =>
    exact absurd (tag.symm.trans other) (by decide)

theorem Shape.isParam (h : Shape read id kind x y) (tag : kind = 1) :
    read id = .param x.val := by
  cases h with
  | param _ level => exact level
  | zero other | succ other | max other | imax other =>
    exact absurd (tag.symm.trans other) (by decide)

theorem Shape.isSucc (h : Shape read id kind x y) (tag : kind = 2) :
    x.val < id.val ∧ read id = .succ (read x) := by
  cases h with
  | succ _ before level => exact ⟨before, level⟩
  | zero other | param other | max other | imax other =>
    exact absurd (tag.symm.trans other) (by decide)

theorem Shape.isMax (h : Shape read id kind x y) (tag : kind = 3) :
    x.val < id.val ∧ y.val < id.val ∧ read id = .max (read x) (read y) := by
  cases h with
  | max _ left right level => exact ⟨left, right, level⟩
  | zero other | param other | succ other | imax other =>
    exact absurd (tag.symm.trans other) (by decide)

theorem Shape.isIMax (h : Shape read id kind x y) (tag : kind = 4) :
    x.val < id.val ∧ y.val < id.val ∧ read id = .imax (read x) (read y) := by
  cases h with
  | imax _ left right level => exact ⟨left, right, level⟩
  | zero other | param other | succ other | max other =>
    exact absurd (tag.symm.trans other) (by decide)

theorem Shape.ne_zero (h : Shape read id kind x y) (tag : kind ≠ 0) : read id ≠ .zero := by
  cases h with
  | zero other => exact absurd other tag
  | param _ level | succ _ _ level | max _ _ _ level | imax _ _ _ level =>
    rw [level]
    exact Level.noConfusion

theorem Shape.not_succ (h : Shape read id kind x y) (tag : kind ≠ 2) (u : Level) :
    read id ≠ .succ u := by
  cases h with
  | succ other => exact absurd other tag
  | zero _ level | param _ level | max _ _ _ level | imax _ _ _ level =>
    rw [level]
    exact Level.noConfusion

theorem Shape.not_max (h : Shape read id kind x y) (tag : kind ≠ 3) (u v : Level) :
    read id ≠ .max u v := by
  cases h with
  | max other => exact absurd other tag
  | zero _ level | param _ level | succ _ _ level | imax _ _ _ level =>
    rw [level]
    exact Level.noConfusion

/-- A set positive flag is the positivity of the level, and a clear one its negation. -/
theorem Record.positive_of_flag {positive : F} (h : Record traces id kind x y positive)
    (flag : positive = 1) : Core.positive (Levels.read traces id) = true := by
  have eq := h.positive
  rw [flag] at eq
  cases value : Core.positive (Levels.read traces id) with
  | true => rfl
  | false =>
    rw [value] at eq
    exact absurd eq (by decide)

theorem Record.not_positive_of_flag {positive : F} (h : Record traces id kind x y positive)
    (flag : positive = 0) : Core.positive (Levels.read traces id) = false := by
  have eq := h.positive
  rw [flag] at eq
  cases value : Core.positive (Levels.read traces id) with
  | false => rfl
  | true =>
    rw [value] at eq
    exact absurd eq (by decide)

/-- The `is_zero` gadget: a cleared indicator leaves a nonzero value. -/
theorem nonzero_of_indicator {value indicator inverse : F}
    (witness : value * inverse - (1 + indicator * -1) = 0) (cleared : indicator = 0) :
    value ≠ 0 := by
  intro zero
  rw [zero, cleared] at witness
  grind

/-- The `is_zero` gadget: the indicator of a vanishing value is one. -/
theorem indicator_of_zero {value indicator inverse : F}
    (witness : value * inverse - (1 + indicator * -1) = 0) (zero : value = 0) :
    indicator = 1 := by
  rw [zero] at witness
  grind

theorem eq_of_sub {a b : F} (h : a - b = 0) : a = b := by grind

theorem eq_of_shift {tag kind : F} (h : -tag + kind = 0) : kind = tag := by grind

theorem shift_of_eq {tag kind : F} (h : kind = tag) : -tag + kind = 0 := by
  rw [h]
  grind

theorem ne_of_shift {tag kind : F} (h : -tag + kind ≠ 0) : kind ≠ tag := by
  intro eq
  apply h
  rw [eq]
  grind

/-- A vanishing product of two shifted kinds names one of the two tags. -/
theorem one_of_two {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  (babyBear_mul_eq_zero _ _).mp h

/-- `Spec::max_by` on two 28-bit keys: the left operand is selected exactly
when its key is at least the right one. -/
theorem selection {ka kb pick product a b out : F}
    (leftBound : ka.val < 2 ^ 28) (rightBound : kb.val < 2 ^ 28)
    (bit : pick * (-1 + pick) = 0) (scaled : pick * (ka + kb * -1) - product = 0)
    (range : (-1 + ka * -1 + kb + pick + product * 2).val < 2 ^ 28)
    (chosen : pick * (a + b * -1) - (b * -1 + out) = 0) :
    (kb.val ≤ ka.val ∧ out = a) ∨ (ka.val < kb.val ∧ out = b) := by
  rcases babyBear_bit pick (by grind) with off | on
  · subst off
    have difference : -1 + ka * -1 + kb + 0 + product * 2 = kb - ka - 1 := by grind
    rw [difference] at range
    exact .inr ⟨(Range.lt28 leftBound rightBound range rfl).1, by grind⟩
  · subst on
    have difference : -1 + ka * -1 + kb + 1 + product * 2 = ka - kb := by grind
    rw [difference] at range
    exact .inl ⟨le28 rightBound range rfl, by grind⟩

/-- `Rule::distinct`: the direction bit orders the two sides of one LLt
request, so a reading of that bus separates the two levels. -/
theorem distinct_of_request {bit p q swap : F}
    (order : ∀ {a b : F}, ((140, [a, b]), (1 : F)) ∈ events → Core.LLt (read a) (read b))
    (boolean : bit * (-1 + bit) = 0) (product : swap = bit * (q - p))
    (sent : ((140, [p + swap, q + swap * -1]), (1 : F)) ∈ events) :
    Core.distinctLevels (read p) (read q) := by
  rcases babyBear_bit bit (by grind) with off | on
  · have left : p + swap = p := by rw [product, off]; grind
    have right : q + swap * -1 = q := by rw [product, off]; grind
    rw [left, right] at sent
    exact .inl (order sent)
  · have left : p + swap = q := by rw [product, on]; grind
    have right : q + swap * -1 = p := by rw [product, on]; grind
    rw [left, right] at sent
    exact .inr (order sent)

/-- The request of `Rule::distinct` on the levels at columns `p` and `q`,
whose swap product is at column `swap`. -/
def distinctRequest (gate : Swirl.Expr) (p q swap : Nat) : Interaction :=
  ⟨140, [.add (.cur p) (.cur swap), .add (.cur q) (.mul (.cur swap) (.lit (-1)))], gate, 1⟩

theorem swap_of_left {bit p q swap : F} (h : bit * (p * -1 + q) - swap = 0) :
    swap = bit * (q - p) := by grind

theorem swap_of_right {bit p q swap : F} (h : bit * (q + p * -1) - swap = 0) :
    swap = bit * (q - p) := by grind

theorem active_of_gate {selector gate : F} (live : selector = 1) (on : gate = 1) :
    selector * gate = 1 := by
  subst live on
  decide

/-- An active `distinct` site of a live member separates the two levels. -/
theorem Live.distinct {m : Member} {r : Frame} (h : Live events m params r)
    (order : ∀ {a b : F}, ((140, [a, b]), (1 : F)) ∈ events → Core.LLt (read a) (read b))
    {gate : Swirl.Expr} {bit p q swap : Nat}
    (boolean : Swirl.Expr.mul (.cur m.selector)
      (.mul (.cur bit) (.add (.lit (-1)) (.cur bit))) ∈ m.zeros)
    (product : cell r.cur swap = cell r.cur bit * (cell r.cur q - cell r.cur p))
    (listed : distinctRequest gate p q swap ∈ m.requests) (active : total params r gate = 1) :
    Core.distinctLevels (read (cell r.cur p)) (read (cell r.cur q)) := by
  have bit := h.gated boolean
  simp only [total] at bit
  have sent : ((140, [cell r.cur p + cell r.cur swap,
      cell r.cur q + cell r.cur swap * -1]), (1 : F)) ∈ events := h.request listed active
  exact distinct_of_request order bit product sent

/-- A level that is not a `max` has no children to separate. -/
theorem distinctChildren_of_not_max {outer inner : Level}
    (h : ∀ u v : Level, outer ≠ .max u v) : Core.distinctChildren outer inner := by
  cases outer with
  | max u v => exact absurd rfl (h u v)
  | zero | param _ | succ _ | imax _ _ => trivial

end VLean.K.LevelMax
