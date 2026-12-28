import Proof.K.Judgment.Arithmetic.Premises

/-! The bit decompositions of `Spec::bits`: the number that a run of bit
columns holds, the value of its packed expression, and the values of sums
and products that stay below the modulus. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Arithmetic
open Swirl Core Expressions
open LevelNorm (Split on eq)
open Normal (Active)
open Stuck (boolPoly)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {params : Array F} {events : List Event} {r : Frame} {m : LevelNorm.Member}

/-- A sum, a product and a constant below the modulus have their natural
values. -/
theorem val_add_lt {a b : F} (small : a.val + b.val < 2013265921) : (a + b).val = a.val + b.val := by
  rw [Fin.val_add]
  exact Nat.mod_eq_of_lt small

theorem val_mul_lt {a b : F} (small : a.val * b.val < 2013265921) : (a * b).val = a.val * b.val := by
  rw [Fin.val_mul]
  exact Nat.mod_eq_of_lt small

theorem val_ofNat {n : Nat} (small : n < 2013265921) : (ofNat n).val = n := by
  unfold ofNat
  rw [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt small

/-- A difference whose subtrahend is at most the minuend has its natural
value. -/
theorem val_sub_le {a b : F} (le : b.val ≤ a.val) : (a - b).val = a.val - b.val := by
  have small := a.isLt
  rw [Fin.sub_def]
  show (2013265921 - b.val + a.val) % 2013265921 = a.val - b.val
  omega

/-- `Rule::le`: a left value whose distance to the right value is range
checked is at most the right value, when the two do not reach the modulus. -/
theorem le_of_range {left right diff : F} (small : left.val + diff.val < 2013265921)
    (eq : diff = right - left) : left.val ≤ right.val := by
  have sum : left + diff = right := by grind
  have val := congrArg Fin.val sum
  rw [Fin.val_add, Nat.mod_eq_of_lt small] at val
  omega

/-- The number that the `n + 1` bit columns from `start` hold. -/
def packed (r : Frame) (start : Nat) : Nat → Nat
  | 0 => (cell r.cur start).val
  | n + 1 => packed r start n + (cell r.cur (start + n + 1)).val * 2 ^ (n + 1)

/-- `n + 1` bits hold a number below `2 ^ (n + 1)`. -/
theorem packed_lt {start : Nat} : ∀ {n : Nat},
    (∀ i ≤ n, (cell r.cur (start + i)).val ≤ 1) → packed r start n < 2 ^ (n + 1)
  | 0, bits => by
    have first : (cell r.cur start).val ≤ 1 := bits 0 (Nat.le_refl 0)
    simp only [packed]
    omega
  | n + 1, bits => by
    have prior := packed_lt (n := n) fun i le => bits i (Nat.le_succ_of_le le)
    have top : (cell r.cur (start + n + 1)).val ≤ 1 := bits (n + 1) (Nat.le_refl _)
    have scaled := Nat.mul_le_mul_right (2 ^ (n + 1)) top
    simp only [packed]
    rw [Nat.pow_succ 2 (n + 1)]
    omega

/-- The packed expression of at most 30 bits has the value of its bits. -/
theorem pack_val {start : Nat} : ∀ {n : Nat}, n < 30 →
    (∀ i ≤ n, (cell r.cur (start + i)).val ≤ 1) →
    (total params r (pack start n)).val = packed r start n
  | 0, _, _ => rfl
  | n + 1, small, bits => by
    have prior := pack_val (n := n) (by omega) fun i le => bits i (Nat.le_succ_of_le le)
    have below := packed_lt (r := r) (start := start) (n := n)
      fun i le => bits i (Nat.le_succ_of_le le)
    have top : (cell r.cur (start + n + 1)).val ≤ 1 := bits (n + 1) (Nat.le_refl _)
    have cap : 2 ^ (n + 1) * 2 ≤ 2 ^ 30 :=
      (Nat.pow_succ 2 (n + 1)).symm ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have power : (ofNat (2 ^ (n + 1))).val = 2 ^ (n + 1) := val_ofNat (by omega)
    have scaled := Nat.mul_le_mul_right (2 ^ (n + 1)) top
    have limb : (cell r.cur (start + n + 1) * ofNat (2 ^ (n + 1))).val =
        (cell r.cur (start + n + 1)).val * 2 ^ (n + 1) := by
      rw [val_mul_lt (by rw [power]; omega), power]
    simp only [pack, packed, total]
    rw [val_add_lt (by rw [prior, limb]; omega), prior, limb]

/-- The packed expression after a leading term. -/
theorem packAfter_total (head : Swirl.Expr) (start : Nat) : ∀ n : Nat,
    total params r (packAfter head start n) = total params r head + total params r (pack start n)
  | 0 => rfl
  | n + 1 => by
    simp only [packAfter, pack, total]
    rw [packAfter_total head start n]
    grind

/-- The scaled bit columns after a leading term. -/
theorem scaledAfter_total (head : Swirl.Expr) (start : Nat) (unit : F) : ∀ n : Nat,
    total params r (scaledAfter head start unit n) =
      total params r head + unit * total params r (pack start n)
  | 0 => by
    simp only [scaledAfter, pack, total]
    grind
  | n + 1 => by
    simp only [scaledAfter, pack, total]
    rw [scaledAfter_total head start unit n]
    grind

/-- A run of bits is its low `a + 1` bits and the rest. -/
theorem packed_split (r : Frame) (start a : Nat) : ∀ b : Nat,
    packed r start (a + 1 + b) = packed r start a + 2 ^ (a + 1) * packed r (start + (a + 1)) b
  | 0 => by
    show packed r start a + (cell r.cur (start + a + 1)).val * 2 ^ (a + 1) =
      packed r start a + 2 ^ (a + 1) * (cell r.cur (start + a + 1)).val
    rw [Nat.mul_comm]
  | b + 1 => by
    show packed r start (a + 1 + b) + (cell r.cur (start + (a + 1 + b) + 1)).val * 2 ^ (a + 1 + (b + 1)) =
      packed r start a + 2 ^ (a + 1) * (packed r (start + (a + 1)) b +
        (cell r.cur (start + (a + 1) + b + 1)).val * 2 ^ (b + 1))
    have index : start + (a + 1 + b) + 1 = start + (a + 1) + b + 1 := by omega
    rw [packed_split r start a b, index, Nat.pow_add 2 (a + 1) (b + 1)]
    grind

/-- The low `a + 1` bits are the remainder and the rest is the quotient by
`2 ^ (a + 1)`. -/
theorem packed_parts {start a b : Nat}
    (bits : ∀ i ≤ a + 1 + b, (cell r.cur (start + i)).val ≤ 1) :
    packed r start a = packed r start (a + 1 + b) % 2 ^ (a + 1) ∧
      packed r (start + (a + 1)) b = packed r start (a + 1 + b) / 2 ^ (a + 1) := by
  have low := packed_lt (r := r) (start := start) (n := a) fun i le => bits i (by omega)
  rw [packed_split r start a b]
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low],
    by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt low, Nat.zero_add]⟩

/-- `Spec::bits`: each column of the run holds a bit, and the value column
holds their number. -/
theorem bits (h : Active params events m r) {b : Bits}
    (zs : ∀ e ∈ b.zeros m.selector, e ∈ m.zeros) (small : b.last < 30) :
    (∀ i ≤ b.last, (cell r.cur (b.start + i)).val ≤ 1) ∧
      (cell r.cur b.value).val = packed r b.start b.last := by
  have each : ∀ i ≤ b.last, (cell r.cur (b.start + i)).val ≤ 1 := by
    intro i le
    obtain ⟨bit, isBit⟩ := Stuck.bit h (col := b.start + i) (zs _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le le), rfl⟩)))
    rw [isBit]
    cases bit <;> decide
  have value : cell r.cur b.value = total params r (pack b.start b.last) :=
    h.column (rhs := pack b.start b.last) (zs _ (List.mem_cons_self ..))
  exact ⟨each, value ▸ pack_val small each⟩

/-- A column that holds the product of two expressions has the product of
their values when that stays below the modulus. -/
theorem productColumn (h : Active params events m r) {x y : Swirl.Expr} {col : Nat}
    (mem : on m.selector (x *ₑ y -ₑ c col) ∈ m.zeros)
    (small : (total params r x).val * (total params r y).val < 2013265921) :
    (cell r.cur col).val = (total params r x).val * (total params r y).val := by
  have zero := h.poly (e := x *ₑ y -ₑ c col) mem
  simp only [total] at zero
  have same : cell r.cur col = total params r x * total params r y := by grind
  rw [same, val_mul_lt small]

end VLean.K.Judgment.Arithmetic
