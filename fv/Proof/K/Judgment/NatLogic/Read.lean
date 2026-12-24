import Proof.K.Judgment.NatLogic.Rows
import Proof.K.Judgment.Arithmetic.Bits

set_option autoImplicit false
namespace VLean.K.Judgment.NatLogic
open Swirl Core Core.Arithmetic Core.Primitive Expressions
open Arithmetic (literal_eq val_add_lt val_sub_le)
open LevelNorm (Member on eq)
open Normal (Active record)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul
local infixl:65 " -ₑ " => Swirl.Expr.sub

/-- Precisely the bus 95 premise. The remaining arithmetic read fields
are irrelevant to these two buses. -/
def ReadsDigit (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {id pos value : F} {x : Literal}, ((95, [id, pos, value]), (1 : F)) ∈ events →
    readExpr d traces id = x.expr → digit x.digits pos.val = value.val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : Member}

/-- The NAT record comes from the same store and decoder as the expression
at the request identifier. Canonical encoding identifies its digits. -/
theorem literalLength (h : Active params events m r)
    (store : Application.Store key params pvs heights traces events d)
    (inventory : Literals.checkInventory key = true)
    {id : Nat} {x : Literal} (read : readExpr d traces (cell r.cur id) = x.expr)
    (request : record m.selector 3 id 9 ∈ m.reads)
    (tag : eq m.selector (id + 1) (k 9) ∈ m.zeros) :
    x.digits.length = (cell r.cur (id + 2)).val ∧ (cell r.cur (id + 2)).val < 2 ^ 28 := by
  obtain ⟨y, eqY, len, bound⟩ := Arithmetic.literal h store inventory request tag
  have same := literal_eq (read.symm.trans eqY)
  exact ⟨same ▸ len, bound⟩

/-- The strict comparison is exact when the left side plus the
authenticated difference and one fits below the modulus. -/
theorem strictNat {left right diff : F}
    (small : left.val < 2 ^ 29) (range : diff.val < 2 ^ 28)
    (relation : diff = right - left - 1) :
    left.val < right.val := by
  have base : (left + 1).val = left.val + 1 := val_add_lt (by
    change left.val + 1 < 2013265921
    omega)
  have le := Arithmetic.le_of_range (left := left + 1)
    (by rw [base]; omega) (show diff = right - (left + 1) by grind)
  omega

theorem Comparison.read (g : Comparison) (h : Active params events m r)
    (zs : ∀ z ∈ g.zeros m.selector, z ∈ m.zeros)
    (ss : ∀ s ∈ g.splits m.selector, s ∈ m.splits)
    {left right : F} (leftBound : left.val < 2 ^ 28) (rightBound : right.val < 2 ^ 28)
    (low : total params r g.lower = right - left - 1)
    (high : total params r g.upper = left - right) :
    cell r.cur g.bit = if left.val < right.val then 1 else 0 := by
  obtain ⟨bit, isBit⟩ := Stuck.bit h (col := g.bit) (zs _ (by simp [Comparison.zeros]))
  have copy : cell r.cur g.bit = cell r.cur (g.bit + 1) :=
    h.column (rhs := c (g.bit + 1)) (zs _ (by simp [Comparison.zeros]))
  cases bit
  · have off : cell r.cur (g.bit + 1) = 0 := copy.symm.trans isBit
    have ran := h.bound (s := ⟨on m.selector (inv (g.bit + 1)), g.upper, g.bit + 4, g.bit + 5⟩)
      (ss _ (by simp [Comparison.splits])) (by simp only [on, inv, total, h.live, off]; decide)
    have le := Expressions.le28 rightBound ran high
    simpa [Nat.not_lt.mpr le] using isBit
  · have enabled : cell r.cur (g.bit + 1) = 1 := copy.symm.trans isBit
    have ran := h.bound (s := ⟨on m.selector (c (g.bit + 1)), g.lower, g.bit + 2, g.bit + 3⟩)
      (ss _ (by simp [Comparison.splits])) (by simp [on, total, h.live, enabled])
    have lt := (Range.lt28 leftBound rightBound ran low).1
    simpa [lt] using isBit

theorem DigitSite.read (g : DigitSite) (h : Active params events m r)
    (dig : ReadsDigit d traces events)
    (zs : ∀ z ∈ g.zeros m.selector, z ∈ m.zeros)
    (split : g.absent m.selector ∈ m.splits)
    (request : g.request m.selector ∈ m.reads)
    {x : Literal} {count : F} (read : readExpr d traces (cell r.cur g.id) = x.expr)
    (len : x.digits.length = count.val) (countBound : count.val < 2 ^ 28)
    (distance : total params r g.distance = total params r g.index - count)
    (active : total params r g.mask = 1) :
    digit x.digits (total params r g.index).val = (cell r.cur g.value).val := by
  have bitCases : cell r.cur g.bit = 0 ∨ cell r.cur g.bit = 1 := by
    cases witness : g.bitWitness with
    | none =>
      obtain ⟨bit, isBit⟩ := Stuck.bit h (col := g.bit) (zs _ (by simp [DigitSite.zeros, witness]))
      cases bit
      · exact .inl isBit
      · exact .inr isBit
    | some aux =>
      have zero := Stuck.gated_zero h (gate := g.mask) (e := c aux)
        (zs _ (by simp [DigitSite.zeros, witness, on])) active
      have prod := h.poly (e := c g.bit *ₑ (k (-1) +ₑ c g.bit) -ₑ c aux)
        (zs _ (by simp [DigitSite.zeros, witness]))
      simp only [total] at zero prod
      rw [zero] at prod
      grind [babyBear_mul_eq_zero]
  have masked : total params r (g.masked g.bit) = cell r.cur g.bit := by
    by_cases same : g.mask = k 1 <;> simp [DigitSite.masked, same, total, active]
  have copy (j : Nat) (mem : on m.selector (g.masked g.bit -ₑ c j) ∈ m.zeros) :
      cell r.cur j = cell r.cur g.bit := by
    have z := h.poly mem
    change total params r (g.masked g.bit) - cell r.cur j = 0 at z
    rw [masked] at z
    grind
  have auth := copy (g.bit + 1) (zs _ (by simp [DigitSite.zeros]))
  have flag := copy (g.bit + 6) (zs _ (by simp [DigitSite.zeros]))
  have offGate {j : Nat} (off : cell r.cur j = 0) : total params r (g.off j) = 1 := by
    by_cases same : g.mask = k 1
    · simp [DigitSite.off, same, inv, total, off]
    · simp [DigitSite.off, same, minus, total, off, active]
  rcases bitCases with isBit | isBit
  · have bound := h.bound split (by
      change cell r.cur m.selector * total params r (g.off (g.bit + 1)) = 1
      rw [h.live, offGate (auth.trans isBit)]
      decide)
    change (total params r g.distance).val < 2 ^ 28 at bound
    have le := Expressions.le28 countBound bound distance
    have zero := Stuck.gated_zero h (gate := g.off (g.bit + 6)) (e := c g.value)
      (zs _ (by simp [DigitSite.zeros, on])) (offGate (flag.trans isBit))
    change cell r.cur g.value = 0 at zero
    rw [Arithmetic.digit_of_le (len ▸ le), zero]
    rfl
  · have sent := Stuck.gated_request h (gate := c (g.bit + 6))
      (bus := 95) (msg := [c g.id, g.index, c g.value]) request (flag.trans isBit)
    simp only [List.map_cons, List.map_nil, total] at sent
    exact dig sent read

end VLean.K.Judgment.NatLogic
