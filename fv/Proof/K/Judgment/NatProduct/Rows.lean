import Proof.K.Judgment.NatProduct.Inventory
import Proof.K.Judgment.Arithmetic.Premises
import Proof.K.Judgment.Arithmetic.Canonical

/-! What a selected row of a product or power helper states about the
literals it reads, their limbs and its range checks, and the arithmetic
that lifts the field equations of `Rule::multiply_limb` to naturals. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatProduct
open Swirl Core Expressions
open Core.Arithmetic Core.Primitive
open Application (Store)
open LevelNorm (Member Split on eq need natural)
open Normal (Active record)
open Stuck (boolPoly gated)
open Arithmetic (atMost)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The NatDigit unit property, as the field `digit` of `Arithmetic.Reads`
states it: a unit request on bus 95 names the limb at its position of the
literal that the batch reads at its identifier. -/
def ReadsDigit (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {id pos value : F} {x : Literal}, ((95, [id, pos, value]), (1 : F)) ∈ events →
    readExpr d traces id = x.expr → digit x.digits pos.val = value.val

/-- The NatDigit unit property at the identifiers that have a unit NAT
record. This is all that the product and power helpers use: each of their
rows that sends a NatDigit request also reads the NAT record of its
identifier. -/
def RecordedDigit (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {id count y z l f p ax pos value : F} {x : Literal},
    ((3, [id, 9, count, y, z, l, f, p, ax]), (1 : F)) ∈ events →
    ((95, [id, pos, value]), (1 : F)) ∈ events →
    readExpr d traces id = x.expr → digit x.digits pos.val = value.val

theorem ReadsDigit.recorded {d : Decoders} {traces : List (Option Trace)} {events : List Event}
    (digits : ReadsDigit d traces events) : RecordedDigit d traces events :=
  fun _ sent read => digits sent read

/-- A range checked difference orders its operands. The left operand may
be `2 ^ 28` itself. -/
theorem le_of_range {left right diff : F} (leftBound : left.val ≤ 2 ^ 28)
    (diffBound : diff.val < 2 ^ 28) (eq : diff = right - left) : left.val ≤ right.val := by
  have sum : left + diff = right := by grind
  have val := congrArg Fin.val sum
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : left.val + diff.val < 2013265921)] at val
  omega

theorem eq_of_sub {x y : F} (zero : x - y = 0) : x = y := by grind

theorem val_add {x y : F} (small : x.val + y.val < 2013265921) : (x + y).val = x.val + y.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt small]

theorem val_mul {x y : F} (small : x.val * y.val < 2013265921) : (x * y).val = x.val * y.val := by
  rw [Fin.val_mul, Nat.mod_eq_of_lt small]

/-- The predecessor of a nonzero field element. -/
theorem val_pred {x : F} (nonzero : x ≠ 0) : ((-1 : F) + x).val = x.val - 1 := by
  have positive : 0 < x.val := Nat.pos_of_ne_zero fun zero => nonzero (Fin.ext zero)
  have bound := x.isLt
  have sum : (1 : F) + ((-1 : F) + x) = x := by grind
  have val := congrArg Fin.val sum
  have one : (1 : F).val = 1 := rfl
  have small := ((-1 : F) + x).isLt
  rw [Fin.val_add, one] at val
  rcases Nat.lt_or_ge (1 + ((-1 : F) + x).val) 2013265921 with fits | wraps
  · rw [Nat.mod_eq_of_lt fits] at val
    omega
  · have exact : 1 + ((-1 : F) + x).val = 2013265921 := by omega
    rw [exact, Nat.mod_self] at val
    omega

/-- A limb is below the base, and the limb past the end of a literal is
zero. -/
theorem digit_lt (xs : Digits) (i : Nat) : digit xs i < 16777216 := (xs[i]?.getD 0).isLt

theorem digit_of_le {xs : Digits} {i : Nat} (past : xs.length ≤ i) : digit xs i = 0 := by
  unfold digit
  rw [List.getElem?_eq_none past]
  rfl

/-- `Rule::multiply_limb`: the field equations of the split product are
equations of naturals, because every term is below the modulus. -/
theorem multiplyLimb {al ah bl bh lo hi bridge da db dv u carry next cross1 cross2 low high : F}
    (hal : al.val ≤ 4095) (hah : ah.val ≤ 4095) (hbl : bl.val ≤ 4095) (hbh : bh.val ≤ 4095)
    (hlo : lo.val ≤ 4095) (hhi : hi.val ≤ 8191) (hbridge : bridge.val ≤ 3)
    (hcarry : carry.val ≤ 16777215) (hnext : next.val ≤ 16777215)
    (hu : u.val < 16777216) (hdv : dv.val < 16777216)
    (eda : da = ah * 4096 + al) (edb : db = bh * 4096 + bl)
    (e1 : al * bh = cross1) (e2 : ah * bl = cross2)
    (ecross : cross1 + cross2 = hi * 4096 + lo)
    (elow : al * bl = low) (ehigh : ah * bh = high)
    (esum : carry + lo * 4096 + u + low = bridge * 16777216 + dv)
    (enext : next = bridge + hi + high) :
    MultiplyLimb da.val db.val dv.val u.val carry.val next.val := by
  have b1 : al.val * bh.val ≤ 4095 * 4095 := Nat.mul_le_mul hal hbh
  have b2 : ah.val * bl.val ≤ 4095 * 4095 := Nat.mul_le_mul hah hbl
  have b3 : al.val * bl.val ≤ 4095 * 4095 := Nat.mul_le_mul hal hbl
  have b4 : ah.val * bh.val ≤ 4095 * 4095 := Nat.mul_le_mul hah hbh
  have hb : base = 16777216 := rfl
  have k12 : (4096 : F).val = 4096 := rfl
  have k24 : (16777216 : F).val = 16777216 := rfl
  have v1 : cross1.val = al.val * bh.val := by rw [← e1, val_mul (by omega)]
  have v2 : cross2.val = ah.val * bl.val := by rw [← e2, val_mul (by omega)]
  have v3 : low.val = al.val * bl.val := by rw [← elow, val_mul (by omega)]
  have v4 : high.val = ah.val * bh.val := by rw [← ehigh, val_mul (by omega)]
  have ah12 : (ah * 4096).val = ah.val * 4096 := by rw [val_mul (by omega), k12]
  have bh12 : (bh * 4096).val = bh.val * 4096 := by rw [val_mul (by omega), k12]
  have hi12 : (hi * 4096).val = hi.val * 4096 := by rw [val_mul (by omega), k12]
  have lo12 : (lo * 4096).val = lo.val * 4096 := by rw [val_mul (by omega), k12]
  have br24 : (bridge * 16777216).val = bridge.val * 16777216 := by rw [val_mul (by omega), k24]
  refine ⟨al.val, ah.val, bl.val, bh.val, lo.val, hi.val, bridge.val, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eda, val_add (by omega), ah12]; omega
  · rw [edb, val_add (by omega), bh12]; omega
  · have val := congrArg Fin.val ecross
    rw [val_add (by omega), val_add (by omega), hi12, v1, v2] at val
    omega
  · have val := congrArg Fin.val esum
    rw [val_add (by rw [val_add (by rw [val_add (by omega)]; omega)]; rw [val_add (by omega)]; omega),
      val_add (by rw [val_add (by omega)]; omega), val_add (by omega), val_add (by omega),
      lo12, br24, v3] at val
    change _ = dv.val + bridge.val * 16777216
    omega
  · rw [enext, val_add (by rw [val_add (by omega)]; omega), val_add (by omega), v4]
    omega

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : Member}

/-- What a row states about the literal whose NAT record it reads at the
column `start`: the expression at the identifier, the limb count in the
record, and the limbs that NatDigit requests name at the identifier. -/
structure Read (d : Decoders) (traces : List (Option Trace)) (events : List Event) (r : Frame)
    (start : Nat) (x : Literal) : Prop where
  expr : readExpr d traces (cell r.cur start) = x.expr
  length : x.digits.length = (cell r.cur (start + 2)).val
  bound : (cell r.cur (start + 2)).val < 2 ^ 28
  limb : ∀ {pos value : F}, ((95, [cell r.cur start, pos, value]), (1 : F)) ∈ events →
    digit x.digits pos.val = value.val

/-- `Rule::literal_length`: a NAT record reads as a canonical literal whose
number of limbs is the count field of the record. -/
theorem read (h : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (literals : Literals.checkInventory key = true) (digits : RecordedDigit d traces events)
    {start : Nat} (sent : literalRead m.selector start ∈ m.reads)
    (kind : literalZero m.selector start ∈ m.zeros) : ∃ x, Read d traces events r start x := by
  obtain ⟨x, expr, length, bound⟩ := Arithmetic.literal h store literals sent kind
  have request := (h.expr sent).fields
  have tag : cell r.cur (start + 1) = 9 := h.column (rhs := k 9) kind
  rw [tag] at request
  exact ⟨x, expr, length, bound, fun sent => digits request sent expr⟩

/-- The literal that a row reads at an identifier is the literal of that
identifier. -/
theorem Read.unique {start : Nat} {x y : Literal} (lit : Read d traces events r start x)
    (other : readExpr d traces (cell r.cur start) = y.expr) : x = y :=
  Arithmetic.literal_eq (lit.expr.symm.trans other)

/-- `Rule::product_digit` under the gate of the row: the column of the
gadget holds the limb of the literal at the index of the gadget, which is
zero past the end. -/
theorem Read.at (h : Active params events m r) {g : Limb} {x : Literal}
    (lit : Read d traces events r g.id x) {index : F}
    (position : total params r g.index = index)
    (weak : total params r g.weak = index - cell r.cur (g.id + 2))
    (zs : ∀ e ∈ g.zeros m.selector, e ∈ m.zeros) (sent : g.request m.selector ∈ m.reads)
    (split : g.split m.selector ∈ m.splits) :
    digit x.digits index.val = (cell r.cur g.value).val := by
  obtain ⟨b, isBit⟩ := Stuck.bit h (col := g.bit) (zs _ (by simp [Limb.zeros]))
  have less : cell r.cur g.bit = cell r.cur (g.bit + 1) :=
    h.column (rhs := c (g.bit + 1)) (zs _ (by simp [Limb.zeros]))
  have gate : cell r.cur g.bit = cell r.cur (g.bit + 6) :=
    h.column (rhs := c (g.bit + 6)) (zs _ (by simp [Limb.zeros]))
  cases b
  · have off : cell r.cur (g.bit + 1) = 0 := less.symm.trans isBit
    have closed : cell r.cur (g.bit + 6) = 0 := gate.symm.trans isBit
    have range := h.bound split (by simp only [Limb.split, total, h.live, off]; decide)
    simp only [Limb.split] at range
    rw [weak] at range
    have short := le_of_range (Nat.le_of_lt lit.bound) range rfl
    have value : cell r.cur g.value = 0 :=
      Stuck.gated_zero h (gate := k 1 +ₑ c (g.bit + 6) *ₑ k (-1)) (e := c g.value)
        (zs _ (by simp [Limb.zeros])) (by simp only [total, closed]; decide)
    rw [value, digit_of_le (lit.length ▸ short)]
    rfl
  · have open_ : total params r (c (g.bit + 6)) = 1 := gate.symm.trans isBit
    have request := Stuck.gated_request h sent open_
    simp only [List.map_cons, List.map_nil, total, position] at request
    exact lit.limb request

/-- `Spec::product_step_maximum`: the first operand plus the product
column is the larger operand. The first operand may be `2 ^ 28` itself. -/
theorem stepMaximum (h : Active params events m r) {g : StepMaximum} {a b : F}
    (zs : ∀ e ∈ g.zeros m.selector, e ∈ m.zeros) (ss : ∀ s ∈ g.splits m.selector, s ∈ m.splits)
    (aBound : a.val ≤ 2 ^ 28) (bBound : b.val < 2 ^ 28)
    (above : total params r g.above = a - b) (below : total params r g.below = b - a) :
    (a + cell r.cur (g.bit + 6)).val = max a.val b.val := by
  obtain ⟨flag, isBit⟩ := Stuck.bit h (col := g.bit) (zs _ (by simp [StepMaximum.zeros]))
  have copy : cell r.cur g.bit = cell r.cur (g.bit + 1) :=
    h.column (rhs := c (g.bit + 1)) (zs _ (by simp [StepMaximum.zeros]))
  have product := h.poly (e := (k 1 +ₑ c (g.bit + 1) *ₑ k (-1)) *ₑ g.below -ₑ c (g.bit + 6))
    (zs _ (by simp [StepMaximum.zeros]))
  simp only [total] at product
  rw [below, ← copy, isBit] at product
  cases flag
  · have range := h.bound (s := ⟨c m.selector *ₑ (k 1 +ₑ c (g.bit + 1) *ₑ k (-1)), g.below,
        g.bit + 4, g.bit + 5⟩) (ss _ (by simp [StepMaximum.splits]))
      (by simp only [total, h.live, ← copy, isBit]; decide)
    simp only at range
    rw [below] at range
    have le := le_of_range aBound range rfl
    have value : cell r.cur (g.bit + 6) = b - a := by grind
    have same : a + (b - a) = b := by grind
    rw [value, same, max_eq_right le]
  · have range := h.bound (s := ⟨c m.selector *ₑ c (g.bit + 1), g.above, g.bit + 2, g.bit + 3⟩)
      (ss _ (by simp [StepMaximum.splits])) (by simp only [total, h.live, ← copy, isBit]; decide)
    simp only at range
    rw [above] at range
    have le := le_of_range (Nat.le_of_lt bBound) range rfl
    have value : cell r.cur (g.bit + 6) = 0 := by grind
    have same : a + 0 = a := by grind
    rw [value, same, max_eq_left le]

end VLean.K.Judgment.NatProduct
