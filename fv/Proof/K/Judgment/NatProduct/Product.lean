import Proof.K.Judgment.NatProduct.Prefix

/-! A unit NatProduct request gives the Core derivation of the product of
two literals. Both providers read the NAT records of the two factors and
of the result, so the request states that the three identifiers are
literals. `nat-product-small` multiplies two single limbs, and
`nat-product-complete` asks for the product prefix from the index zero,
with the factors in the order of its swap bit. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatProduct
open Swirl Core Expressions
open Core.Arithmetic Core.Primitive
open Application (Store)
open LevelNorm (Member Split on eq need natural)
open Normal (Active record)
open Stuck (boolPoly gated)
open Arithmetic (atMost digit_lt)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

/-- `nat-product-small`: the three literals have at most one limb, and
their limbs at the index zero are in the relation of `Rule::multiply_limb`
with no earlier limb and no carries. -/
private theorem small_row (h : Active params events small r) {x y z : Literal}
    (lx : Read d traces events r 18 x) (ly : Read d traces events r 33 y)
    (lz : Read d traces events r 66 z) : NatProduct x.digits y.digits z.digits := by
  have oneA : (cell r.cur 20).val ≤ 1 :=
    Arithmetic.atMost_le h (col := 20) (n := 1) (low := 75) (by decide) lx.bound
  have oneB : (cell r.cur 35).val ≤ 1 :=
    Arithmetic.atMost_le h (col := 35) (n := 1) (low := 84) (by decide) ly.bound
  have oneV : (cell r.cur 68).val ≤ 1 :=
    Arithmetic.atMost_le h (col := 68) (n := 1) (low := 93) (by decide) lz.bound
  have da : digit x.digits (0 : F).val = (cell r.cur 57).val :=
    lx.at h (g := smallLimbA) (index := 0) rfl (by simp only [smallLimbA, total]; grind)
      (by decide) (by decide) (by decide)
  have db : digit y.digits (0 : F).val = (cell r.cur 60).val :=
    ly.at h (g := smallLimbB) (index := 0) rfl (by simp only [smallLimbB, total]; grind)
      (by decide) (by decide) (by decide)
  have dv : digit z.digits (0 : F).val = (cell r.cur 63).val :=
    lz.at h (g := smallLimbV) (index := 0) rfl (by simp only [smallLimbV, total]; grind)
      (by decide) (by decide) (by decide)
  have bound (col low : Nat) (n : F) (split : atMost 4 col n low ∈ small.splits)
      (limbs : natural 4 col ∈ small.splits) : (cell r.cur col).val ≤ n.val :=
    Arithmetic.atMost_le h split (h.natBound limbs)
  have limb : MultiplyLimb (cell r.cur 57).val (cell r.cur 60).val (cell r.cur 63).val
      (0 : F).val (0 : F).val (0 : F).val :=
    multiplyLimb (al := cell r.cur 30) (ah := cell r.cur 27) (bl := cell r.cur 45)
      (bh := cell r.cur 42) (lo := cell r.cur 54) (hi := cell r.cur 51)
      (bridge := cell r.cur 48) (cross1 := cell r.cur 120) (cross2 := cell r.cur 121)
      (low := cell r.cur 122) (high := cell r.cur 123)
      (bound 30 102 4095 (by decide) (by decide)) (bound 27 104 4095 (by decide) (by decide))
      (bound 45 106 4095 (by decide) (by decide)) (bound 42 108 4095 (by decide) (by decide))
      (bound 54 110 4095 (by decide) (by decide)) (bound 51 112 8191 (by decide) (by decide))
      (bound 48 114 3 (by decide) (by decide))
      (by decide) (by decide) (by decide)
      (by rw [← dv]; exact digit_lt _ _)
      (h.column (rhs := c 27 *ₑ k 4096 +ₑ c 30) (by decide))
      (h.column (rhs := c 42 *ₑ k 4096 +ₑ c 45) (by decide))
      (eq_of_sub (h.poly (e := c 30 *ₑ c 42 -ₑ c 120) (by decide)))
      (eq_of_sub (h.poly (e := c 27 *ₑ c 45 -ₑ c 121) (by decide)))
      (eq_of_sub (h.poly (e := c 120 +ₑ c 121 -ₑ (c 51 *ₑ k 4096 +ₑ c 54)) (by decide)))
      (eq_of_sub (h.poly (e := c 30 *ₑ c 45 -ₑ c 122) (by decide)))
      (eq_of_sub (h.poly (e := c 27 *ₑ c 42 -ₑ c 123) (by decide)))
      (by
        have sum := h.poly (e := c 54 *ₑ k 4096 +ₑ c 122 -ₑ (c 48 *ₑ k 16777216 +ₑ c 63))
          (by decide)
        simp only [total] at sum
        grind)
      (by
        have next := h.poly (e := k 0 -ₑ (c 48 +ₑ c 51 +ₑ c 123)) (by decide)
        simp only [total] at next
        grind)
  rw [← da, ← db, ← dv] at limb
  exact .nat_product_small (lx.length ▸ oneA) (ly.length ▸ oneB) (lz.length ▸ oneV) limb

/-- `nat-product-complete`: the product prefix from the index zero, with
the factors in the order of the swap bit. -/
private theorem complete_row (store : Store key params pvs heights traces events d)
    (prefixes : checkPrefix key = true) (inner : checkInner key = true)
    (literals : Literals.checkInventory key = true) (digits : RecordedDigit d traces events)
    (h : Active params events complete r) {x y z : Literal}
    (lx : Read d traces events r 18 x) (ly : Read d traces events r 27 y)
    (lz : Read d traces events r 39 z) : NatProduct x.digits y.digits z.digits := by
  obtain ⟨swap, isBit⟩ := Stuck.bit h (col := 36) (by decide)
  have copy : cell r.cur 36 = cell r.cur 48 := h.column (rhs := c 48) (by decide)
  cases swap
  · have off : cell r.cur 48 = 0 := copy.symm.trans isBit
    have request := Stuck.gated_request h (gate := k 1 +ₑ c 48 *ₑ k (-1)) (bus := 103)
      (msg := [c 18, c 27, k 0, c 39]) (by decide) (by simp only [total, off]; decide)
    simp only [List.map_cons, List.map_nil, total] at request
    obtain ⟨x', y', z', ex, ey, ez, steps⟩ :=
      prefix_of_request store prefixes inner literals digits request
    obtain rfl := lx.unique ex
    obtain rfl := ly.unique ey
    obtain rfl := lz.unique ez
    exact .nat_product_complete false (fun _ => steps) nofun
  · have on : total params r (c 48) = 1 := copy.symm.trans isBit
    have request := Stuck.gated_request h (gate := c 48) (bus := 103)
      (msg := [c 27, c 18, k 0, c 39]) (by decide) on
    simp only [List.map_cons, List.map_nil, total] at request
    obtain ⟨y', x', z', ey, ex, ez, steps⟩ :=
      prefix_of_request store prefixes inner literals digits request
    obtain rfl := lx.unique ex
    obtain rfl := ly.unique ey
    obtain rfl := lz.unique ez
    exact .nat_product_complete true nofun (fun _ => steps)

/-- A NatProduct request: its two factors and its result are literals in
the relation of the product. -/
theorem product_of_request (store : Store key params pvs heights traces events d)
    (products : checkProduct key = true) (prefixes : checkPrefix key = true)
    (inner : checkInner key = true) (literals : Literals.checkInventory key = true)
    (digits : RecordedDigit d traces events) {a b s : F}
    (sent : ((97, [a, b, s]), (1 : F)) ∈ events) :
    ∃ x y v : Literal, readExpr d traces a = x.expr ∧ readExpr d traces b = y.expr ∧
      readExpr d traces s = v.expr ∧ NatProduct x.digits y.digits v.digits := by
  obtain ⟨m, listed, r, h, message⟩ :=
    Normal.provider_of_request store.batch products (by decide) sent
  simp only [productMembers, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · simp only [small, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    obtain ⟨x, lx⟩ := read h store literals digits (start := 18) (by decide) (by decide)
    obtain ⟨y, ly⟩ := read h store literals digits (start := 33) (by decide) (by decide)
    obtain ⟨z, lz⟩ := read h store literals digits (start := 66) (by decide) (by decide)
    exact ⟨x, y, z, lx.expr, ly.expr, lz.expr, small_row h lx ly lz⟩
  · simp only [complete, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    obtain ⟨x, lx⟩ := read h store literals digits (start := 18) (by decide) (by decide)
    obtain ⟨y, ly⟩ := read h store literals digits (start := 27) (by decide) (by decide)
    obtain ⟨z, lz⟩ := read h store literals digits (start := 39) (by decide) (by decide)
    exact ⟨x, y, z, lx.expr, ly.expr, lz.expr,
      complete_row store prefixes inner literals digits h lx ly lz⟩

end VLean.K.Judgment.NatProduct
