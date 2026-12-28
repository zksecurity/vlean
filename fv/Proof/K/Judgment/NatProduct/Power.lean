import Proof.K.Judgment.NatProduct.Product

/-! A unit NatPower request gives the Core derivation of the power of a
literal, by induction on the exponent `lo + hi * 2 ^ 24`. The earlier
request of `nat-power-even` and of `nat-power-odd` has the same base and
half the exponent.

Only `nat-power-zero` reads NAT records. The two halving rows do not
constrain the kinds of their expressions: that the base is a literal comes
from their earlier NatPower request, and that the result is a literal
comes from their NatProduct request, whose providers read the NAT records
of both factors and of the result. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatProduct
open Swirl Core Expressions
open Core.Arithmetic Core.Primitive
open Application (Store)
open LevelNorm (Member Split on eq need natural)
open Normal (Active record)
open Stuck (boolPoly gated)
open Arithmetic (atMost val_add_lt val_mul_lt)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `Rule::natural_power`: the field equations of the halving are equations
of naturals, because every term is below the modulus. The last range check
excludes the exponent zero. -/
theorem powerStep {lo hi p q carry parity : F} {flag odd : Bool}
    (hlo : lo.val ≤ 16777215) (hp : p.val ≤ 16777215) (hhi : hi.val ≤ 255) (hq : q.val ≤ 255)
    (bit : carry = if flag then 1 else 0) (rest : parity = if odd then 1 else 0)
    (low : parity + p * 2 = carry * 16777216 + lo) (high : carry + q * 2 = hi)
    (positive : ((-1 : F) + hi + lo).val < 2 ^ 28) :
    PowerStep lo.val hi.val p.val q.val flag odd := by
  have cv : carry.val = flag.toNat := by rw [bit]; cases flag <;> rfl
  have pv : parity.val = odd.toNat := by rw [rest]; cases odd <;> rfl
  have fl := Bool.toNat_le flag
  have od := Bool.toNat_le odd
  have k2 : (2 : F).val = 2 := rfl
  have k24 : (16777216 : F).val = 16777216 := rfl
  have p2 : (p * 2).val = p.val * 2 := by rw [val_mul_lt (by omega), k2]
  have q2 : (q * 2).val = q.val * 2 := by rw [val_mul_lt (by omega), k2]
  have c24 : (carry * 16777216).val = carry.val * 16777216 := by rw [val_mul_lt (by omega), k24]
  have lowVal := congrArg Fin.val low
  rw [val_add_lt (by omega), val_add_lt (by omega), p2, c24, pv, cv] at lowVal
  have highVal := congrArg Fin.val high
  rw [val_add_lt (by omega), q2, cv] at highVal
  have some : 0 < lo.val + hi.val := by
    rcases Nat.eq_zero_or_pos (lo.val + hi.val) with zero | pos
    · have lz : lo = 0 := Fin.ext (show lo.val = 0 by omega)
      have hz : hi = 0 := Fin.ext (show hi.val = 0 by omega)
      rw [lz, hz] at positive
      exact absurd positive (by decide)
    · exact pos
  have hb : base = 16777216 := rfl
  unfold PowerStep
  rw [hb]
  omega

/-- The earlier exponent of a halving is smaller. -/
theorem powerStep_decreases {lo hi p q : Nat} {carry odd : Bool}
    (step : PowerStep lo hi p q carry odd) : p + q * 16777216 < lo + hi * 16777216 := by
  obtain ⟨_, _, _, _, low, high, positive⟩ := step
  have hb : base = 16777216 := rfl
  rw [hb] at low
  omega

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

/-- A NatPower request: its base and its result are literals in the
relation of the power with the exponent `lo + hi * 2 ^ 24`. -/
theorem power_of_request (store : Store key params pvs heights traces events d)
    (powers : checkPower key = true) (products : checkProduct key = true)
    (prefixes : checkPrefix key = true) (inner : checkInner key = true)
    (literals : Literals.checkInventory key = true) (digits : RecordedDigit d traces events)
    {a lo hi s : F} (sent : ((100, [a, lo, hi, s]), (1 : F)) ∈ events) :
    ∃ x v : Literal, readExpr d traces a = x.expr ∧ readExpr d traces s = v.expr ∧
      NatPower x.digits lo.val hi.val v.digits := by
  suffices ∀ n : Nat, ∀ {lo hi s : F}, lo.val + hi.val * 16777216 = n →
      ((100, [a, lo, hi, s]), (1 : F)) ∈ events →
      ∃ x v : Literal, readExpr d traces a = x.expr ∧ readExpr d traces s = v.expr ∧
        NatPower x.digits lo.val hi.val v.digits from this _ rfl sent
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lo hi s measure sent
    obtain ⟨m, listed, r, h, message⟩ :=
      Normal.provider_of_request store.batch powers (by decide) sent
    simp only [powerMembers, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · simp only [powerZero, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      obtain ⟨x, lx⟩ := read h store literals digits (start := 18) (by decide) (by decide)
      obtain ⟨v, lv⟩ := read h store literals digits (start := 27) (by decide) (by decide)
      have one : cell r.cur 29 = 1 := h.column (rhs := k 1) (by decide)
      have request := h.request (bus := 95) (message := [c 27, k 0, k 1]) (by decide)
      simp only [List.map_cons, List.map_nil, total] at request
      have limb : digit v.digits (0 : F).val = (1 : F).val := lv.limb request
      exact ⟨x, v, lx.expr, lv.expr,
        .nat_power_zero _ (lv.length.trans (congrArg Fin.val one)) limb⟩
    · simp only [powerEven, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have bound (col low : Nat) (n : F) (split : atMost 8 col n low ∈ powerEven.splits)
          (limbs : natural 8 col ∈ powerEven.splits) : (cell r.cur col).val ≤ n.val :=
        Arithmetic.atMost_le h split (h.natBound limbs)
      obtain ⟨flag, isBit⟩ := Stuck.bit h (col := 27) (by decide)
      have low := h.poly (e := c 39 *ₑ k 2 -ₑ (c 27 *ₑ k 16777216 +ₑ c 33)) (by decide)
      have high := h.poly (e := c 27 +ₑ c 36 *ₑ k 2 -ₑ c 30) (by decide)
      simp only [total] at low high
      have step : PowerStep (cell r.cur 33).val (cell r.cur 30).val (cell r.cur 39).val
          (cell r.cur 36).val flag false :=
        powerStep (parity := 0) (bound 33 60 16777215 (by decide) (by decide))
          (bound 39 62 16777215 (by decide) (by decide)) (bound 30 64 255 (by decide) (by decide))
          (bound 36 66 255 (by decide) (by decide)) isBit rfl (by grind) (by grind)
          (h.bound (s := ⟨c 8, k (-1) +ₑ c 30 +ₑ c 33, 68, 69⟩) (by decide) h.live)
      have prior := h.request (bus := 100) (message := [c 18, c 39, c 36, c 42]) (by decide)
      simp only [List.map_cons, List.map_nil, total] at prior
      obtain ⟨x, u, ex, eu, earlier⟩ :=
        ih _ (by rw [← measure]; exact powerStep_decreases step) rfl prior
      have squared := h.request (bus := 97) (message := [c 42, c 42, c 51]) (by decide)
      simp only [List.map_cons, List.map_nil, total] at squared
      obtain ⟨u₁, u₂, v, eu₁, eu₂, ev, square⟩ :=
        product_of_request store products prefixes inner literals digits squared
      obtain rfl := Arithmetic.literal_eq (eu.symm.trans eu₁)
      obtain rfl := Arithmetic.literal_eq (eu.symm.trans eu₂)
      exact ⟨x, v, ex, ev, .nat_power_even _ _ _ _ flag _ _ step earlier square⟩
    · simp only [powerOdd, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have bound (col low : Nat) (n : F) (split : atMost 9 col n low ∈ powerOdd.splits)
          (limbs : natural 9 col ∈ powerOdd.splits) : (cell r.cur col).val ≤ n.val :=
        Arithmetic.atMost_le h split (h.natBound limbs)
      obtain ⟨flag, isBit⟩ := Stuck.bit h (col := 27) (by decide)
      have low := h.poly (e := k 1 +ₑ c 39 *ₑ k 2 -ₑ (c 27 *ₑ k 16777216 +ₑ c 33)) (by decide)
      have high := h.poly (e := c 27 +ₑ c 36 *ₑ k 2 -ₑ c 30) (by decide)
      simp only [total] at low high
      have step : PowerStep (cell r.cur 33).val (cell r.cur 30).val (cell r.cur 39).val
          (cell r.cur 36).val flag true :=
        powerStep (parity := 1) (bound 33 69 16777215 (by decide) (by decide))
          (bound 39 71 16777215 (by decide) (by decide)) (bound 30 73 255 (by decide) (by decide))
          (bound 36 75 255 (by decide) (by decide)) isBit rfl (by grind) (by grind)
          (h.bound (s := ⟨c 9, k (-1) +ₑ c 30 +ₑ c 33, 77, 78⟩) (by decide) h.live)
      have prior := h.request (bus := 100) (message := [c 18, c 39, c 36, c 51]) (by decide)
      simp only [List.map_cons, List.map_nil, total] at prior
      obtain ⟨x, u, ex, eu, earlier⟩ :=
        ih _ (by rw [← measure]; exact powerStep_decreases step) rfl prior
      have squared := h.request (bus := 97) (message := [c 51, c 51, c 42]) (by decide)
      simp only [List.map_cons, List.map_nil, total] at squared
      obtain ⟨u₁, u₂, sq, eu₁, eu₂, esq, square⟩ :=
        product_of_request store products prefixes inner literals digits squared
      obtain rfl := Arithmetic.literal_eq (eu.symm.trans eu₁)
      obtain rfl := Arithmetic.literal_eq (eu.symm.trans eu₂)
      have last := h.request (bus := 97) (message := [c 42, c 18, c 60]) (by decide)
      simp only [List.map_cons, List.map_nil, total] at last
      obtain ⟨sq', x', v, esq', ex', ev, product⟩ :=
        product_of_request store products prefixes inner literals digits last
      obtain rfl := Arithmetic.literal_eq (esq.symm.trans esq')
      obtain rfl := Arithmetic.literal_eq (ex.symm.trans ex')
      exact ⟨x, v, ex, ev, .nat_power_odd _ _ _ _ flag _ _ _ step earlier square product⟩

end VLean.K.Judgment.NatProduct
