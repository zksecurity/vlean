import Proof.K.Judgment.NatProduct.Rows

/-! A unit NatProductInner request gives the Core derivation of the inner
loop of a product, by induction on its index. The earlier request of
`nat-product-inner-step` has the same three literals and limb and an index
one smaller. Both providers read the NAT records of the three
identifiers, so the request states that they are literals. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatProduct
open Swirl Core Expressions
open Core.Arithmetic Core.Primitive
open Application (Store)
open LevelNorm (Member Split on eq need natural)
open Normal (Active record)
open Stuck (boolPoly gated)
open Arithmetic (atMost le_of_range digit_lt digit_of_le)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

/-- The limb of `u` in `nat-product-inner-step`: zero at the index zero,
and the limb at the earlier index otherwise. -/
private theorem earlier (h : Active params events innerStep r) {w : Literal}
    (lit : Read d traces events r 69 w) :
    (if (cell r.cur 63).val = 0 then 0 else digit w.digits ((cell r.cur 63).val - 1)) =
      (cell r.cur 57).val := by
  have test := h.test (value := c 63) (bit := 89) (inverse := 90) (by decide)
  have first : cell r.cur 89 = cell r.cur 91 := h.column (rhs := c 91) (by decide)
  have live : cell r.cur 3 = 1 := h.live
  by_cases zero : cell r.cur 63 = 0
  · have flag : total params r (c 91) = 1 := by
      have value : total params r (c 63) = 0 := zero
      change cell r.cur 91 = 1
      rw [← first, test, ite_eq_left value]
    have none : cell r.cur 57 = 0 := Stuck.gated_zero h (gate := c 91) (e := c 57) (by decide) flag
    rw [none, zero]
    rfl
  · have index : (cell r.cur 63).val ≠ 0 := fun eq => zero (Fin.ext eq)
    have flag : cell r.cur 91 = 0 := by
      have value : ¬total params r (c 63) = 0 := zero
      rw [← first, test, ite_eq_right value]
    have later : total params r innerLater = 1 := by
      simp only [innerLater, total, flag]
      decide
    have square : cell r.cur 286 = 0 :=
      Stuck.gated_zero h (gate := innerLater) (e := c 286) (by decide) later
    have isBit := h.poly (e := c 92 *ₑ (k (-1) +ₑ c 92) -ₑ c 286) (by decide)
    have less := h.poly (e := innerLater *ₑ c 92 -ₑ c 93) (by decide)
    have gate := h.poly (e := innerLater *ₑ c 92 -ₑ c 98) (by decide)
    simp only [total, square] at isBit
    simp only [total, later] at less gate
    have copy : cell r.cur 93 = cell r.cur 92 := by grind
    have sends : cell r.cur 98 = cell r.cur 92 := by grind
    rw [ite_eq_right index]
    rcases (babyBear_mul_eq_zero _ _).mp (show cell r.cur 92 * ((-1 : F) + cell r.cur 92) = 0 by
      grind) with off | on
    · have range := h.bound (s := innerLimbUSplit) (by decide) (by
        simp only [innerLimbUSplit, innerLater, total, live, flag, copy, off]
        decide)
      have count : (cell r.cur 71).val < 2 ^ 28 := lit.bound
      have short : (cell r.cur 71).val ≤ ((-1 : F) + cell r.cur 63).val :=
        le_of_range (by omega)
          (show total params r innerLimbUSplit.value = ((-1 : F) + cell r.cur 63) - cell r.cur 71 by
            simp only [innerLimbUSplit, total]
            grind)
      rw [val_pred zero] at short
      have none : cell r.cur 57 = 0 :=
        Stuck.gated_zero h (gate := innerLater +ₑ c 98 *ₑ k (-1)) (e := c 57) (by decide) (by
          simp only [innerLater, total, flag, sends, off]
          decide)
      rw [none, digit_of_le (lit.length ▸ short)]
      rfl
    · have one : cell r.cur 92 = 1 := by grind
      have request := Stuck.gated_request h (gate := c 98) (bus := 95)
        (msg := [c 69, k (-1) +ₑ c 63, c 57]) (by decide) (by simp only [total, sends, one])
      simp only [List.map_cons, List.map_nil, total] at request
      have limb := lit.limb request
      rwa [val_pred zero] at limb

/-- A NatProductInner request: its three identifiers are literals in the
relation of the inner loop of a product. -/
theorem inner_of_request (store : Store key params pvs heights traces events d)
    (inventory : checkInner key = true) (literals : Literals.checkInventory key = true)
    (digits : RecordedDigit d traces events) {b u v da len next : F}
    (sent : ((104, [b, u, v, da, len, next]), (1 : F)) ∈ events) :
    ∃ y w z : Literal, readExpr d traces b = y.expr ∧ readExpr d traces u = w.expr ∧
      readExpr d traces v = z.expr ∧
      NatProductInner y.digits w.digits z.digits da.val len.val next.val := by
  suffices ∀ n : Nat, ∀ {len next : F}, len.val = n →
      ((104, [b, u, v, da, len, next]), (1 : F)) ∈ events →
      ∃ y w z : Literal, readExpr d traces b = y.expr ∧ readExpr d traces u = w.expr ∧
        readExpr d traces v = z.expr ∧
        NatProductInner y.digits w.digits z.digits da.val n next.val from this _ rfl sent
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro len next lenEq sent
    obtain ⟨m, listed, r, h, message⟩ :=
      Normal.provider_of_request store.batch inventory (by decide) sent
    simp only [innerMembers, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · simp only [innerStart, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      obtain ⟨y, ly⟩ := read h store literals digits (start := 18) (by decide) (by decide)
      obtain ⟨w, lw⟩ := read h store literals digits (start := 30) (by decide) (by decide)
      obtain ⟨z, lz⟩ := read h store literals digits (start := 39) (by decide) (by decide)
      have small : (cell r.cur 27).val ≤ 16777215 :=
        Arithmetic.atMost_le h (col := 27) (n := 16777215) (low := 48) (by decide)
          (h.natBound (by decide))
      subst lenEq
      exact ⟨y, w, z, ly.expr, lw.expr, lz.expr,
        .nat_product_inner_start (show (cell r.cur 27).val < 16777216 by omega)⟩
    · simp only [innerStep, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      have index : (cell r.cur 63).val < 2 ^ 28 := h.natBound (by decide)
      have succ := valAddOne index
      have prior := h.request (bus := 104) (message := [c 24, c 69, c 78, c 51, c 63, c 42])
        (by decide)
      simp only [List.map_cons, List.map_nil, total] at prior
      obtain ⟨y, w, z, ey, ew, ez, loop⟩ := ih (cell r.cur 63).val (by omega) rfl prior
      obtain ⟨y', ly⟩ := read h store literals digits (start := 24) (by decide) (by decide)
      obtain ⟨w', lw⟩ := read h store literals digits (start := 69) (by decide) (by decide)
      obtain ⟨z', lz⟩ := read h store literals digits (start := 78) (by decide) (by decide)
      obtain rfl := ly.unique ey
      obtain rfl := lw.unique ew
      obtain rfl := lz.unique ez
      have db : digit y'.digits (cell r.cur 63).val = (cell r.cur 54).val :=
        ly.at h (g := innerLimbB) rfl (by simp only [innerLimbB, total]; grind)
          (by decide) (by decide) (by decide)
      have dv : digit z'.digits (cell r.cur 63).val = (cell r.cur 60).val :=
        lz.at h (g := innerLimbV) rfl (by simp only [innerLimbV, total]; grind)
          (by decide) (by decide) (by decide)
      have du := earlier h lw
      have bound (col low : Nat) (n : F) (split : atMost 3 col n low ∈ innerStep.splits)
          (limbs : natural 3 col ∈ innerStep.splits) : (cell r.cur col).val ≤ n.val :=
        Arithmetic.atMost_le h split (h.natBound limbs)
      have small : (cell r.cur 51).val ≤ 16777215 := bound 51 87 16777215 (by decide) (by decide)
      have limb : MultiplyLimb (cell r.cur 51).val (cell r.cur 54).val (cell r.cur 60).val
          (cell r.cur 57).val (cell r.cur 42).val (cell r.cur 66).val :=
        multiplyLimb (al := cell r.cur 21) (ah := cell r.cur 18) (bl := cell r.cur 36)
          (bh := cell r.cur 33) (lo := cell r.cur 48) (hi := cell r.cur 45)
          (bridge := cell r.cur 39) (cross1 := cell r.cur 131) (cross2 := cell r.cur 132)
          (low := cell r.cur 133) (high := cell r.cur 134)
          (bound 21 113 4095 (by decide) (by decide)) (bound 18 115 4095 (by decide) (by decide))
          (bound 36 117 4095 (by decide) (by decide)) (bound 33 119 4095 (by decide) (by decide))
          (bound 48 121 4095 (by decide) (by decide)) (bound 45 123 8191 (by decide) (by decide))
          (bound 39 125 3 (by decide) (by decide))
          (bound 42 127 16777215 (by decide) (by decide))
          (bound 66 129 16777215 (by decide) (by decide))
          (by rw [← du]; split <;> first | decide | exact digit_lt _ _)
          (by rw [← dv]; exact digit_lt _ _)
          (h.column (rhs := c 18 *ₑ k 4096 +ₑ c 21) (by decide))
          (h.column (rhs := c 33 *ₑ k 4096 +ₑ c 36) (by decide))
          (eq_of_sub (h.poly (e := c 21 *ₑ c 33 -ₑ c 131) (by decide)))
          (eq_of_sub (h.poly (e := c 18 *ₑ c 36 -ₑ c 132) (by decide)))
          (eq_of_sub (h.poly (e := c 131 +ₑ c 132 -ₑ (c 45 *ₑ k 4096 +ₑ c 48)) (by decide)))
          (eq_of_sub (h.poly (e := c 21 *ₑ c 36 -ₑ c 133) (by decide)))
          (eq_of_sub (h.poly (e := c 18 *ₑ c 33 -ₑ c 134) (by decide)))
          (eq_of_sub (h.poly (e := c 42 +ₑ c 48 *ₑ k 4096 +ₑ c 57 +ₑ c 133 -ₑ
            (c 39 *ₑ k 16777216 +ₑ c 60)) (by decide)))
          (h.column (rhs := c 39 +ₑ c 45 +ₑ c 134) (by decide))
      rw [← db, ← dv, ← du] at limb
      refine ⟨y', w', z', ey, ew, ez, ?_⟩
      rw [← lenEq, succ]
      exact .nat_product_inner_step _ _ _ (show (cell r.cur 51).val < 16777216 by omega) loop limb

end VLean.K.Judgment.NatProduct
