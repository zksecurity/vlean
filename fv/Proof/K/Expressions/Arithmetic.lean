import Proof.K.Expressions.Air

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl Stores
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

theorem indexExpr_value (arity : Fin 4) (r : Frame) :
    total #[] r (Store.expr arity).indexExpr = (Store.expr arity).index (cell r.cur 1) := by
  by_cases z : arity.val = 0 <;> simp [Store.indexExpr, Store.index, z, total, show ofNat 0 = 0 from rfl]

theorem CheckedRow.indexBound {events : List Event} {arity : Fin 4} {r : Frame}
    (h : CheckedRow events arity r) : ((Store.expr arity).index (cell r.cur 1)).val < 2 ^ 28 := by
  rw [← indexExpr_value]
  exact h.splitAt (gate := c 0) (value := (Store.expr arity).indexExpr) (lo := 7) (hi := 8)
    (by simp [requirements, common]) h.live

theorem CheckedRow.gatedZero {events : List Event} {arity : Fin 4} {r : Frame}
    (h : CheckedRow events arity r) {gate poly : Swirl.Expr}
    (mem : .zero (gate *ₑ poly) ∈ requirements arity) (active : total #[] r gate = 1) :
    total #[] r poly = 0 := by
  simpa only [total, active, Fin.one_mul] using h.zeroAt mem

theorem CheckedRow.gatedEq {events : List Event} {arity : Fin 4} {r : Frame}
    (h : CheckedRow events arity r) {gate left right : Swirl.Expr}
    (mem : .zero (gate *ₑ (left -ₑ right)) ∈ requirements arity) (active : total #[] r gate = 1) :
    total #[] r left = total #[] r right := by
  have eq := h.gatedZero mem active
  simp only [total] at eq
  grind

theorem CheckedRow.equalAt {events : List Event} {arity : Fin 4} {r : Frame}
    (h : CheckedRow events arity r) {gate col : Nat} {rhs : Swirl.Expr}
    (mem : equalWhen gate col rhs ∈ requirements arity) (active : cell r.cur gate = 1) :
    cell r.cur col = total #[] r rhs := by
  by_cases z : rhs = k 0
  · subst rhs
    exact h.gatedZero (gate := c gate) (poly := c col) (by simpa [equalWhen] using mem) active
  · exact h.gatedEq (gate := c gate) (left := c col) (by simpa [equalWhen, z] using mem) active

theorem CheckedRow.zeroTestAt {events : List Event} {arity : Fin 4} {r : Frame}
    (h : CheckedRow events arity r) {gate value : Swirl.Expr} {bit inverse : Nat}
    (mem : ∀ req ∈ zeroTest gate value bit inverse, req ∈ requirements arity)
    (active : total #[] r gate = 1) :
    (total #[] r value = 0 → cell r.cur bit = 1) ∧
    (total #[] r value ≠ 0 → cell r.cur bit = 0) := by
  have prod := h.gatedZero (mem (.zero (gate *ₑ (value *ₑ c bit))) (by simp [zeroTest])) active
  have inv := h.gatedEq (mem (.zero (gate *ₑ (value *ₑ c inverse -ₑ (k 1 +ₑ c bit *ₑ k (-1)))))
    (by simp [zeroTest])) active
  simp only [total] at prod inv
  refine ⟨?_, fun ne => ((babyBear_mul_eq_zero _ _).mp prod).resolve_left ne⟩
  intro eq
  rw [eq] at inv
  grind

theorem valAddOne {x : F} (hx : x.val < 2 ^ 28) : ((1 : F) + x).val = x.val + 1 := by
  rw [Fin.val_add]
  change (1 + x.val) % 2013265921 = x.val + 1
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem le28 {left right diff : F}
    (leftBound : left.val < 2 ^ 28) (diffBound : diff.val < 2 ^ 28)
    (eq : diff = right - left) : left.val ≤ right.val := by
  have sum : left + diff = right := by grind
  have val := congrArg Fin.val sum
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : left.val + diff.val < 2013265921)] at val
  omega

theorem valPred {x zero : F} (hx : x.val < 2 ^ 28)
    (test : (x = 0 → zero = 1) ∧ (x ≠ 0 → zero = 0)) :
    (x - (1 - zero)).val = x.val - 1 := by
  by_cases z : x = 0
  · rw [test.1 z, z]
    decide
  · rw [test.2 z]
    have pos : 0 < x.val := by
      exact Nat.pos_of_ne_zero (fun eq => z (Fin.ext eq))
    let pred : F := ⟨x.val - 1, by omega⟩
    have eq : (1 : F) + pred = x := Fin.ext (by
      rw [valAddOne (x := pred) (by change x.val - 1 < 2 ^ 28; omega)]
      change x.val - 1 + 1 = x.val
      omega)
    have sub : x - (1 - (0 : F)) = pred := by grind
    rw [sub]

theorem CheckedRow.maximumAt {events : List Event} {arity : Fin 4} {r : Frame}
    (h : CheckedRow events arity r) {gate difference distance : Swirl.Expr}
    {bit product lo hi : Nat} {left right : F}
    (mem : ∀ req ∈ maximum gate bit product lo hi difference distance, req ∈ requirements arity)
    (active : total #[] r gate = 1)
    (leftBound : left.val < 2 ^ 28) (rightBound : right.val < 2 ^ 28)
    (differenceEq : total #[] r difference = left - right)
    (distanceEq : total #[] r distance = cell r.cur product * 2 - (left - right)) :
    (right + cell r.cur product).val = max left.val right.val := by
  have bitZero := h.gatedZero (mem (.zero (gate *ₑ (c bit *ₑ (k (-1) +ₑ c bit))))
    (by simp [maximum])) active
  have bitCases : cell r.cur bit = 0 ∨ cell r.cur bit = 1 := babyBear_bit _ (by
    simp only [total] at bitZero
    have eq : (-1 : F) + cell r.cur bit = cell r.cur bit - 1 := by grind
    rwa [eq] at bitZero)
  have productZero := h.zeroAt (mem (.zero (c bit *ₑ difference -ₑ c product)) (by simp [maximum]))
  change cell r.cur bit * total #[] r difference - cell r.cur product = 0 at productZero
  rw [differenceEq] at productZero
  have productEq : cell r.cur product = cell r.cur bit * (left - right) := by grind
  have dist := h.splitAt (mem (.split gate distance lo hi) (by simp [maximum])) active
  rcases bitCases with bitOff | bitOn
  · have off : cell r.cur product = 0 := by rw [productEq, bitOff]; grind
    have diff : total #[] r distance = right - left := by rw [distanceEq, off]; grind
    have le := le28 leftBound dist diff
    simpa [off, max_eq_right le]
  · have on : cell r.cur product = left - right := by rw [productEq, bitOn]; grind
    have diff : total #[] r distance = left - right := by rw [distanceEq, on]; grind
    have le := le28 rightBound dist diff
    have eq : right + cell r.cur product = left := by rw [on]; grind
    rw [eq, max_eq_left le]

theorem CheckedRow.maximumColsAt {events : List Event} {arity : Fin 4} {r : Frame}
    (h : CheckedRow events arity r) {gate : Swirl.Expr} {left right bit product lo hi : Nat}
    (mem : ∀ req ∈ maximumCols gate left right bit product lo hi, req ∈ requirements arity)
    (active : total #[] r gate = 1)
    (leftBound : (cell r.cur left).val < 2 ^ 28) (rightBound : (cell r.cur right).val < 2 ^ 28) :
    (cell r.cur right + cell r.cur product).val = max (cell r.cur left).val (cell r.cur right).val :=
  h.maximumAt mem active leftBound rightBound (by simp only [total]; grind)
    (by simp only [total]; grind)

end VLean.K.Expressions
