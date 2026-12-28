import Proof.K.Judgment.NatLogic.Read

set_option autoImplicit false
set_option maxRecDepth 1024
namespace VLean.K.Judgment.NatLogic
open Swirl Core.Arithmetic
open Arithmetic (val_add_lt val_mul_lt val_ofNat)
open LevelNorm (on eq natural)
open Normal (Active tagTests)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {params : Array F} {events : List Event} {r : Frame}

theorem scaleAfter_total (head : Swirl.Expr) (start : Nat) (complement : Bool) :
    ∀ n : Nat, total params r (scaleAfter head start complement n) =
      total params r head + total params r (shiftScale start complement n)
  | 0 => rfl
  | n + 1 => by
    simp only [scaleAfter, shiftScale, total]
    rw [scaleAfter_total head start complement n]
    exact add_assoc _ _ _

private theorem scale_of_tests {start : Nat} {s : Nat} {complement : Bool}
    (tests : ∀ i ≤ 23, cell r.cur (start + 2 * i) = if i = s then 1 else 0) :
    ∀ n ≤ 23, total params r (shiftScale start complement n) =
      if s ≤ n then shiftWeight complement s else 0 := by
  have term (i : Nat) (le : i ≤ 23) : total params r (shiftTerm start complement i) =
      if i = s then shiftWeight complement s else 0 := by
    have test := tests i le
    unfold shiftTerm
    split
    · rename_i h
      have ⟨neg, eq⟩ := Bool.and_eq_true_iff.mp h
      have i0 : i = 0 := beq_iff_eq.mp eq
      have normal : complement = false := by simpa using neg
      subst i
      subst complement
      change cell r.cur start = _
      simp only [Nat.mul_zero, Nat.add_zero] at test
      rw [test]
      split
      · next same => subst s; rfl
      · rfl
    · simp only [total, test]
      split
      · next same => subst i; simp
      · simp
  intro n
  induction n with
  | zero =>
    intro le
    rw [shiftScale, term 0 le]
    by_cases same : s = 0
    · simp [same]
    · have h : ¬ 0 = s := Ne.symm same
      rw [ite_eq_right h]
      simp [same]
  | succ n ih =>
    intro le
    rw [shiftScale, total, ih (by omega), term _ le]
    by_cases h : s ≤ n
    · have unequal : n + 1 ≠ s := by omega
      simp [h, unequal, show s ≤ n + 1 by omega]
    · by_cases same : s = n + 1
      · simp [same]
      · have tooLarge : ¬ s ≤ n + 1 := by omega
        simp [h, Ne.symm same, tooLarge]

private theorem scales (right : Bool) (h : Active params events (shiftStep right) r)
    (small : (cell r.cur 41).val < 24) :
    let start := if right then 78 else 90
    ∀ complement, total params r (shiftScale start complement 23) =
      shiftWeight complement (cell r.cur 41).val := by
  intro start complement
  have tests (i : Nat) (le : i ≤ 23) :
      cell r.cur (start + 2 * i) = if i = (cell r.cur 41).val then 1 else 0 := by
    have t := h.test (value := shiftTest i) (bit := start + 2 * i)
      (inverse := start + 2 * i + 1) (by
        intro z hz
        cases right <;>
          simp only [shiftStep, shiftEquations, List.mem_append, Bool.false_eq_true,
            ite_false, ite_true, start] at hz ⊢
        all_goals
          exact Or.inl (Or.inr (Or.inl (List.mem_flatMap.mpr
            ⟨i, List.mem_range.mpr (by omega), hz⟩))))
    rw [t]
    have value : total params r (shiftTest i) = cell r.cur 41 - ofNat i := by
      unfold shiftTest
      split
      · next z => subst i; simp only [total, show ofNat 0 = (0 : F) from rfl]; grind
      · simp only [total]; grind
    have exactVal : (ofNat i).val = i := val_ofNat (by omega)
    have iffZero : total params r (shiftTest i) = 0 ↔ i = (cell r.cur 41).val := by
      rw [value]
      constructor
      · intro same
        have eq : cell r.cur 41 = ofNat i := by grind
        exact exactVal.symm.trans (congrArg Fin.val eq.symm)
      · intro same
        have eq : cell r.cur 41 = ofNat i := Fin.ext (same.symm.trans exactVal.symm)
        grind
    rw [if_congr iffZero rfl rfl]
  simpa only [ite_eq_left (show (cell r.cur 41).val ≤ 23 by omega)] using
    scale_of_tests (complement := complement) tests 23 (by decide)

private theorem addPart {limb low high factor other : F}
    (lowBound : low.val < factor.val) (highBound : high.val < other.val)
    (product : factor.val * other.val = 16777216) (eq : limb = low + factor * high) :
    limb.val = low.val + factor.val * high.val := by
  have bound : low.val + factor.val * high.val < 16777216 := by
    have le := Nat.mul_le_mul_left factor.val (show high.val + 1 ≤ other.val by omega)
    rw [Nat.mul_succ, product] at le
    omega
  have mul := val_mul_lt (a := factor) (b := high) (by omega)
  rw [eq, val_add_lt (by rw [mul]; omega), mul]

/-- The selected shift row provides exactly the four pieces in the
Core shift-limb certificate. -/
theorem rowLimb (right : Bool) (h : Active params events (shiftStep right) r)
    (small : (cell r.cur 41).val < 24) :
    ShiftLimb (cell r.cur 26).val (cell r.cur 29).val (cell r.cur 32).val
      (cell r.cur 41).val right := by
  let sel := if right then 4 else 3
  let start := if right then 78 else 90
  let lim := if right then 126 else 138
  let s := (cell r.cur 41).val
  let part := shiftScale start (!right) 23
  let other := shiftScale start right 23
  let f := total params r part
  let g := total params r other
  have weightBound (i : Nat) (le : i ≤ 24) : 2 ^ i < 2013265921 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) le) (by decide)
  have bitBound : s ≤ 24 := by omega
  have complementBound : 24 - s ≤ 24 := Nat.sub_le ..
  have fs : f.val = 2 ^ (if right then s else 24 - s) := by
    change (total params r (shiftScale start (!right) 23)).val = _
    rw [scales right h small (!right)]
    cases right
    · exact val_ofNat (weightBound _ complementBound)
    · exact val_ofNat (weightBound _ bitBound)
  have gs : g.val = 2 ^ (if right then 24 - s else s) := by
    change (total params r (shiftScale start right 23)).val = _
    rw [scales right h small right]
    cases right
    · exact val_ofNat (weightBound _ bitBound)
    · exact val_ofNat (weightBound _ complementBound)
  have cap : f.val * g.val = 16777216 := by
    rw [fs, gs, ← Nat.pow_add]
    have exponents : (if right then s else 24 - s) + (if right then 24 - s else s) = 24 := by
      cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    rw [exponents]
  have below {col offset : Nat} {comp : Bool} (kSmall : (cell r.cur col).val < 2 ^ 29)
      (mem : strict (scaleAfter (k (-1) +ₑ minus col) start comp 23) sel (lim + offset) ∈
        (shiftStep right).splits) :
      (cell r.cur col).val < (total params r (shiftScale start comp 23)).val := by
    have range := h.bound mem h.live
    exact strictNat kSmall range (by
      change total params r (scaleAfter _ _ _ _) = _
      rw [scaleAfter_total]
      change (-1 : F) + cell r.cur col * (-1) +
        total params r (shiftScale start comp 23) =
          total params r (shiftScale start comp 23) - cell r.cur col - 1
      generalize total params r (shiftScale start comp 23) = factor
      grind)
  have al := below (col := 17) (offset := 0) (comp := !right)
    (by have b := h.natBound (col := 17) (by cases right <;> decide); omega)
    (by cases right <;> decide)
  have ah := below (col := 14) (offset := 2) (comp := right)
    (by have b := h.natBound (col := 14) (by cases right <;> decide); omega)
    (by cases right <;> decide)
  have bl := below (col := 23) (offset := 5) (comp := !right)
    (by have b := h.natBound (col := 23) (by cases right <;> decide); omega)
    (by cases right <;> decide)
  have bh := below (col := 20) (offset := 7) (comp := right)
    (by have b := h.natBound (col := 20) (by cases right <;> decide); omega)
    (by cases right <;> decide)
  let a := (carryCols right).1
  let b := (carryCols right).2.1
  let out := (carryCols right).2.2
  have prodCol {expr : Swirl.Expr} {col dest : Nat}
      (mem : on (shiftStep right).selector (expr *ₑ c col -ₑ c dest) ∈ (shiftStep right).zeros) :
      cell r.cur dest = total params r expr * cell r.cur col := by
    have z := h.poly mem
    change total params r expr * cell r.cur col - cell r.cur dest = 0 at z
    grind
  have ha := prodCol (expr := part) (col := 14) (dest := a) (by cases right <;> decide)
  have hb := prodCol (expr := part) (col := 20) (dest := b) (by cases right <;> decide)
  change cell r.cur a = f * cell r.cur 14 at ha
  change cell r.cur b = f * cell r.cur 20 at hb
  have da := h.column (col := 26) (rhs := c 17 +ₑ c a) (by cases right <;> decide)
  have db := h.column (col := 29) (rhs := c 23 +ₑ c b) (by cases right <;> decide)
  change cell r.cur 26 = cell r.cur 17 + cell r.cur a at da
  change cell r.cur 29 = cell r.cur 23 + cell r.cur b at db
  rw [ha] at da
  rw [hb] at db
  have dv : (cell r.cur 32).val =
      if right then g.val * (cell r.cur 23).val + (cell r.cur 14).val
      else g.val * (cell r.cur 17).val + (cell r.cur 20).val := by
    have swapped : g.val * f.val = 16777216 := (Nat.mul_comm ..).trans cap
    cases right
    · have hc := prodCol (expr := other) (col := 17) (dest := out) (by decide)
      change cell r.cur out = g * cell r.cur 17 at hc
      have hd := h.column (col := 32) (rhs := c 20 +ₑ c out) (by decide)
      change cell r.cur 32 = cell r.cur 20 + cell r.cur out at hd
      rw [hc] at hd
      have e := addPart (factor := g) (other := f) bh al swapped hd
      simpa only [Bool.false_eq_true, ite_false, Nat.add_comm] using e
    · have hc := prodCol (expr := other) (col := 23) (dest := out) (by decide)
      change cell r.cur out = g * cell r.cur 23 at hc
      have hd := h.column (col := 32) (rhs := c 14 +ₑ c out) (by decide)
      change cell r.cur 32 = cell r.cur 14 + cell r.cur out at hd
      rw [hc] at hd
      have e := addPart (factor := g) (other := f) ah bl swapped hd
      simpa only [ite_true, Nat.add_comm] using e
  have va := addPart (factor := f) (other := g) al ah cap da
  have vb := addPart (factor := f) (other := g) bl bh cap db
  change _ < f.val at al bl
  change _ < g.val at ah bh
  have src : f.val = if right then 2 ^ s else 2 ^ (24 - s) := by
    cases right <;> exact fs
  have dst : g.val = if right then 2 ^ (24 - s) else 2 ^ s := by
    cases right <;> exact gs
  unfold ShiftLimb
  exact ⟨(cell r.cur 17).val, (cell r.cur 14).val, (cell r.cur 23).val, (cell r.cur 20).val,
    src ▸ al, dst ▸ ah, src ▸ va, src ▸ bl, dst ▸ bh, src ▸ vb, dst ▸ dv⟩

end VLean.K.Judgment.NatLogic
