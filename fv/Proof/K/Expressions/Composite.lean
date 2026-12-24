import Proof.K.Expressions.Shape

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl Stores
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

def Bounds (a : Array F) (start : Nat) : Prop :=
  (cell a start).val < 2 ^ 28 ∧ (cell a (start + 1)).val < 2 ^ 28 ∧
    (cell a (start + 2)).val < 2 ^ 28

theorem CheckedRow.fvar_fields {events : List Event} {r : Frame}
    (h : CheckedRow events 2 r) (on : cell r.cur 25 = 1) :
    cell r.cur 13 = 0 ∧ (cell r.cur 14).val = (cell r.cur 10).val + 1 ∧
      cell r.cur 15 = cell r.cur 36 := by
  have xBound := h.splitAt (gate := c 25) (value := c 10) (lo := 26) (hi := 27) (by decide) on
  have fvb := h.equalAt (col := 14) (rhs := k 1 +ₑ c 10) (by decide) on
  exact ⟨h.equalAt (rhs := k 0) (by decide) on,
    (congrArg Fin.val fvb).trans (valAddOne xBound), h.equalAt (rhs := c 36) (by decide) on⟩

theorem CheckedRow.proj_fields {events : List Event} {r : Frame}
    (h : CheckedRow events 3 r) (on : cell r.cur 84 = 1) :
    cell r.cur 13 = cell r.cur 116 ∧ cell r.cur 14 = cell r.cur 117 ∧
      cell r.cur 15 = cell r.cur 118 :=
  ⟨h.equalAt (rhs := c 116) (by decide) on, h.equalAt (rhs := c 117) (by decide) on,
   h.equalAt (rhs := c 118) (by decide) on⟩

theorem CheckedRow.binary_fields {events : List Event} {r : Frame}
    (h : CheckedRow events 2 r)
    (kind : cell r.cur 9 = 4 ∨ cell r.cur 9 = 5 ∨ cell r.cur 9 = 6)
    (left : Bounds r.cur 128) (right : Bounds r.cur 136) :
    let a := cell r.cur
    (a 13).val = max (a 128).val ((a 136).val - (if a 9 = 4 then 0 else 1)) ∧
    (a 14).val = max (a 129).val (a 137).val ∧
    (a 15).val = max (a 130).val (a 138).val := by
  let a := cell r.cur
  obtain ⟨on, binder⟩ := h.binaryGates kind
  have dec := h.zeroAt (poly := .sub (binderGate *ₑ (k 1 +ₑ c 140 *ₑ k (-1))) (c 142))
    (by decide)
  change total #[] r binderGate * (1 + a 140 * (-1)) - a 142 = 0 at dec
  let body := a 136 - a 142
  have bodyVal : body.val = (a 136).val - (if a 9 = 4 then 0 else 1) := by
    change body.val = (a 136).val - (if cell r.cur 9 = 4 then 0 else 1)
    by_cases app : cell r.cur 9 = 4
    · simp only [app, ite_true] at binder ⊢
      rw [binder] at dec
      have zero : a 142 = 0 := by grind
      simp [body, zero]
    · simp only [app, ite_false] at binder ⊢
      have test := h.zeroTestAt (gate := binderGate) (value := c 136) (bit := 140) (inverse := 141)
        (requirements_subset (by decide)) binder
      rw [binder] at dec
      have eq : body = a 136 - (1 - a 140) := by dsimp [body]; grind
      rw [eq]
      exact valPred right.1 test
  have bodyBound : body.val < 2 ^ 28 := by rw [bodyVal]; exact lt_of_le_of_lt (Nat.sub_le ..) right.1
  have lbr := h.maximumAt (gate := binaryGate) (left := a 128) (right := body)
    (bit := 143) (product := 144) (lo := 145) (hi := 146)
    (difference := c 128 +ₑ c 136 *ₑ k (-1) +ₑ c 142)
    (distance := c 144 *ₑ k 2 +ₑ c 128 *ₑ k (-1) +ₑ c 136 +ₑ c 142 *ₑ k (-1))
    (requirements_subset (by decide)) on left.1 bodyBound
    (by simp only [total, body]; grind) (by simp only [total, body]; grind)
  have fvb := h.maximumColsAt (gate := binaryGate) (left := 129) (right := 137) (bit := 147)
    (product := 148) (lo := 149) (hi := 150) (requirements_subset (by decide)) on left.2.1 right.2.1
  have lpb := h.maximumColsAt (gate := binaryGate) (left := 130) (right := 138) (bit := 151)
    (product := 152) (lo := 153) (hi := 154) (requirements_subset (by decide)) on left.2.2 right.2.2
  have lbrEq := h.gatedEq (left := c 13) (right := c 136 +ₑ c 142 *ₑ k (-1) +ₑ c 144) (by decide) on
  have fvbEq := h.gatedEq (left := c 14) (right := c 137 +ₑ c 148) (by decide) on
  have lpbEq := h.gatedEq (left := c 15) (right := c 138 +ₑ c 152) (by decide) on
  have eq : a 13 = body + a 144 := by simp only [total] at lbrEq; dsimp [body]; grind
  exact ⟨(congrArg Fin.val eq).trans (lbr.trans (by rw [bodyVal])),
    (congrArg Fin.val fvbEq).trans fvb, (congrArg Fin.val lpbEq).trans lpb⟩

theorem CheckedRow.let_fields {events : List Event} {r : Frame}
    (h : CheckedRow events 3 r) (on : cell r.cur 25 = 1)
    (type : Bounds r.cur 34) (value : Bounds r.cur 42) (body : Bounds r.cur 52) :
    let a := cell r.cur
    (a 13).val = max (a 34).val (max (a 42).val ((a 52).val - 1)) ∧
    (a 14).val = max (a 35).val (max (a 43).val (a 53).val) ∧
    (a 15).val = max (a 36).val (max (a 44).val (a 54).val) := by
  let a := cell r.cur
  have test := h.zeroTestAt (gate := c 25) (value := c 52) (bit := 56) (inverse := 57)
    (requirements_subset (by decide)) on
  let pred := (-1 : F) + a 52 + a 56
  have predVal : pred.val = (a 52).val - 1 := by
    have eq : pred = a 52 - (1 - a 56) := by dsimp [pred]; grind
    rw [eq]
    exact valPred body.1 test
  have predBound : pred.val < 2 ^ 28 := by rw [predVal]; exact lt_of_le_of_lt (Nat.sub_le ..) body.1
  have tailLbr := h.maximumAt (gate := c 25) (left := a 42) (right := pred)
    (bit := 58) (product := 59) (lo := 60) (hi := 61)
    (difference := k 1 +ₑ c 42 +ₑ c 52 *ₑ k (-1) +ₑ c 56 *ₑ k (-1))
    (distance := k (-1) +ₑ c 59 *ₑ k 2 +ₑ c 42 *ₑ k (-1) +ₑ c 52 +ₑ c 56)
    (requirements_subset (by decide)) on value.1 predBound
    (by simp only [total, pred]; grind) (by simp only [total, pred]; grind)
  have tailFvb := h.maximumColsAt (gate := c 25) (left := 43) (right := 53) (bit := 62)
    (product := 63) (lo := 64) (hi := 65) (requirements_subset (by decide)) on value.2.1 body.2.1
  have tailLpb := h.maximumColsAt (gate := c 25) (left := 44) (right := 54) (bit := 66)
    (product := 67) (lo := 68) (hi := 69) (requirements_subset (by decide)) on value.2.2 body.2.2
  have tailLbrBound : (pred + a 59).val < 2 ^ 28 := by rw [tailLbr]; exact max_lt value.1 predBound
  have tailFvbBound : (a 53 + a 63).val < 2 ^ 28 := by rw [tailFvb]; exact max_lt value.2.1 body.2.1
  have tailLpbBound : (a 54 + a 67).val < 2 ^ 28 := by rw [tailLpb]; exact max_lt value.2.2 body.2.2
  have lbr := h.maximumAt (gate := c 25) (left := a 34) (right := pred + a 59)
    (bit := 70) (product := 71) (lo := 72) (hi := 73)
    (difference := k 1 +ₑ c 34 +ₑ c 52 *ₑ k (-1) +ₑ c 56 *ₑ k (-1) +ₑ c 59 *ₑ k (-1))
    (distance := k (-1) +ₑ c 71 *ₑ k 2 +ₑ c 34 *ₑ k (-1) +ₑ c 52 +ₑ c 56 +ₑ c 59)
    (requirements_subset (by decide)) on type.1 tailLbrBound
    (by simp only [total, pred]; grind) (by simp only [total, pred]; grind)
  have fvb := h.maximumAt (gate := c 25) (left := a 35) (right := a 53 + a 63)
    (bit := 74) (product := 75) (lo := 76) (hi := 77)
    (difference := c 35 +ₑ c 53 *ₑ k (-1) +ₑ c 63 *ₑ k (-1))
    (distance := c 75 *ₑ k 2 +ₑ c 35 *ₑ k (-1) +ₑ c 53 +ₑ c 63)
    (requirements_subset (by decide)) on type.2.1 tailFvbBound
    (by simp only [total]; grind) (by simp only [total]; grind)
  have lpb := h.maximumAt (gate := c 25) (left := a 36) (right := a 54 + a 67)
    (bit := 78) (product := 79) (lo := 80) (hi := 81)
    (difference := c 36 +ₑ c 54 *ₑ k (-1) +ₑ c 67 *ₑ k (-1))
    (distance := c 79 *ₑ k 2 +ₑ c 36 *ₑ k (-1) +ₑ c 54 +ₑ c 67)
    (requirements_subset (by decide)) on type.2.2 tailLpbBound
    (by simp only [total]; grind) (by simp only [total]; grind)
  have lbrEq := h.gatedEq (gate := c 25) (left := c 13)
    (right := k (-1) +ₑ c 52 +ₑ c 56 +ₑ c 59 +ₑ c 71) (by decide) on
  have fvbEq := h.gatedEq (gate := c 25) (left := c 14) (right := c 53 +ₑ c 63 +ₑ c 75) (by decide) on
  have lpbEq := h.gatedEq (gate := c 25) (left := c 15) (right := c 54 +ₑ c 67 +ₑ c 79) (by decide) on
  exact ⟨(congrArg Fin.val lbrEq).trans (lbr.trans (by rw [tailLbr, predVal])),
    (congrArg Fin.val fvbEq).trans (fvb.trans (by rw [tailFvb])),
    (congrArg Fin.val lpbEq).trans (lpb.trans (by rw [tailLpb]))⟩

end VLean.K.Expressions
