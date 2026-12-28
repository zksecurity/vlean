import Proof.K.Expressions.Arithmetic

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl Stores
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub

theorem requirements_subset {xs ys : List Requirement}
    (checked : xs.all (fun req => decide (req ∈ ys)) = true) :
    ∀ req ∈ xs, req ∈ ys :=
  fun req mem => of_decide_eq_true (List.all_eq_true.mp checked req mem)

theorem CheckedRow.gate0 {events : List Event} {r : Frame}
    (h : CheckedRow events 0 r) :
    (cell r.cur 9 = 0 → cell r.cur 25 = 1) ∧ (cell r.cur 9 ≠ 0 → cell r.cur 25 = 0) :=
  h.selectorAt (bit := 23) (inverse := 24) (requirements_subset (by decide))

theorem CheckedRow.kind0 {events : List Event} {r : Frame}
    (h : CheckedRow events 0 r) :
    cell r.cur 9 = 0 := by
  by_contra absent
  have noKind := h.gate0.2 absent
  have recognized := h.zeroAt (poly := .sub (c 25) (c 0)) (by decide)
  simp only [total, noKind, h.live] at recognized
  exact (by decide : ¬ (0 : F) - 1 = 0) recognized

theorem CheckedRow.gate2 {events : List Event} {r : Frame}
    (h : CheckedRow events 1 r) :
    (cell r.cur 9 = 2 → cell r.cur 25 = 1) ∧ (cell r.cur 9 ≠ 2 → cell r.cur 25 = 0) :=
  h.selectorAt (bit := 23) (inverse := 24) (requirements_subset (by decide))

theorem CheckedRow.gate9 {events : List Event} {r : Frame}
    (h : CheckedRow events 1 r) :
    (cell r.cur 9 = 9 → cell r.cur 54 = 1) ∧ (cell r.cur 9 ≠ 9 → cell r.cur 54 = 0) :=
  h.selectorAt (bit := 52) (inverse := 53) (requirements_subset (by decide))

theorem CheckedRow.gate10 {events : List Event} {r : Frame}
    (h : CheckedRow events 1 r) :
    (cell r.cur 9 = 10 → cell r.cur 79 = 1) ∧ (cell r.cur 9 ≠ 10 → cell r.cur 79 = 0) :=
  h.selectorAt (bit := 77) (inverse := 78) (requirements_subset (by decide))

theorem CheckedRow.kind1 {events : List Event} {r : Frame}
    (h : CheckedRow events 1 r) :
    cell r.cur 9 = 2 ∨ cell r.cur 9 = 9 ∨ cell r.cur 9 = 10 := by
  by_contra absent
  have noKind2 := h.gate2.2 (fun eq => absent (by simp [eq]))
  have noKind9 := h.gate9.2 (fun eq => absent (by simp [eq]))
  have noKind10 := h.gate10.2 (fun eq => absent (by simp [eq]))
  have recognized := h.zeroAt (poly := .sub (c 25 +ₑ c 54 +ₑ c 79) (c 0)) (by decide)
  simp only [total, noKind2, noKind9, noKind10, h.live] at recognized
  exact (by decide : ¬ (0 : F) - 1 = 0) (by simp at recognized)

theorem CheckedRow.gate1 {events : List Event} {r : Frame}
    (h : CheckedRow events 2 r) :
    (cell r.cur 9 = 1 → cell r.cur 25 = 1) ∧ (cell r.cur 9 ≠ 1 → cell r.cur 25 = 0) :=
  h.selectorAt (bit := 23) (inverse := 24) (requirements_subset (by decide))

theorem CheckedRow.gate3 {events : List Event} {r : Frame}
    (h : CheckedRow events 2 r) :
    (cell r.cur 9 = 3 → cell r.cur 62 = 1) ∧ (cell r.cur 9 ≠ 3 → cell r.cur 62 = 0) :=
  h.selectorAt (bit := 60) (inverse := 61) (requirements_subset (by decide))

theorem CheckedRow.gate4 {events : List Event} {r : Frame}
    (h : CheckedRow events 2 r) :
    (cell r.cur 9 = 4 → cell r.cur 113 = 1) ∧ (cell r.cur 9 ≠ 4 → cell r.cur 113 = 0) :=
  h.selectorAt (bit := 111) (inverse := 112) (requirements_subset (by decide))

theorem CheckedRow.gate5 {events : List Event} {r : Frame}
    (h : CheckedRow events 2 r) :
    (cell r.cur 9 = 5 → cell r.cur 116 = 1) ∧ (cell r.cur 9 ≠ 5 → cell r.cur 116 = 0) :=
  h.selectorAt (bit := 114) (inverse := 115) (requirements_subset (by decide))

theorem CheckedRow.gate6 {events : List Event} {r : Frame}
    (h : CheckedRow events 2 r) :
    (cell r.cur 9 = 6 → cell r.cur 119 = 1) ∧ (cell r.cur 9 ≠ 6 → cell r.cur 119 = 0) :=
  h.selectorAt (bit := 117) (inverse := 118) (requirements_subset (by decide))

theorem CheckedRow.kind2 {events : List Event} {r : Frame}
    (h : CheckedRow events 2 r) :
    cell r.cur 9 = 1 ∨ cell r.cur 9 = 3 ∨ cell r.cur 9 = 4 ∨ cell r.cur 9 = 5 ∨ cell r.cur 9 = 6 := by
  by_contra absent
  have noKind1 := h.gate1.2 (fun eq => absent (by simp [eq]))
  have noKind3 := h.gate3.2 (fun eq => absent (by simp [eq]))
  have noKind4 := h.gate4.2 (fun eq => absent (by simp [eq]))
  have noKind5 := h.gate5.2 (fun eq => absent (by simp [eq]))
  have noKind6 := h.gate6.2 (fun eq => absent (by simp [eq]))
  have recognized := h.zeroAt (poly := .sub (c 25 +ₑ c 62 +ₑ c 113 +ₑ c 116 +ₑ c 119) (c 0)) (by decide)
  simp only [total, noKind1, noKind3, noKind4, noKind5, noKind6, h.live] at recognized
  exact (by decide : ¬ (0 : F) - 1 = 0) (by simp at recognized)

theorem CheckedRow.gate7 {events : List Event} {r : Frame}
    (h : CheckedRow events 3 r) :
    (cell r.cur 9 = 7 → cell r.cur 25 = 1) ∧ (cell r.cur 9 ≠ 7 → cell r.cur 25 = 0) :=
  h.selectorAt (bit := 23) (inverse := 24) (requirements_subset (by decide))

theorem CheckedRow.gate8 {events : List Event} {r : Frame}
    (h : CheckedRow events 3 r) :
    (cell r.cur 9 = 8 → cell r.cur 84 = 1) ∧ (cell r.cur 9 ≠ 8 → cell r.cur 84 = 0) :=
  h.selectorAt (bit := 82) (inverse := 83) (requirements_subset (by decide))

theorem CheckedRow.kind3 {events : List Event} {r : Frame}
    (h : CheckedRow events 3 r) :
    cell r.cur 9 = 7 ∨ cell r.cur 9 = 8 := by
  by_contra absent
  have noKind7 := h.gate7.2 (fun eq => absent (by simp [eq]))
  have noKind8 := h.gate8.2 (fun eq => absent (by simp [eq]))
  have recognized := h.zeroAt (poly := .sub (c 25 +ₑ c 84) (c 0)) (by decide)
  simp only [total, noKind7, noKind8, h.live] at recognized
  exact (by decide : ¬ (0 : F) - 1 = 0) (by simp at recognized)

theorem CheckedRow.binaryGates {events : List Event} {r : Frame}
    (h : CheckedRow events 2 r)
    (kind : cell r.cur 9 = 4 ∨ cell r.cur 9 = 5 ∨ cell r.cur 9 = 6) :
    total #[] r binaryGate = 1 ∧
      total #[] r binderGate = (if cell r.cur 9 = 4 then 0 else 1) := by
  rcases kind with app | lam | pi
  · rw [binaryGate, binderGate]
    simp only [total, h.gate4.1 app, h.gate5.2 (by rw [app]; decide),
      h.gate6.2 (by rw [app]; decide), app]
    decide
  · rw [binaryGate, binderGate]
    simp only [total, h.gate4.2 (by rw [lam]; decide), h.gate5.1 lam,
      h.gate6.2 (by rw [lam]; decide), lam]
    decide
  · rw [binaryGate, binderGate]
    simp only [total, h.gate4.2 (by rw [pi]; decide), h.gate5.2 (by rw [pi]; decide),
      h.gate6.1 pi, pi]
    decide

/-- A child lookup carries its actual fields and descends in the natural
value of the expression index across all four stores. -/
theorem Batch.childAt {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {arity : Fin 4} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    {gate : Swirl.Expr} {col start lo hi : Nat}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (found : ReadAt traces (.expr arity) trace j id fields)
    (h : CheckedRow events arity (frameAt trace #[] j))
    (positive : 0 < arity.val)
    (mem : ∀ req ∈ child arity.val gate col start lo hi, req ∈ requirements arity)
    (active : total #[] (frameAt trace #[] j) gate = 1) :
    let a := (frameAt trace #[] j).cur
    (cell a col).val < id.val ∧
      ((3, cell a col :: L.cols a start 8), (1 : F)) ∈ events := by
  let r := frameAt trace #[] j
  have sent : ((3, cell r.cur col :: L.cols r.cur start 8), (1 : F)) ∈ events := by
    exact h.requestAt (mem (.request 3 (col :: List.range' start 8) gate) (by simp [child])) active
  obtain ⟨_, _, _, target⟩ := batch.lookupExpr sent
  have childBound := target.indexEq ▸ (batch.checkedRow checked target).indexBound
  have parentBound := found.indexEq ▸ h.indexBound
  have diffBound := h.splitAt (mem (.split gate (childDifference arity.val col) lo hi)
    (by simp [child])) active
  have diffEq : total #[] r (childDifference arity.val col) = id - cell r.cur col - 1 := by
    rw [found.indexEq]
    have constants : ofNat (arity.val - 1) = ofNat arity.val - 1 := by
      fin_cases arity <;> first | contradiction | decide
    simp only [childDifference, Store.index, total, constants]
    grind
  exact ⟨(Range.lt28 childBound parentBound diffBound diffEq).1, sent⟩

end VLean.K.Expressions
