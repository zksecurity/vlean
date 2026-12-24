import Proof.K.LevelMax.Records

/-! LOffset from the rows of AIR 105 (`loffset-base`) and AIR 106
(`loffset-succ`), emitted by `Rule::level_simplification("loffset", _)` in
`crates/vlean-circuit/src/rule/simplify.rs`. The successor row reads a record
whose child is strictly below it, so the requests descend in the index of the
first operand, and the offset of the premise is a 28-bit value. -/

set_option autoImplicit false
namespace VLean.K.LevelMax
open Swirl Stores Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `[l, l, 0]` for a level `l` at column 1 whose kind, at column 2, is not
SUCC: the indicator of `kind - 2` at column 8 is cleared. -/
def offsetBase : Member where
  air := 105
  grouped := false
  selector := 0
  mult := 10
  message := [c 1, c 1, k 0]
  zeros := [c 0 *ₑ ((k (-2) +ₑ c 2) *ₑ c 9 -ₑ (k 1 +ₑ c 8 *ₑ k (-1))), c 0 *ₑ c 8]
  requests := [levelRecord (c 0) 1]
  splits := []

/-- `[l, base, k + 1]` for the SUCC level `l` at column 18 whose child is the
level `a` at column 1, from the request `[a, base, k]`. Column 15 is `k`. -/
def offsetSucc : Member where
  air := 106
  grouped := false
  selector := 0
  mult := 25
  message := [c 18, c 8, k 1 +ₑ c 15]
  zeros := [c 0 *ₑ (c 19 -ₑ k 2), c 0 *ₑ (c 20 -ₑ c 1)]
  requests := [levelRecord (c 0) 18, ⟨112, [c 1, c 8, c 15], c 0, 1⟩]
  splits := [⟨c 0, c 15, 16, 17⟩]

def offsetMembers : List Member := [offsetBase, offsetSucc]

def checkOffset (key : OracleCircuit) : Bool := checkBus key 112 offsetMembers

#guard Generated.candidateCircuit.any checkOffset

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- A unit request `[l, base, k]` on bus 112 is an LOffset derivation of the
levels read at `l` and `base` with the natural offset `k`. The base is stored
at an index no larger than that of `l`. -/
theorem offset_of_request (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) (check : checkOffset key = true)
    {l base n : F} (sent : ((112, [l, base, n]), (1 : F)) ∈ events) :
    Core.LOffset (Levels.read traces l) (Levels.read traces base) n.val ∧ base.val ≤ l.val := by
  induction rank : l.val using Nat.strong_induction_on generalizing l base n with
  | ind _ ih =>
    obtain ⟨m, listed, r, h, fields⟩ := receive batch (by decide : 112 ≠ 2) check sent
    simp only [offsetMembers, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · have message : [l, base, n] = [cell r.cur 1, cell r.cur 1, 0] := fields
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have own := h.record batch level (gate := c 0) (start := 1) (by simp [offsetBase]) h.selected
      have cleared : cell r.cur 8 = 0 := h.gated (poly := c 8) (by simp [offsetBase])
      have witness := h.gated
        (poly := (k (-2) +ₑ c 2) *ₑ c 9 -ₑ (k 1 +ₑ c 8 *ₑ k (-1))) (by simp [offsetBase])
      simp only [total] at witness
      have kind : cell r.cur 2 ≠ 2 := ne_of_shift (nonzero_of_indicator witness cleared)
      exact ⟨.loffset_base _ (own.shape.not_succ kind), by omega⟩
    · have message : [l, base, n] = [cell r.cur 18, cell r.cur 8, 1 + cell r.cur 15] := fields
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have own := h.record batch level (gate := c 0) (start := 18) (by simp [offsetSucc]) h.selected
      have tag : cell r.cur 19 = 2 :=
        eq_of_sub (h.gated (poly := c 19 -ₑ k 2) (by simp [offsetSucc]))
      have operand : cell r.cur 20 = cell r.cur 1 :=
        eq_of_sub (h.gated (poly := c 20 -ₑ c 1) (by simp [offsetSucc]))
      obtain ⟨before, value⟩ := own.shape.isSucc tag
      rw [operand] at before value
      have prior : ((112, [cell r.cur 1, cell r.cur 8, cell r.cur 15]), (1 : F)) ∈ events :=
        h.request (message := [c 1, c 8, c 15]) (count := c 0) (by simp [offsetSucc]) h.selected
      obtain ⟨step, below⟩ := ih _ (rank ▸ before) prior rfl
      have small : (cell r.cur 15).val < 2 ^ 28 :=
        h.bound (value := c 15) (lo := 16) (hi := 17) (by simp [offsetSucc])
      rw [value, valAddOne small]
      exact ⟨.loffset_succ _ _ _ step, by omega⟩

end VLean.K.LevelMax
