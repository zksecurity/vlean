import Proof.K.Nested.Levels.Rows

set_option autoImplicit false
namespace VLean.K.Nested.Levels
open Swirl Expressions LevelMax
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- Every unit LConcat read in the checked batch gives the append of the
decoded arrays. The snoc rule descends on the right operand's prefix. -/
theorem lConcat_of_request (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (inventory : checkLConcat key = true)
    {a b out : F} (sent : ((221, [a, b, out]), (1 : F)) ∈ events) :
    Arrays.readLevels traces out = Arrays.readLevels traces a ++ Arrays.readLevels traces b := by
  induction rank : b.val using Nat.strong_induction_on generalizing a b out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      receive batch (by decide : 221 ≠ 2) inventory sent
    change m ∈ [concatNil, concatSnoc] at among
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · change [a, b, out] = [cell row.cur 118, cell row.cur 124, cell row.cur 118] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      simp only [Live.arrayNil live batch arrays (start := 124) (by decide) (by decide),
        List.append_nil]
    · change [a, b, out] = [cell row.cur 118, cell row.cur 124, cell row.cur 130] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      obtain ⟨lt, right⟩ := Live.arraySnoc live batch arrays (start := 124) (prior := 136)
        (entry := 148) (by decide) (fun _ mem => List.mem_append_left _ mem)
      obtain ⟨_, result⟩ := Live.arraySnoc live batch arrays (start := 130) (prior := 142)
        (entry := 148) (by decide) (fun _ mem => List.mem_append_right _ mem)
      have appended := ih _ (rank ▸ lt)
        (Live.need live (bus := 221) (message := [c 118, c 136, c 142]) (by decide)) rfl
      simp only [total] at appended
      rw [result, right, appended, List.append_assoc]

end VLean.K.Nested.Levels
