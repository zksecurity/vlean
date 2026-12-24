import Proof.K.Nested.Substitution.Levels

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl Expressions LevelMax
open VLean.K.Nested.Levels (Live.need Live.arrayNil Live.arraySnoc readLevels_cons lConcat_of_request)
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- Bus 208 maps positional substitution over the decoded array.
The cons provider descends on the decoded tail's length. -/
theorem npLSubstA_of_request (batch : Batch key params pvs heights traces events)
    (level : K.Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true) (concat : Levels.checkLConcat key = true)
    (subst : checkSubst key = true) (inventory : checkSubstArray key = true)
    {vs us out : F} (sent : ((208, [vs, us, out]), (1 : F)) ∈ events) :
    Arrays.readLevels traces out =
      (Arrays.readLevels traces vs).map (substLevel (positionalLookup (Arrays.readLevels traces us))) := by
  induction rank : (Arrays.readLevels traces vs).length using Nat.strong_induction_on
    generalizing vs us out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      receive batch (by decide : 208 ≠ 2) inventory sent
    simp only [substArrayMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · change [vs, us, out] = [cell row.cur 130, cell row.cur 124, cell row.cur 118] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      rw [Live.arrayNil live batch arrays (start := 130) (by decide) (by decide),
        Live.arrayNil live batch arrays (start := 118) (by decide) (by decide)]
      rfl
    · change [vs, us, out] = [cell row.cur 174, cell row.cur 168, cell row.cur 138] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have nil := Live.arrayNil live batch arrays (start := 132) (by decide) (by decide)
      have single := (Live.arraySnoc live batch arrays (start := 156) (prior := 132)
        (entry := 118) (by decide) (fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem))).2
      have single' := (Live.arraySnoc live batch arrays (start := 162) (prior := 132)
        (entry := 125) (by decide) (fun _ mem => List.mem_append_right _ mem)).2
      have src := readLevels_cons nil single (lConcat_of_request batch arrays concat
        (Live.need live (bus := 221) (message := [c 156, c 144, c 174]) (by decide)))
      have dst := readLevels_cons nil single' (lConcat_of_request batch arrays concat
        (Live.need live (bus := 221) (message := [c 162, c 150, c 138]) (by decide)))
      simp only [total] at src dst
      have lt : (Arrays.readLevels traces (cell row.cur 144)).length <
          (Arrays.readLevels traces (cell row.cur 174)).length := by
        rw [src]
        exact Nat.lt_succ_self _
      have tail := ih _ (rank ▸ lt)
        (Live.need live (bus := 208) (message := [c 144, c 168, c 150]) (by decide)) rfl
      have head := npLSubst_of_request batch level arrays get subst
        (Live.need live (bus := 207) (message := [c 118, c 168, c 125]) (by decide))
      simp only [total] at tail head
      rw [src, dst, head, tail, List.map_cons]

end VLean.K.Nested.Substitution
