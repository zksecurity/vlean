import Proof.K.Nested.Apps.Leaves

/-! K17 and K18 of the nested public contract, on the checked K store
readers. The recursive requests descend on decoded expression size. -/

set_option autoImplicit false
namespace VLean.K.Nested.Apps
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- Every unit NpRepF lookup in a checked batch has the meaning in
`docs/nested-public/contract.md`, §1.2. -/
theorem npRepF_of_request (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (inventory : checkRep key = true)
    {e table out : F} (sent : ((176, [e, table, out]), (1 : F)) ∈ events) :
    readExpr d traces out =
      replaceFVars (tableLookup (Arrays.readArray d traces table)) (readExpr d traces e) := by
  induction rank : sizeOf (readExpr d traces e) using Nat.strong_induction_on generalizing e out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request store.batch inventory (by decide : 176 ≠ 2) sent
    simp only [repMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change [cell row.cur 83, cell row.cur 92, cell row.cur 83] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      apply leaf_of_live store live (start := 83) (by decide)
      exact .inl (live.poly (e := c 84) (by decide))
    · change [cell row.cur 83, cell row.cur 92, cell row.cur 102] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      exact hit_of_live store get live
    · change [cell row.cur 83, cell row.cur 92, cell row.cur 83] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      exact keep_of_live store get live
    · change [cell row.cur 83, cell row.cur 92, cell row.cur 83] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      exact high_of_live store live
    · change [cell row.cur 83, cell row.cur 92, cell row.cur 83] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      apply leaf_of_live store live (start := 83) (by decide)
      exact .inr (.inl (live.column (col := 84) (rhs := k 2) (by decide)))
    · change [cell row.cur 83, cell row.cur 92, cell row.cur 83] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      apply leaf_of_live store live (start := 83) (by decide)
      exact .inr (.inr (.inl (live.column (col := 84) (rhs := k 3) (by decide))))
    · change [cell row.cur 83, cell row.cur 92, cell row.cur 83] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      apply leaf_of_live store live (start := 83) (by decide)
      exact .inr (.inr (.inr (literal_tag live (kind := 84) (result := 99)
        (fun p mem => mem))))
    · change [cell row.cur 101, cell row.cur 110, cell row.cur 135] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      refine binary_of_live store (op := (.replace 110)) (tag := 4) (by decide) live ?_
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl
    · change [cell row.cur 101, cell row.cur 110, cell row.cur 117] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      refine binary_of_live store (op := (.replace 110)) (tag := 5) (by decide) live ?_
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl
    · change [cell row.cur 40, cell row.cur 49, cell row.cur 56] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      refine binary_of_live store (op := (.replace 49)) (tag := 6) (by decide) live ?_
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl
    · change [cell row.cur 101, cell row.cur 110, cell row.cur 117] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      refine let_of_live store (op := (.replace 110)) live ?_
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl
    · change [cell row.cur 83, cell row.cur 92, cell row.cur 99] = [e, table, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      refine proj_of_live store (op := (.replace 92)) live ?_
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl

/-- Every unit NpErase lookup in a checked batch has the meaning in
`docs/nested-public/contract.md`, §1.2. -/
theorem npErase_of_request (store : Store key params pvs heights traces events d)
    (levels : Levels.checkAir key = true) (readLevel : d.readLevel = Levels.read traces)
    (inventory : checkErase key = true)
    {e out : F} (sent : ((177, [e, out]), (1 : F)) ∈ events) :
    readExpr d traces out = eraseFVarTys (readExpr d traces e) := by
  induction rank : sizeOf (readExpr d traces e) using Nat.strong_induction_on generalizing e out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request store.batch inventory (by decide : 177 ≠ 2) sent
    simp only [eraseMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change [cell row.cur 83, cell row.cur 83] = [e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      apply leaf_of_live store live (start := 83) (by decide)
      exact .inl (live.poly (e := c 84) (by decide))
    · change [cell row.cur 83, cell row.cur 102] = [e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      exact erase_fvar_of_live store levels readLevel live
    · change [cell row.cur 83, cell row.cur 83] = [e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      apply leaf_of_live store live (start := 83) (by decide)
      exact .inr (.inl (live.column (col := 84) (rhs := k 2) (by decide)))
    · change [cell row.cur 83, cell row.cur 83] = [e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      apply leaf_of_live store live (start := 83) (by decide)
      exact .inr (.inr (.inl (live.column (col := 84) (rhs := k 3) (by decide))))
    · change [cell row.cur 83, cell row.cur 83] = [e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      apply leaf_of_live store live (start := 83) (by decide)
      exact .inr (.inr (.inr (literal_tag live (kind := 84) (result := 92)
        (fun p mem => mem))))
    · change [cell row.cur 101, cell row.cur 128] = [e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      refine binary_of_live store (op := .erase) (tag := 4) (by decide) live ?_
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl
    · change [cell row.cur 101, cell row.cur 110] = [e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      refine binary_of_live store (op := .erase) (tag := 5) (by decide) live ?_
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl
    · change [cell row.cur 101, cell row.cur 110] = [e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      refine binary_of_live store (op := .erase) (tag := 6) (by decide) live ?_
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl
    · change [cell row.cur 101, cell row.cur 110] = [e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      refine let_of_live store (op := .erase) live ?_
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl
    · change [cell row.cur 83, cell row.cur 92] = [e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      refine proj_of_live store (op := .erase) live ?_
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl

/-- The replacement lookup translated to con-leche at the same fvar indices. -/
theorem npRepF_conLeche_of_request (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (inventory : checkRep key = true)
    (names : CoreSoundness.Names) {e table out : F}
    (sent : ((176, [e, table, out]), (1 : F)) ∈ events) :
    CoreSoundness.term names id (readExpr d traces out) =
      (CoreSoundness.term names id (readExpr d traces e)).replaceFVars
        (fun i => (tableLookup (Arrays.readArray d traces table) i).map
          (CoreSoundness.term names id)) := by
  rw [npRepF_of_request store get inventory sent, term_replaceFVars]

/-- The erasure lookup translated to con-leche's K18. -/
theorem npErase_conLeche_of_request (store : Store key params pvs heights traces events d)
    (levels : Levels.checkAir key = true) (readLevel : d.readLevel = Levels.read traces)
    (inventory : checkErase key = true) (names : CoreSoundness.Names) {e out : F}
    (sent : ((177, [e, out]), (1 : F)) ∈ events) :
    CoreSoundness.term names id (readExpr d traces out) =
      (CoreSoundness.term names id (readExpr d traces e)).eraseFVarTys := by
  rw [npErase_of_request store levels readLevel inventory sent, term_eraseFVarTys]

end VLean.K.Nested.Apps
