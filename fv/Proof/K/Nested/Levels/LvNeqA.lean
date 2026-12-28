import Proof.K.Nested.Levels.ClNeq
import Proof.K.Nested.Levels.LConcat

set_option autoImplicit false
namespace VLean.K.Nested.Levels
open Swirl Expressions LevelMax
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

private theorem nil_ne_snoc {empty out prior : List Level} {entry : Level}
    (nil : empty = []) (snoc : out = prior ++ [entry]) : empty ≠ out := by
  rw [nil, snoc]
  simp

/-- A singleton built by snoc, concatenated with a tail, gives the
corresponding cons on decoded levels. -/
theorem readLevels_cons {out single rest empty entry : F}
    (nil : Arrays.readLevels traces empty = [])
    (snoc : Arrays.readLevels traces single = Arrays.readLevels traces empty ++
      [VLean.K.Levels.read traces entry])
    (concat : Arrays.readLevels traces out =
      Arrays.readLevels traces single ++ Arrays.readLevels traces rest) :
    Arrays.readLevels traces out =
      VLean.K.Levels.read traces entry :: Arrays.readLevels traces rest := by
  rw [concat, snoc, nil]
  rfl

/-- Every unit NpLvNeqA read separates decoded level arrays structurally.
The head rule uses ClNeq and the tail rule descends on decoded list length
after LConcat establishes both cons decompositions. -/
theorem npLvNeqA_of_request (batch : Batch key params pvs heights traces events)
    (levels : VLean.K.Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (clNeq : checkClNeq key = true) (lConcat : checkLConcat key = true)
    (inventory : checkNpLvNeqA key = true)
    {us vs : F} (sent : ((218, [us, vs]), (1 : F)) ∈ events) :
    Arrays.readLevels traces us ≠ Arrays.readLevels traces vs := by
  induction rank : (Arrays.readLevels traces us).length using Nat.strong_induction_on
    generalizing us vs with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      receive batch (by decide : 218 ≠ 2) inventory sent
    change m ∈ [neqNilCons, neqConsNil, neqHead, neqTail] at among
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    · change [us, vs] = [cell row.cur 118, cell row.cur 124] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have nil := Live.arrayNil live batch arrays (start := 118) (by decide) (by decide)
      have view := Live.arrayView live batch arrays (start := 124) (by decide)
      have tag := Live.column live (col := 125) (rhs := k 1) (by decide)
      exact nil_ne_snoc nil (readLevels_snoc view tag).2
    · change [us, vs] = [cell row.cur 118, cell row.cur 124] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have nil := Live.arrayNil live batch arrays (start := 124) (by decide) (by decide)
      have view := Live.arrayView live batch arrays (start := 118) (by decide)
      have tag := Live.column live (col := 119) (rhs := k 1) (by decide)
      exact (nil_ne_snoc nil (readLevels_snoc view tag).2).symm
    · change [us, vs] = [cell row.cur 162, cell row.cur 168] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have nil := Live.arrayNil live batch arrays (start := 132) (by decide) (by decide)
      have leftSnoc := (Live.arraySnoc live batch arrays (start := 150) (prior := 132)
        (entry := 118) (by decide) (fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem))).2
      have rightSnoc := (Live.arraySnoc live batch arrays (start := 156) (prior := 132)
        (entry := 125) (by decide) (fun _ mem => List.mem_append_right _ mem)).2
      have left := readLevels_cons nil leftSnoc (lConcat_of_request batch arrays lConcat
        (Live.need live (bus := 221) (message := [c 150, c 138, c 162]) (by decide)))
      have right := readLevels_cons nil rightSnoc (lConcat_of_request batch arrays lConcat
        (Live.need live (bus := 221) (message := [c 156, c 144, c 168]) (by decide)))
      have different := clNeq_of_request batch levels clNeq
        (Live.need live (bus := 217) (message := [c 118, c 125]) (by decide))
      simp only [total] at left right different
      rw [left, right]
      exact fun same => different (List.cons.inj same).1
    · change [us, vs] = [cell row.cur 149, cell row.cur 155] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have nil := Live.arrayNil live batch arrays (start := 125) (by decide) (by decide)
      have single := (Live.arraySnoc live batch arrays (start := 143) (prior := 125)
        (entry := 118) (by decide) (fun _ mem => List.mem_append_right _ mem)).2
      have left := readLevels_cons nil single (lConcat_of_request batch arrays lConcat
        (Live.need live (bus := 221) (message := [c 143, c 131, c 149]) (by decide)))
      have right := readLevels_cons nil single (lConcat_of_request batch arrays lConcat
        (Live.need live (bus := 221) (message := [c 143, c 137, c 155]) (by decide)))
      simp only [total] at left right
      have lt : (Arrays.readLevels traces (cell row.cur 131)).length <
          (Arrays.readLevels traces (cell row.cur 149)).length := by
        rw [left]
        exact Nat.lt_succ_self _
      have different := ih _ (rank ▸ lt)
        (Live.need live (bus := 218) (message := [c 131, c 137]) (by decide)) rfl
      rw [left, right]
      exact fun same => different (List.cons.inj same).2

end VLean.K.Nested.Levels
