import Proof.K.Judgment.Stuck.Ranked

set_option autoImplicit false
namespace VLean.K.Judgment.Stuck
open Swirl Core Core.Families Expressions
open Application (Store)
open Normal (Active)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {limit : Nat}

theorem fvar_row (h : Active params events fvar r)
    (store : Store key params pvs heights traces events d) (spines : Spine.ReadsSpine d traces events) :
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 30)) true := by
  have spine := h.spine spines (e := 30) (head := 21) (args := 14) (by decide)
  have sent := h.expr (start := 21) (by decide)
  have tag : cell r.cur 22 = 1 := h.column (rhs := k 1) (by decide)
  obtain ⟨row, same, kind, level, ty⟩ := store.read_ctor sent.fields
  have head : readExpr d traces (cell r.cur 21) =
      .fvar (cell r.cur 23).val (readExpr d traces (cell r.cur 24)) := by
    simpa [construct, kind, level, ty, tag] using same
  rw [head] at spine
  exact Equality.base (.stuck_fvar _ _ _ _ (closed h store (by decide) (by decide)) spine)

theorem const_row (h : Active params events const r)
    (store : Store key params pvs heights traces events d) (spines : Spine.ReadsSpine d traces events)
    (reads : RankedDeclarations Γ d events limit) :
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 60)) true := by
  have spine := h.spine spines (e := 60) (head := 45) (args := 14) (by decide)
  rw [Normal.const_read store (h.expr (by decide)) (h.column (col := 46) (rhs := k 3) (by decide)),
    h.column (col := 47) (rhs := c 21) (by decide)] at spine
  have slot := h.record (bus := 7) (start := 21) (width := 24) (by decide)
  have headKind : Γ.1.kind (d.slot (cell r.cur 21)) = .axiomSlot ∨
      Γ.1.kind (d.slot (cell r.cur 21)) = .opaqueSlot := by
    by_cases ax : cell r.cur 22 = 0
    · rw [show L.cols r.cur 21 24 = cell r.cur 21 :: cell r.cur 22 :: L.cols r.cur 23 22 from rfl, ax] at slot
      exact .inl ((reads.pointHead h slot).1 rfl)
    · have axBit := h.test (value := c 22) (bit := 74) (inverse := 75)
        (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ mem)))
      have opaqueTest := h.tag (col := 22) (tag := 3) (bit := 76) (inverse := 77)
        (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_right _ mem))
      have sum := h.poly (e := c 74 +ₑ c 76 -ₑ k 1) (by decide)
      change cell r.cur 74 = (if cell r.cur 22 = 0 then 1 else 0) at axBit
      rw [ite_eq_right ax] at axBit
      have op : cell r.cur 22 = 3 := by
        by_contra ne
        simp only [total, axBit, opaqueTest.2 ne] at sum
        exact (by decide : (0 : F) + 0 - 1 ≠ 0) sum
      rw [show L.cols r.cur 21 24 = cell r.cur 21 :: cell r.cur 22 :: L.cols r.cur 23 22 from rfl, op] at slot
      exact .inr ((reads.pointHead h slot).2 rfl)
  exact Equality.base (.stuck_const _ _ _ _ (closed h store (by decide) (by decide)) spine headKind)

theorem proj_row (h : Active params events proj r)
    (store : Store key params pvs heights traces events d) (spines : Spine.ReadsSpine d traces events)
    (routing : Routing key params pvs traces events) (ranges : Normal.checkStuckRanks key = true)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 84).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 84).val) :
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 66)) true := by
  have spine := h.spine spines (e := 66) (head := 45) (args := 14) (by decide)
  rw [Normal.proj_read store (h.expr (by decide)) (h.column (col := 46) (rhs := k 8) (by decide)),
    h.column (col := 49) (rhs := c 75) (by decide)] at spine
  have rd := optionalRed h routing (site := projRed)
    (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_right _ mem)) (by decide) (by decide) (by decide) earlier
  have halt := stuckBelow h store.batch ranges (neutral := true) (rank := 95) (id := 57) (gate := c 4)
    (by decide) (by decide) h.live (h.request (message := [c 57, k 1, c 95]) (by decide)) stuckEarlier
  have cl := closed h store (subject := 66) (by decide) (by decide)
  rcases rd with same | red
  · exact Equality.base (.stuck_proj _ _ _ _ _ _ cl spine false (fun bad => nomatch bad) (fun _ => same) halt)
  · exact Equality.base (.stuck_proj _ _ _ _ _ _ cl spine true (fun _ => red) (fun bad => nomatch bad) halt)

theorem quot_row (h : Active params events quot r)
    (store : Store key params pvs heights traces events d) (spines : Spine.ReadsSpine d traces events)
    (concat : ReadsConcat d traces events) (reads : RankedDeclarations Γ d events limit)
    (routing : Routing key params pvs traces events) (ranges : Normal.checkStuckRanks key = true)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 111).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 111).val) :
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 102)) true := by
  have spine := h.spine spines (e := 102) (head := 45) (args := 14) (by decide)
  rw [Normal.const_read store (h.expr (by decide)) (h.column (col := 46) (rhs := k 3) (by decide)),
    h.column (col := 47) (rhs := c 21) (by decide)] at spine
  have slot := h.record (bus := 7) (start := 21) (width := 24) (by decide)
  change ((7, cell r.cur 21 :: cell r.cur 22 :: L.cols r.cur 23 22), (1 : F)) ∈ events at slot
  have liftTest := h.tag (col := 22) (tag := 9) (bit := 116) (inverse := 117)
    (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ mem)))
  have indTest := h.tag (col := 22) (tag := 10) (bit := 118) (inverse := 119)
    (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_right _ mem))
  have sum := h.poly (e := c 116 +ₑ c 118 -ₑ k 1) (by decide)
  have ⟨prefixLen, _⟩ := h.arrayLength store (start := 75) (by decide)
  rw [h.column (col := 79) (rhs := k 4 +ₑ c 116) (by decide)] at prefixLen
  have ⟨lift, kind, length⟩ : ∃ lift : Bool,
      Γ.1.kind (d.slot (cell r.cur 21)) = (if lift then .quotLiftSlot else .quotIndSlot) ∧
      (Arrays.readArray d traces (cell r.cur 75)).length = 4 + lift.toNat := by
    by_cases isLift : cell r.cur 22 = 9
    · rw [isLift] at slot
      exact ⟨true, reads.kind slot (by decide), calc
        _ = ((4 : F) + 1).val := by simpa only [total, liftTest.1 isLift] using prefixLen
        _ = 4 + true.toNat := by decide⟩
    · have isInd : cell r.cur 22 = 10 := by
        by_contra ne
        simp only [total, liftTest.2 isLift, indTest.2 ne] at sum
        exact (by decide : (0 : F) + 0 - 1 ≠ 0) sum
      rw [isInd] at slot
      exact ⟨false, reads.kind slot (by decide), calc
        _ = ((4 : F) + 0).val := by simpa only [total, liftTest.2 isLift] using prefixLen
        _ = 4 + false.toNat := by decide⟩
  have snoc := array_snoc h store (start := 89) (prior := 75) (entry := 63) (by decide)
    (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 75) (by decide)) (h.column (rhs := c 63) (by decide))
  have split : Arrays.readArray d traces (cell r.cur 14) =
      Arrays.readArray d traces (cell r.cur 89) ++ Arrays.readArray d traces (cell r.cur 82) :=
    concat (h.request (message := [c 89, c 82, c 14]) (by decide))
  rw [snoc] at split
  have rd := optionalRed h routing (site := quotRed)
    (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ mem))))
    (by decide) (by decide) (by decide) earlier
  obtain ⟨neutral, isBit⟩ := bit h (col := 72) (by decide)
  have sent : ((148, [cell r.cur 54, cell r.cur 72, cell r.cur 126]), (1 : F)) ∈ events :=
    h.request (message := [c 54, c 72, c 126]) (by decide)
  rw [isBit] at sent
  have halt := stuckBelow h store.batch ranges (id := 54) (rank := 126) (gate := c 8)
    (by decide) (by decide) h.live sent stuckEarlier
  have cl := closed h store (subject := 102) (by decide) (by decide)
  rcases rd with same | red
  · exact Equality.base (.stuck_quot _ _ _ _ _ _ _ _ lift neutral cl spine kind length split
      false (fun bad => nomatch bad) (fun _ => same) halt)
  · exact Equality.base (.stuck_quot _ _ _ _ _ _ _ _ lift neutral cl spine kind length split
      true (fun _ => red) (fun bad => nomatch bad) halt)

theorem succ_row (h : Active params events succ r)
    (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces) (reads : RankedDeclarations Γ d events limit)
    (routing : Routing key params pvs traces events) (ranges : Normal.checkStuckRanks key = true)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 77).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 77).val) :
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 68)) false := by
  have shape := store.app (h.expr (start := 68) (by decide)).fields
    (h.column (col := 69) (rhs := k 4) (by decide))
  have head := Normal.const_read store (h.expr (start := 38) (by decide))
    (h.column (col := 39) (rhs := k 3) (by decide))
  have levels : ((6, [cell r.cur 41, cell r.cur 82, cell r.cur 83, cell r.cur 84,
      cell r.cur 85, cell r.cur 86]), (1 : F)) ∈ events :=
    h.request (message := [c 41, c 82, c 83, c 84, c 85, c 86]) (by decide)
  rw [show cell r.cur 82 = 0 from h.poly (e := c 82) (by decide)] at levels
  have fn : cell r.cur 70 = cell r.cur 38 := h.column (rhs := c 38) (by decide)
  have arg : cell r.cur 71 = cell r.cur 59 := h.column (rhs := c 59) (by decide)
  have slot : cell r.cur 40 = cell r.cur 14 := h.column (rhs := c 14) (by decide)
  rw [fn, arg, head, slot, readLevelNil store reader levels] at shape
  have cl := closed h store (subject := 68) (by decide) (by decide)
  rw [shape] at cl ⊢
  obtain ⟨cls, elim⟩ := reads.succ (h.request (message := [c 14, k 15, k 0]) (by decide))
  have rd := optionalRed h routing (site := succRed)
    (fun e mem => List.mem_cons_of_mem _ (List.mem_append_right _ mem))
    (by decide) (by decide) (by decide) earlier
  obtain ⟨neutral, isBit⟩ := bit h (col := 56) (by decide)
  have sent : ((148, [cell r.cur 47, cell r.cur 56, cell r.cur 93]), (1 : F)) ∈ events :=
    h.request (message := [c 47, c 56, c 93]) (by decide)
  rw [isBit] at sent
  have halt := stuckBelow h store.batch ranges (id := 47) (rank := 93) (gate := c 9)
    (by decide) (by decide) h.live sent stuckEarlier
  rcases rd with same | red
  · exact Equality.base (.stuck_succ _ _ _ neutral cl cls elim false (fun bad => nomatch bad) (fun _ => same) halt)
  · exact Equality.base (.stuck_succ _ _ _ neutral cl cls elim true (fun _ => red) (fun bad => nomatch bad) halt)

end VLean.K.Judgment.Stuck
