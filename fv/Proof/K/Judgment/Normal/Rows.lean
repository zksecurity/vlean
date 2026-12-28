import Proof.K.Judgment.Normal.Ranked

set_option autoImplicit false
namespace VLean.K.Judgment.Normal
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (on eq)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

theorem partial_rec_row (h : Active params events partialRec r)
    (store : Store key params pvs heights traces events d)
    (spines : Spine.ReadsSpine d traces events) (slots : ReadsSlots Γ.1 d events)
    (pub : ReadsPublic Γ.1 d events) (data : RankedRecData Γ.1 d events (cell r.cur 69).val) :
    Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 36)) (cell r.cur 54).val := by
  have spine := h.spine spines (e := 36) (head := 45) (args := 5) (by decide)
  have constant := const_read store (h.expr (start := 45) (by decide))
    (h.column (col := 46) (rhs := k 3) (by decide))
  rw [constant, h.column (col := 47) (rhs := c 12) (by decide)] at spine
  have slot := h.record (bus := 7) (start := 12) (width := 24) (by decide)
  have kind : (cell r.cur 13) = 6 := h.column (rhs := k 6) (by decide)
  have recursor := slots.recursor (i := (cell r.cur 12)) (kind := (cell r.cur 13)) (tail := L.cols r.cur 14 22) slot kind
  have publicSlot := pub (i := (cell r.cur 12)) (h.request (bus := 127) (message := [c 12, k 0]) (by decide))
  have ⟨rankBound, read⟩ := data (i := (cell r.cur 12)) (nparams := (cell r.cur 60)) (indices := (cell r.cur 57)) (rank := (cell r.cur 74))
    (h.request (bus := 81) (message := [c 12, c 60, c 57, c 74]) (by decide))
  have counts := read (h.child_lt (parent := 69) (child := 74) (lo := 75) (hi := 76)
    (by decide) (by decide) rankBound)
  have ⟨length, lenBound⟩ := h.arrayLength store (start := 5) (by decide)
  have diff := h.bound (s := ⟨c 2, .add (.add (.mul (c 9) (k (-1))) (c 57)) (c 60), 77, 78⟩)
    (by decide) h.live
  have le : ((cell r.cur 9)).val ≤ ((cell r.cur 60) + (cell r.cur 57)).val :=
    le28 lenBound diff (by simp only [total]; grind)
  have sumVal := add_val (h.natBound (col := 60) (by decide)) (h.natBound (col := 57) (by decide))
  rw [sumVal] at le
  exact Equality.base (Γ := Γ) (.normal_partial_rec _ _ _ _ _ _ _ _
    (h.mode (stage := 54) (by decide)) spine recursor publicSlot counts (length.trans_le le))

theorem partial_quot_row (h : Active params events partialQuot r)
    (store : Store key params pvs heights traces events d)
    (spines : Spine.ReadsSpine d traces events) (slots : ReadsSlots Γ.1 d events) :
    Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 36)) (cell r.cur 54).val := by
  have spine := h.spine spines (e := 36) (head := 45) (args := 5) (by decide)
  have constant := const_read store (h.expr (start := 45) (by decide))
    (h.column (col := 46) (rhs := k 3) (by decide))
  rw [constant, h.column (col := 47) (rhs := c 12) (by decide)] at spine
  have slot := h.record (bus := 7) (start := 12) (width := 24) (by decide)
  have liftTest := h.tag (col := 13) (tag := 9) (bit := 68) (inverse := 69)
    (by intro e mem; exact List.mem_append_left _ (List.mem_append_right _ mem))
  have indTest := h.tag (col := 13) (tag := 10) (bit := 70) (inverse := 71)
    (by intro e mem; exact List.mem_append_right _ mem)
  have sum := h.poly (e := .sub (.add (c 68) (c 70)) (k 1))
    (by decide)
  simp only [total] at sum
  have ⟨length, lenBound⟩ := h.arrayLength store (start := 5) (by decide)
  have diff := h.bound (s := ⟨c 3, .add (.add (k 4) (.mul (c 9) (k (-1)))) (c 68), 72, 73⟩)
    (by decide) h.live
  have le : ((cell r.cur 9)).val ≤ ((4 : F) + (cell r.cur 68)).val :=
    le28 lenBound diff (by simp only [total]; grind)
  have mode := h.mode (stage := 54) (by decide)
  by_cases isLift : (cell r.cur 13) = 9
  · have bit : (cell r.cur 68) = 1 := liftTest.1 isLift
    rw [bit] at le
    exact Equality.base (Γ := Γ) (.normal_partial_quot _ _ _ _ _ true mode spine
      (slots.lift (tail := L.cols r.cur 14 22) slot isLift) (length.trans_le le))
  · have bit : (cell r.cur 68) = 0 := liftTest.2 isLift
    rw [bit] at sum le
    have ind : (cell r.cur 13) = 10 := by
      by_contra ne
      rw [indTest.2 ne] at sum
      exact (by decide : (0 : F) - 1 ≠ 0) sum
    exact Equality.base (Γ := Γ) (.normal_partial_quot _ _ _ _ _ false mode spine
      (slots.ind (tail := L.cols r.cur 14 22) slot ind) (length.trans_le le))

private theorem allowed_head (h : Active params events proj r)
    (store : Store key params pvs heights traces events d) (slots : ReadsSlots Γ.1 d events) :
    Core.cheapProjHead Γ.1 (readExpr d traces (cell r.cur 76)) := by
  have testStr := h.tag (col := 77) (tag := 10) (bit := 93) (inverse := 94)
    (by intro e mem; exact List.mem_append_left _ (List.mem_append_right _ mem))
  have strOff := h.poly (e := c 93) (by decide)
  have notStr : (cell r.cur 77) ≠ 10 := by
    intro same
    exact (by decide : (0 : F) ≠ 1) (strOff.symm.trans (testStr.1 same))
  have sent := h.expr (start := 76) (by decide)
  obtain ⟨row, same, tag, first, second⟩ := store.read_ctor sent.fields
  rw [same]
  unfold construct
  simp only [tag, first, second]
  split <;> try trivial
  · rename_i tagConst
    have isConst : (cell r.cur 77) = 3 := Fin.ext tagConst
    intro ctor
    have testConst := h.tag (col := 77) (tag := 3) (bit := 95) (inverse := 96)
      (by intro e mem; exact List.mem_append_right _ mem)
    have enabled : (cell r.cur 97) = 1 :=
      (h.column (col := 95) (rhs := c 97) (by decide)).symm.trans (testConst.1 isConst)
    have slot : ((7, (cell r.cur 78) :: L.cols r.cur 98 23), (1 : F)) ∈ events := by
      have request := h.send (it := ⟨7, c 78 :: (List.range' 98 23).map c, .mul (c 4) (c 97), 1⟩)
        (by decide)
      have live : (cell r.cur 4) = 1 := h.live
      simpa only [emit, L.cols, List.map_cons, List.map_map, Function.comp_def, total, live, enabled,
        Fin.one_mul] using request
    have ctorTag := slots.ctor (i := (cell r.cur 78)) (kind := (cell r.cur 98)) (tail := L.cols r.cur 99 22) slot ctor
    have inverse := h.poly (e := .sub (.mul (.add (k (-5)) (c 98)) (c 122)) (c 130))
      (by decide)
    have unused := h.poly (e := .sub (.mul (c 97) (c 121)) (c 123)) (by decide)
    have zero := h.poly (e := c 123) (by decide)
    have force := h.zero (e := .mul (.mul (c 4) (c 97))
      (.sub (c 130) (.add (k 1) (.mul (c 121) (k (-1)))))) (by decide)
    simp only [total, enabled, Fin.one_mul] at unused force
    have live : (cell r.cur 4) = 1 := h.live
    rw [live, Fin.one_mul] at force
    simp only [total, ctorTag, show (-5 : F) + 5 = 0 by decide, Fin.zero_mul] at inverse
    simp only [total] at zero
    have contradiction : (0 : F) = 1 := by grind
    exact (by decide : (0 : F) ≠ 1) contradiction
  · rename_i tagString
    exact (notStr (Fin.ext tagString)).elim

theorem proj_row (h : Active params events proj r)
    (store : Store key params pvs heights traces events d)
    (spines : Spine.ReadsSpine d traces events) (slots : ReadsSlots Γ.1 d events)
    (earlier : Below (d.reading traces) Γ events (cell r.cur 85).val)
    (rankBound : ∀ {i stage rank : F}, ((155, [i, stage, rank]), (1 : F)) ∈ events →
      rank.val < 2 ^ 28) :
    Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 12)) (cell r.cur 33).val := by
  have spine := h.spine spines (e := 12) (head := 21) (args := 5) (by decide)
  have head := proj_read store (h.expr (start := 21) (by decide))
    (h.column (col := 22) (rhs := k 8) (by decide))
  rw [head, h.column (col := 25) (rhs := c 60) (by decide)] at spine
  have target := h.spine spines (e := 60) (head := 76) (args := 69) (by decide)
  have sent : ((155, [cell r.cur 60, 1, cell r.cur 90]), (1 : F)) ∈ events :=
    h.request (message := [c 60, k 1, c 90]) (by decide)
  have lt := h.child_lt (parent := 85) (child := 90) (lo := 91) (hi := 92)
    (by decide) (by decide) (rankBound sent)
  rw [h.column (col := 33) (rhs := k 1) (by decide)]
  exact Equality.base (Γ := Γ) (.normal_proj _ _ _ _ _ _ _ spine (earlier lt sent)
    target (allowed_head h store slots))

end VLean.K.Judgment.Normal
