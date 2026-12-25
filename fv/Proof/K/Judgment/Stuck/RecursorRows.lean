import Proof.K.Judgment.Stuck.Ranked

/-! Interpretation of the three recursor Stuck rows. The major's
position is recovered from the two Concat reads and the checked snoc.
Each declaration record is read at a rank below the rank of the row. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Stuck
open Swirl Core Core.Families Expressions
open Application (Store)
open Normal (Active)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

/-- A declaration record is available when its rank descends from the row's. -/
private theorem below (h : Active params events m r) {gate : Swirl.Expr} {parent rank : Nat} {P : Prop}
    (read : (cell r.cur rank).val < 2 ^ 28 ∧ ((cell r.cur rank).val < (cell r.cur parent).val → P))
    (own : LevelNorm.natural m.selector parent ∈ m.splits) (split : child gate parent rank ∈ m.splits)
    (on : total params r gate = 1) : P :=
  read.2 (smaller h own split on read.1)

theorem recMany_row (h : Active params events recMany r)
    (store : Store key params pvs heights traces events d) (spines : Spine.ReadsSpine d traces events)
    (concat : ReadsConcat d traces events)
    (reads : RankedDeclarations Γ d events (cell r.cur 198).val)
    (routing : Routing key params pvs traces events) (ranges : Normal.checkStuckRanks key = true)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 198).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 198).val) :
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 189)) true := by
  let a := cell r.cur
  let expr := readExpr d traces
  let args := Arrays.readArray d traces
  have spine := h.spine spines (e := 189) (head := 77) (args := 38) (by decide)
  rw [Normal.const_read store (h.expr (by decide)) (h.column (col := 78) (rhs := k 3) (by decide)),
    h.column (col := 79) (rhs := c 142) (by decide)] at spine
  have slot := h.record (bus := 7) (start := 142) (width := 24) (by decide)
  change ((7, a 142 :: a 143 :: L.cols r.cur 144 22), (1 : F)) ∈ events at slot
  rw [show a 143 = 6 from h.column (col := 143) (rhs := k 6) (by decide)] at slot
  have recKind := reads.kind (kind := .recursorSlot) slot (by decide)
  have recPublic := reads.publicSlot (h.request (message := [c 142, k 0]) (by decide))
  obtain ⟨prefixLen, _⟩ := h.arrayLength store (start := 135) (by decide)
  obtain ⟨indexLen, _⟩ := h.arrayLength store (start := 86) (by decide)
  have data := below h (gate := c 5) (reads.recData (h.request (message := [c 142, c 139, c 90, c 203]) (by decide)))
    (by decide) (by decide) h.live
  have beforeMajor : args (a 45) = args (a 135) ++ args (a 86) :=
    concat (h.request (message := [c 135, c 86, c 45]) (by decide))
  have throughMajor := array_snoc h store (start := 176) (prior := 45) (entry := 108) (by decide)
    (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 45) (by decide))
    (h.column (rhs := c 108) (by decide))
  have split : args (a 38) = args (a 176) ++ args (a 169) :=
    concat (h.request (message := [c 176, c 169, c 38]) (by decide))
  simp only [a, args] at beforeMajor split
  rw [throughMajor, beforeMajor] at split
  have reduceMajor := optionalRed h routing (site := recMajorRed)
    (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ mem))))
    (by decide) (by decide) (by decide) earlier
  have major : RecursorRows.Major Γ.1 (Recursive.buses (Recursive.Full Γ.1 Γ.2))
      (expr (a 189)) (expr (a 99)) (expr (a 108)) (d.slot (a 142)) := by
    refine ⟨closed h store (subject := 189) (by decide) (by decide),
      d.readLevels (a 80), args (a 38), args (a 135), args (a 86), args (a 169), (a 203).val, spine,
      recKind, recPublic, ?_, split, reduceMajor⟩
    simp only [a, args]
    rw [prefixLen, indexLen]
    exact data
  have halt := stuckBelow h store.batch ranges (neutral := true) (id := 99) (rank := 212) (gate := c 5)
    (by decide) (by decide) h.live (h.request (message := [c 99, k 1, c 212]) (by decide)) stuckEarlier
  have infer := inferBelow h routing (id := 108) (ty := 117) (rank := 215) (gate := c 5)
    (by decide) (by decide) h.live (h.request (message := [c 108, c 117, c 215]) (by decide)) earlier
  have reduceType := optionalRed h routing (site := recTypeRed)
    (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ mem)))
    (by decide) (by decide) (by decide) earlier
  have familySpine := h.spine spines (e := 52) (head := 68) (args := 61) (by decide)
  rw [Normal.const_read store (h.expr (by decide)) (h.column (col := 69) (rhs := k 3) (by decide)),
    h.column (col := 70) (rhs := c 14) (by decide)] at familySpine
  have indSlot := h.record (bus := 7) (start := 14) (width := 24) (by decide)
  change ((7, a 14 :: a 15 :: L.cols r.cur 16 22), (1 : F)) ∈ events at indSlot
  rw [show a 15 = 4 from h.column (col := 15) (rhs := k 4) (by decide)] at indSlot
  have familyPublic := reads.publicSlot (h.request (message := [c 14, k 0]) (by decide))
  have familyData := below h (gate := c 5)
    (reads.indData (h.request (message := [c 14, c 132, c 129, c 126, c 166, c 224]) (by decide)))
    (by decide) (by decide) h.live
  have family : RecursorRows.Family Γ.1 Γ.2 (Recursive.buses (Recursive.Full Γ.1 Γ.2))
      (expr (a 108)) (expr (a 52)) (d.slot (a 14)) (a 132).val (a 129).val (a 126).val (a 166).val :=
    ⟨_, _, _, infer, reduceType, familySpine,
      reads.inductiveSlot indSlot (.inl ⟨_, _, _, _, familyData⟩), familyPublic, familyData⟩
  have notSingle : (a 126).val ≠ 1 := by
    intro single
    have test := h.tag (col := 126) (tag := 1) (bit := 227) (inverse := 228)
      (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_right _ mem))
    have off : a 227 = 0 := h.poly (e := c 227) (by decide)
    exact (by decide : (0 : F) ≠ 1) (off.symm.trans (test.1 (Fin.ext single)))
  exact guard ⟨.many, .stuck_rec _ _ _ _ _ _ _ _ _ _ major halt family notSingle⟩

theorem recOne_row (h : Active params events recOne r)
    (store : Store key params pvs heights traces events d) (spines : Spine.ReadsSpine d traces events)
    (concat : ReadsConcat d traces events)
    (reads : RankedDeclarations Γ d events (cell r.cur 253).val)
    (routing : Routing key params pvs traces events) (ranges : Normal.checkStuckRanks key = true)
    (level : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 253).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 253).val) :
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 244)) true := by
  let a := cell r.cur
  let expr := readExpr d traces
  let args := Arrays.readArray d traces
  have spine := h.spine spines (e := 244) (head := 86) (args := 47) (by decide)
  rw [Normal.const_read store (h.expr (by decide)) (h.column (col := 87) (rhs := k 3) (by decide)),
    h.column (col := 88) (rhs := c 185) (by decide)] at spine
  have slot := h.record (bus := 7) (start := 185) (width := 24) (by decide)
  change ((7, a 185 :: a 186 :: L.cols r.cur 187 22), (1 : F)) ∈ events at slot
  rw [show a 186 = 6 from h.column (col := 186) (rhs := k 6) (by decide)] at slot
  have recKind := reads.kind (kind := .recursorSlot) slot (by decide)
  have recPublic := reads.publicSlot (h.request (message := [c 185, k 0]) (by decide))
  obtain ⟨prefixLen, _⟩ := h.arrayLength store (start := 178) (by decide)
  obtain ⟨indexLen, _⟩ := h.arrayLength store (start := 95) (by decide)
  have data := below h (gate := c 6) (reads.recData (h.request (message := [c 185, c 182, c 99, c 258]) (by decide)))
    (by decide) (by decide) h.live
  have beforeMajor : args (a 54) = args (a 178) ++ args (a 95) :=
    concat (h.request (message := [c 178, c 95, c 54]) (by decide))
  have throughMajor := array_snoc h store (start := 231) (prior := 54) (entry := 148) (by decide)
    (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 54) (by decide))
    (h.column (rhs := c 148) (by decide))
  have split : args (a 47) = args (a 231) ++ args (a 224) :=
    concat (h.request (message := [c 231, c 224, c 47]) (by decide))
  simp only [a, args] at beforeMajor split
  rw [throughMajor, beforeMajor] at split
  have reduceMajor := optionalRed h routing (site := oneMajorRed)
    (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ mem)))))
    (by decide) (by decide) (by decide) earlier
  have major : RecursorRows.Major Γ.1 (Recursive.buses (Recursive.Full Γ.1 Γ.2))
      (expr (a 244)) (expr (a 139)) (expr (a 148)) (d.slot (a 185)) := by
    refine ⟨closed h store (subject := 244) (by decide) (by decide),
      d.readLevels (a 89), args (a 47), args (a 178), args (a 95), args (a 224), (a 258).val, spine,
      recKind, recPublic, ?_, split, reduceMajor⟩
    simp only [a, args]
    rw [prefixLen, indexLen]
    exact data
  have halt := stuckBelow h store.batch ranges (neutral := true) (id := 139) (rank := 267) (gate := c 6)
    (by decide) (by decide) h.live (h.request (message := [c 139, k 1, c 267]) (by decide)) stuckEarlier
  have infer := inferBelow h routing (id := 148) (ty := 157) (rank := 270) (gate := c 6)
    (by decide) (by decide) h.live (h.request (message := [c 148, c 157, c 270]) (by decide)) earlier
  have reduceType := optionalRed h routing (site := oneTypeRed)
    (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ mem))))
    (by decide) (by decide) (by decide) earlier
  have familySpine := h.spine spines (e := 61) (head := 77) (args := 70) (by decide)
  rw [Normal.const_read store (h.expr (by decide)) (h.column (col := 78) (rhs := k 3) (by decide)),
    h.column (col := 79) (rhs := c 14) (by decide)] at familySpine
  have indSlot := h.record (bus := 7) (start := 14) (width := 24) (by decide)
  change ((7, a 14 :: a 15 :: L.cols r.cur 16 22), (1 : F)) ∈ events at indSlot
  rw [show a 15 = 4 from h.column (col := 15) (rhs := k 4) (by decide)] at indSlot
  have familyPublic := reads.publicSlot (h.request (message := [c 14, k 0]) (by decide))
  have familyData := below h (gate := c 6)
    (reads.indData (h.request (message := [c 14, c 175, c 172, c 166, c 209, c 279]) (by decide)))
    (by decide) (by decide) h.live
  have family : RecursorRows.Family Γ.1 Γ.2 (Recursive.buses (Recursive.Full Γ.1 Γ.2))
      (expr (a 148)) (expr (a 61)) (d.slot (a 14)) (a 175).val (a 172).val (a 166).val (a 209).val :=
    ⟨_, _, _, infer, reduceType, familySpine,
      reads.inductiveSlot indSlot (.inl ⟨_, _, _, _, familyData⟩), familyPublic, familyData⟩
  rw [show (a 166).val = 1 from congrArg Fin.val (h.column (col := 166) (rhs := k 1) (by decide))] at family
  have ctorPublic := reads.publicSlot (h.request (message := [c 102, k 0]) (by decide))
  have ctorSent : ((85, [a 102, a 175, a 169, a 284]), (1 : F)) ∈ events :=
    h.request (message := [c 102, c 175, c 169, c 284]) (by decide)
  have ctorBelow : (a 284).val < (a 253).val :=
    smaller h (gate := c 6) (by decide) (by decide) h.live (reads.ctorData ctorSent).1
  have ctorData := (reads.ctorData ctorSent).2 ctorBelow
  have ctor := reads.ctorOf (h.request (message := [c 102, c 14, k 0]) (by decide))
    ⟨_, _, _, ctorSent, ctorBelow⟩
  have pos : 0 < (a 169).val := by
    have diff := h.bound (s := ⟨c 6, k (-1) +ₑ c 169, 287, 288⟩) (by decide) h.live
    have eq : total params r (k (-1) +ₑ c 169) = a 169 - 0 - 1 := by
      simp only [total]
      grind
    exact (Range.lt28 (by decide : (0 : F).val < 2 ^ 28)
      (h.natBound (col := 169) (by decide)) diff eq).1
  have test := h.test (value := c 172) (bit := 289) (inverse := 290)
    (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_right _ mem))
  have gateEq : a 292 = a 289 * (1 + a 209 * (-1)) :=
    (h.column (col := 291) (rhs := c 292) (by decide)).symm.trans
      (by have z := h.poly (e := c 289 *ₑ complement 209 -ₑ c 291) (by decide)
          simp only [total, complement] at z
          change a 289 * (1 + a 209 * (-1)) - a 291 = 0 at z
          grind)
  have on_iff : a 292 = 1 ↔ (a 172).val = 0 ∧ (a 209).val = 0 := by
    change a 289 = (if a 172 = 0 then 1 else 0) at test
    by_cases zero : a 172 = 0
    · rw [ite_eq_left zero] at test
      rw [gateEq, test, Fin.one_mul]
      constructor
      · intro gate
        have flag : a 209 = 0 := by grind
        exact ⟨congrArg Fin.val zero, congrArg Fin.val flag⟩
      · intro cond
        rw [show a 209 = 0 from Fin.ext cond.2]
        decide
    · rw [ite_eq_right zero] at test
      rw [gateEq, test, Fin.zero_mul]
      exact ⟨fun bad => ((by decide : (0 : F) ≠ 1) bad).elim, fun cond => (zero (Fin.ext cond.1)).elim⟩
  have sortInfer (cond : (a 172).val = 0 ∧ (a 209).val = 0) :
      Infer Γ.1 Γ.2 (expr (a 61)) (expr (a 38)) := by
    have on := on_iff.mpr cond
    have sent : ((19, [a 61, a 38, a 293]), (1 : F)) ∈ events :=
      gated_request h (gate := c 292) (msg := [c 61, c 38, c 293]) (by decide) on
    have live : a 6 = 1 := h.live
    exact inferBelow h routing (gate := c 6 *ₑ c 292) (by decide) (by decide)
      (by change a 6 * a 292 = 1; rw [live, on]; decide) sent earlier
  have unused (cond : ¬ ((a 172).val = 0 ∧ (a 209).val = 0)) : expr (a 38) = expr (a 212) := by
    obtain ⟨enabled, value⟩ := bit h (col := 292) (by decide)
    cases enabled
    · have off : total params r (complement 292) = 1 := by
        change a 292 = 0 at value
        change (1 : F) + a 292 * (-1) = 1
        rw [value]
        decide
      exact congrArg expr (gated_column h (gate := complement 292) (col := 38) (rhs := c 212) (by decide) off)
    · exact (cond (on_iff.mp value)).elim
  have reduceSort := optionalRed h routing (site := oneSortRed)
    (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ mem)))
    (by decide) (by decide) (by decide) earlier
  have isProp (cond : (a 172).val = 0 ∧ (a 209).val = 0) : expr (a 212) = .sort .zero := by
    have on := on_iff.mpr cond
    have sent : ((3, [a 212, a 302, a 303, a 304, a 305, a 306, a 307, a 308, a 309]), (1 : F)) ∈ events :=
      gated_request h (gate := c 292) (msg := c 212 :: (List.range' 302 8).map c) (by decide) on
    have levelSent : ((4, a 126 :: a 310 :: L.cols r.cur 311 5), (1 : F)) ∈ events :=
      gated_request h (gate := c 292) (msg := c 126 :: (List.range' 310 6).map c) (by decide) on
    have levelTag : a 310 = 0 := gated_zero h (gate := c 292) (e := c 310) (by decide) on
    rw [levelTag] at levelSent
    have zero := readLevelZero store level reader levelSent
    obtain ⟨row, same, kind, u, _⟩ := store.read_ctor sent
    have tag : a 302 = 2 := gated_column h (gate := c 292) (col := 302) (rhs := k 2) (by decide) on
    have index : a 303 = a 126 := gated_column h (gate := c 292) (col := 303) (rhs := c 126) (by decide) on
    simpa [construct, kind, u, tag, index, zero] using same
  exact guard ⟨.one, .stuck_rec_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ major halt family
    ctor ctorPublic ctorData pos sortInfer unused reduceSort isProp⟩

theorem recOpaque_row (h : Active params events recOpaque r)
    (store : Store key params pvs heights traces events d) (spines : Spine.ReadsSpine d traces events)
    (concat : ReadsConcat d traces events)
    (reads : RankedDeclarations Γ d events (cell r.cur 150).val)
    (routing : Routing key params pvs traces events) (ranges : Normal.checkStuckRanks key = true)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 150).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 150).val) :
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 141)) true := by
  let a := cell r.cur
  let expr := readExpr d traces
  let args := Arrays.readArray d traces
  have spine := h.spine spines (e := 141) (head := 28) (args := 14) (by decide)
  rw [Normal.const_read store (h.expr (by decide)) (h.column (col := 29) (rhs := k 3) (by decide)),
    h.column (col := 30) (rhs := c 94) (by decide)] at spine
  have slot := h.record (bus := 7) (start := 94) (width := 24) (by decide)
  change ((7, a 94 :: a 95 :: L.cols r.cur 96 22), (1 : F)) ∈ events at slot
  rw [show a 95 = 6 from h.column (col := 95) (rhs := k 6) (by decide)] at slot
  have recKind := reads.kind (kind := .recursorSlot) slot (by decide)
  have recPublic := reads.publicSlot (h.request (message := [c 94, k 0]) (by decide))
  obtain ⟨prefixLen, _⟩ := h.arrayLength store (start := 87) (by decide)
  obtain ⟨indexLen, _⟩ := h.arrayLength store (start := 37) (by decide)
  have data := below h (gate := c 7) (reads.recData (h.request (message := [c 94, c 91, c 41, c 155]) (by decide)))
    (by decide) (by decide) h.live
  have beforeMajor : args (a 21) = args (a 87) ++ args (a 37) :=
    concat (h.request (message := [c 87, c 37, c 21]) (by decide))
  have throughMajor := array_snoc h store (start := 128) (prior := 21) (entry := 75) (by decide)
    (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 21) (by decide))
    (h.column (rhs := c 75) (by decide))
  have split : args (a 14) = args (a 128) ++ args (a 118) :=
    concat (h.request (message := [c 128, c 118, c 14]) (by decide))
  simp only [a, args] at beforeMajor split
  rw [throughMajor, beforeMajor] at split
  have reduceMajor := optionalRed h routing (site := opaqueMajorRed)
    (fun e mem => List.mem_cons_of_mem _ (List.mem_append_right _ mem))
    (by decide) (by decide) (by decide) earlier
  have major : RecursorRows.Major Γ.1 (Recursive.buses (Recursive.Full Γ.1 Γ.2))
      (expr (a 141)) (expr (a 47)) (expr (a 75)) (d.slot (a 94)) := by
    refine ⟨closed h store (subject := 141) (by decide) (by decide),
      d.readLevels (a 31), args (a 14), args (a 87), args (a 37), args (a 118), (a 155).val, spine,
      recKind, recPublic, ?_, split, reduceMajor⟩
    simp only [a, args]
    rw [prefixLen, indexLen]
    exact data
  obtain ⟨isK, kBit⟩ := bit h (col := 164) (by decide)
  obtain ⟨isThm, thmBit⟩ := bit h (col := 165) (by decide)
  have majorSpine := h.spine spines (e := 47) (head := 63) (args := 56) (by decide)
  have stuck (off : isThm = false) :
      Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (expr (a 47)) true := by
    rw [off] at thmBit
    have on : total params r (complement 165) = 1 := by
      change a 165 = 0 at thmBit
      change (1 : F) + a 165 * (-1) = 1
      rw [thmBit]
      decide
    have sent : ((148, [a 47, 1, a 166]), (1 : F)) ∈ events :=
      gated_request h (gate := complement 165) (msg := [c 47, k 1, c 166]) (by decide) on
    have live : a 7 = 1 := h.live
    exact stuckBelow h store.batch ranges (neutral := true) (gate := c 7 *ₑ complement 165)
      (by decide) (by decide) (by change a 7 * total params r (complement 165) = 1; rw [live, on]; decide)
      sent stuckEarlier
  have rk (on : isK = true) : Γ.2.recK (d.slot (a 94)) (a 84).val (a 169).val := by
    rw [on] at kBit
    change a 164 = 1 at kBit
    have live : a 7 = 1 := h.live
    exact below h (gate := c 7 *ₑ c 164)
      (reads.recK (gated_request h (gate := c 164) (msg := [c 94, c 84, c 169]) (by decide) kBit))
      (by decide) (by decide) (by change a 7 * a 164 = 1; rw [live, kBit]; decide)
  have mustThm (off : isK = false) : isThm = true := by
    cases isThm with
    | true => rfl
    | false =>
      rw [off] at kBit
      change a 164 = 0 at kBit
      change a 165 = 0 at thmBit
      have on : total params r (complement 164) = 1 := by
        change (1 : F) + a 164 * (-1) = 1
        rw [kBit]
        decide
      have zero := gated_zero h (gate := complement 164) (e := complement 165) (by decide) on
      change (1 : F) + a 165 * (-1) = 0 at zero
      rw [thmBit] at zero
      change (1 : F) = 0 at zero
      exact ((by decide : (1 : F) ≠ 0) zero).elim
  have theoremHead (enabled : isThm = true) :
      ∃ slot us, expr (a 63) = .const slot us ∧ Γ.1.kind slot = .theoremSlot := by
    rw [enabled] at thmBit
    have sent : ((3, [a 63, a 172, a 173, a 174, a 175, a 176, a 177, a 178, a 179]), (1 : F)) ∈ events :=
      gated_request h (gate := c 165) (msg := c 63 :: (List.range' 172 8).map c) (by decide) thmBit
    have slot : ((7, a 173 :: a 180 :: L.cols r.cur 181 22), (1 : F)) ∈ events :=
      gated_request h (gate := c 165) (msg := c 173 :: (List.range' 180 23).map c) (by decide) thmBit
    have tag : a 172 = 3 := gated_column h (gate := c 165) (col := 172) (rhs := k 3) (by decide) thmBit
    have slotTag : a 180 = 2 := gated_column h (gate := c 165) (col := 180) (rhs := k 2) (by decide) thmBit
    rw [slotTag] at slot
    obtain ⟨row, same, kind, i, us⟩ := store.read_ctor sent
    exact ⟨d.slot (a 173), d.readLevels (a 174),
      by simpa [construct, kind, i, us, tag] using same, reads.theoremHead h thmBit slot⟩
  exact guard ⟨.opaqueHead, .stuck_rec_opaque _ _ _ _ _ _ _ _ isK isThm major stuck rk mustThm
    majorSpine theoremHead⟩

end VLean.K.Judgment.Stuck
