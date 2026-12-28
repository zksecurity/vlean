import Proof.K.Nested.Leq.Rows

set_option autoImplicit false
namespace VLean.K.Nested.Leq
open Swirl LevelMax Expressions CoreSoundness Substitution
open LevelNorm (on eq need)
open VLean.K.Nested.Levels (Live.column Live.need)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local notation "L(" traces ", " id ")" => namedLevel (K.Levels.read traces id)

def ordinaryMembers : List Member :=
  [zeroTrue, zeroFalse, paramParam, paramZero, zeroParam, succLeft, succRight,
    maxLeftTrue, maxLeftFalse, maxLeftNone, paramMaxTrue, paramMaxFalse, paramMaxNone,
    zeroMaxTrue, zeroMaxFalse, zeroMaxNone, imaxEq]

private theorem param_code {x y : F} {d : Int} {test below : F}
    (same : test = if x = y then 1 else 0)
    (sign : below = if d < 0 then 1 else 0) :
    levelResultCode (some (.num .anonymous x.val = ConLeche.Name.num .anonymous y.val && d ≥ 0)) =
      1 + test * (1 + below * -1) := by
  have nameEq : ConLeche.Name.num .anonymous x.val = .num .anonymous y.val ↔ x = y := by
    constructor
    · exact fun h => Fin.ext (ConLeche.Name.num.inj h).2
    · exact fun h => congrArg (fun z : F => ConLeche.Name.num .anonymous z.val) h
  by_cases he : x = y <;> by_cases hd : d < 0 <;>
    simp [nameEq, he, hd, Int.not_lt.mp, Int.not_le.mpr, same, sign, levelResultCode]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem ordinary_of_row (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true)
    {m : Member} {row : Frame} (live : Live events m params row) (member : m ∈ ordinaryMembers)
    {f l r d res : F} (message : [f, l, r, d, res] = m.message.map (total params row))
    (earlier : ∀ {g : F}, g.val < f.val → ReadsClLeqAt traces events g) :
    levelResultCode (ConLeche.Level.leqCore f.val (L(traces, l)) (L(traces, r)) (levelDiff d)) = res := by
  simp only [ordinaryMembers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (change [f, l, r, d, res] = [cell row.cur 121, cell row.cur 124, cell row.cur 131,
        cell row.cur 118, _] at message
     simp only [List.cons.injEq, and_true] at message
     obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
     have step : (cell row.cur 121).val = (total params row prev).val + 1 := by
       first | exact fuel_step live (lo := 142) (by decide)
             | exact fuel_step live (lo := 145) (by decide)
     have small := bound_diff live (by decide)
     have lhs := (selectedRecord live batch levelStore (start := 124) (by decide)).shape
     have rhs := (selectedRecord live batch levelStore (start := 131) (by decide)).shape
     have readEarlier : ReadsClLeqAt traces events (total params row prev) :=
       earlier (by omega)
     rw [step]
     simp only [total])
  · have sign := row_nonneg live (gate := c 41) (lo := 144) (by decide) live.selected
    rw [lhs.isZero (live.gated (by decide : on 41 (c 125) ∈ zeroTrue.zeros))]
    simp [CoreSoundness.level, ConLeche.Level.leqCore, sign, levelResultCode]
  · have sign := row_neg live small (gate := c 42) (lo := 144) (by decide) live.selected
    rw [rhs.isZero (live.gated (by decide : on 42 (c 132) ∈ zeroFalse.zeros))]
    simp [CoreSoundness.level, ConLeche.Level.leqCore, sign, Int.not_le.mpr sign, levelResultCode]
  · have lp := read_param lhs (Live.column live (col := 125) (rhs := k 1) (by decide))
    have rp := read_param rhs (Live.column live (col := 132) (rhs := k 1) (by decide))
    have eqTest := checkedTest live (value := .add (c 126) (.mul (c 133) (k (-1)))) (bit := 147)
      (inverse := 148) (by decide)
    simp only [total] at eqTest
    have testEq : cell row.cur 147 = if cell row.cur 126 = cell row.cur 133 then 1 else 0 := by
      simpa only [show cell row.cur 126 + cell row.cur 133 * -1 = 0 ↔
        cell row.cur 126 = cell row.cur 133 by grind] using eqTest
    have copy : cell row.cur 149 = cell row.cur 150 :=
      Live.column live (col := 149) (rhs := c 150) (by decide)
    have sign : cell row.cur 149 = if levelDiff (cell row.cur 118) < 0 then 1 else 0 := by
      rcases row_bit live (bit := 149) (by decide) with off | active
      · have ge := row_nonneg live (gate := .mul (c 43) (.add (k 1) (.mul (c 150) (k (-1)))))
          (lo := 153) (by decide) (by simp [total, ← copy, off]; exact live.selected)
        simp [off, Int.not_lt.mpr ge]
      · have lt := row_neg live small (gate := selectGate 43 150) (lo := 151) (by decide)
          (activeGate live (copy.symm.trans active))
        simp [active, lt]
    have prod := live.gated (poly := .sub (.mul (c 147) (.add (k 1) (.mul (c 149) (k (-1))))) (c 155))
      (by decide)
    have result := Live.column live (col := 138) (rhs := .add (k 1) (c 155)) (by decide)
    simp only [total] at prod result
    rw [lp, rp, zero_rest _ _ _ _ (by simp) (by simp), ConLeche.Level.rest]
    exact (param_code testEq sign).trans (by rw [result, eq_of_sub prod])
  · have lp := read_param lhs (Live.column live (col := 125) (rhs := k 1) (by decide))
    have rz := rhs.isZero (live.gated (by decide : on 44 (c 132) ∈ paramZero.zeros))
    have sign := row_nonneg live (gate := c 44) (lo := 144) (by decide) live.selected
    rw [lp, rz]
    simp [CoreSoundness.level, ConLeche.Level.leqCore, ConLeche.Level.rest, Int.not_lt.mpr sign, levelResultCode]
  · have lz := lhs.isZero (live.gated (by decide : on 45 (c 125) ∈ zeroParam.zeros))
    have rp := read_param rhs (Live.column live (col := 132) (rhs := k 1) (by decide))
    have lt := row_neg live small (gate := c 45) (lo := 147) (by decide) live.selected
    have copy : cell row.cur 149 = cell row.cur 150 :=
      Live.column live (col := 149) (rhs := c 150) (by decide)
    have bit : cell row.cur 149 = 1 := by
      rcases row_bit live (bit := 149) (by decide) with off | active
      · have ge := row_nonneg live (gate := .mul (c 45) (.add (k 1) (.mul (c 150) (k (-1)))))
          (lo := 153) (by decide) (by simp [total, ← copy, off]; exact live.selected)
        omega
      · exact active
    have result := Live.column live (col := 138) (rhs := .add (k 2) (.mul (c 149) (k (-1)))) (by decide)
    rw [lz, rp, result]
    simp [total, bit, CoreSoundness.level, ConLeche.Level.leqCore, ConLeche.Level.rest,
      Int.not_le.mpr lt, levelResultCode]
    decide
  · have ls := read_succ lhs (Live.column live (col := 125) (rhs := k 2) (by decide))
    have rz (h : L(traces, cell row.cur 131) = .zero) : 0 ≤ levelDiff (cell row.cur 118) :=
      row_nonneg live (lo := 150) (by decide) (zeroGateChecked live (tag := 132) (bit := 147) (gate := 149)
        (by decide) (tag_zero rhs h))
    have rd := readEarlier (Live.need live (bus := 212) (message := [prev, c 126, c 131, diffPred, c 138]) (by decide))
    rw [diff_pred live (lo := 141) (by decide)] at rd
    rw [ls, zero_rest _ _ _ _ (by simp) rz, ConLeche.Level.rest]
    exact rd
  · have rs := read_succ rhs (Live.column live (col := 132) (rhs := k 2) (by decide))
    have ls := named_ne_succ lhs (ne_of_shift (checkedClear live
      (value := .add (k (-2)) (c 125)) (bit := 147) (inverse := 148) (by decide)))
    have lz (h : L(traces, cell row.cur 124) = .zero) : levelDiff (cell row.cur 118) < 0 :=
      row_neg live small (lo := 152) (by decide) (zeroGateChecked live (tag := 125) (bit := 149) (gate := 151)
        (by decide) (tag_zero lhs h))
    have rd := readEarlier (Live.need live (bus := 212) (message := [prev, c 124, c 133, diffSucc, c 138]) (by decide))
    rw [diff_succ small] at rd
    rw [rs, zero_rest _ _ _ _ lz (by simp), rest_succ_right _ _ _ _ ls]
    exact rd
  · -- The first child of the left max succeeded.
    have lm := read_max lhs (Live.column live (col := 125) (rhs := k 3) (by decide))
    have rs := named_ne_succ rhs (ne_of_shift (checkedClear live
      (value := .add (k (-2)) (c 132)) (bit := 147) (inverse := 148) (by decide)))
    have rz (h : L(traces, cell row.cur 131) = .zero) : 0 ≤ levelDiff (cell row.cur 118) :=
      row_nonneg live (lo := 152) (by decide) (zeroGateChecked live (tag := 132) (bit := 149) (gate := 151)
        (by decide) (tag_zero rhs h))
    have a := code_eq_two (readEarlier (Live.need live (bus := 212)
      (message := [prev, c 126, c 131, c 118, k 2]) (by decide)))
    have b := readEarlier (Live.need live (bus := 212)
      (message := [prev, c 127, c 131, c 118, c 138]) (by decide))
    simp only [total] at a
    rw [lm, zero_rest _ _ _ _ (by simp) rz, rest_max_left _ _ _ _ _ rs]
    simpa [total, namedLevel, a] using b
  · have lm := read_max lhs (Live.column live (col := 125) (rhs := k 3) (by decide))
    have rs := named_ne_succ rhs (ne_of_shift (checkedClear live
      (value := .add (k (-2)) (c 132)) (bit := 144) (inverse := 145) (by decide)))
    have rz (h : L(traces, cell row.cur 131) = .zero) : 0 ≤ levelDiff (cell row.cur 118) :=
      row_nonneg live (lo := 149) (by decide) (zeroGateChecked live (tag := 132) (bit := 146) (gate := 148)
        (by decide) (tag_zero rhs h))
    have a := code_eq_one (readEarlier (Live.need live (bus := 212)
      (message := [prev, c 126, c 131, c 118, k 1]) (by decide)))
    simp only [total] at a
    rw [lm, zero_rest _ _ _ _ (by simp) rz, rest_max_left _ _ _ _ _ rs]
    simp [namedLevel, a, levelResultCode]
  · have lm := read_max lhs (Live.column live (col := 125) (rhs := k 3) (by decide))
    have rs := named_ne_succ rhs (ne_of_shift (checkedClear live
      (value := .add (k (-2)) (c 132)) (bit := 144) (inverse := 145) (by decide)))
    have rz (h : L(traces, cell row.cur 131) = .zero) : 0 ≤ levelDiff (cell row.cur 118) :=
      row_nonneg live (lo := 149) (by decide) (zeroGateChecked live (tag := 132) (bit := 146) (gate := 148)
        (by decide) (tag_zero rhs h))
    have a := code_eq_zero (readEarlier (Live.need live (bus := 212)
      (message := [prev, c 126, c 131, c 118, k 0]) (by decide)))
    simp only [total] at a
    rw [lm, zero_rest _ _ _ _ (by simp) rz, rest_max_left _ _ _ _ _ rs]
    simp [namedLevel, a, levelResultCode]
  · have lp := read_param lhs (Live.column live (col := 125) (rhs := k 1) (by decide))
    have rm := read_max rhs (Live.column live (col := 132) (rhs := k 3) (by decide))
    have a := code_eq_two (readEarlier (Live.need live (bus := 212)
      (message := [prev, c 124, c 133, c 118, k 2]) (by decide)))
    simp only [total] at a
    rw [lp, rm, zero_rest _ _ _ _ (by simp) (by simp), ConLeche.Level.rest, ← lp]
    simp [namedLevel, a, levelResultCode]
  · have lp := read_param lhs (Live.column live (col := 125) (rhs := k 1) (by decide))
    have rm := read_max rhs (Live.column live (col := 132) (rhs := k 3) (by decide))
    have a := code_eq_one (readEarlier (Live.need live (bus := 212)
      (message := [prev, c 124, c 133, c 118, k 1]) (by decide)))
    have b := readEarlier (Live.need live (bus := 212)
      (message := [prev, c 124, c 134, c 118, c 138]) (by decide))
    simp only [total] at a
    rw [lp, rm, zero_rest _ _ _ _ (by simp) (by simp), ConLeche.Level.rest, ← lp]
    simpa [total, namedLevel, a] using b
  · have lp := read_param lhs (Live.column live (col := 125) (rhs := k 1) (by decide))
    have rm := read_max rhs (Live.column live (col := 132) (rhs := k 3) (by decide))
    have a := code_eq_zero (readEarlier (Live.need live (bus := 212)
      (message := [prev, c 124, c 133, c 118, k 0]) (by decide)))
    simp only [total] at a
    rw [lp, rm, zero_rest _ _ _ _ (by simp) (by simp), ConLeche.Level.rest, ← lp]
    simp [namedLevel, a, levelResultCode]
  · have lz : L(traces, cell row.cur 124) = .zero :=
      congrArg namedLevel (lhs.isZero (live.gated (by decide : on 54 (c 125) ∈ zeroMaxTrue.zeros)))
    have rm := read_max rhs (Live.column live (col := 132) (rhs := k 3) (by decide))
    have lt := row_neg live small (gate := c 54) (lo := 144) (by decide) live.selected
    have a := code_eq_two (readEarlier (Live.need live (bus := 212)
      (message := [prev, c 124, c 133, c 118, k 2]) (by decide)))
    simp only [total] at a
    rw [lz, rm, zero_rest _ _ _ _ (fun _ => lt) (by simp), ConLeche.Level.rest, ← lz]
    simp [namedLevel, a, levelResultCode]
  · have lz : L(traces, cell row.cur 124) = .zero :=
      congrArg namedLevel (lhs.isZero (live.gated (by decide : on 55 (c 125) ∈ zeroMaxFalse.zeros)))
    have rm := read_max rhs (Live.column live (col := 132) (rhs := k 3) (by decide))
    have lt := row_neg live small (gate := c 55) (lo := 147) (by decide) live.selected
    have a := code_eq_one (readEarlier (Live.need live (bus := 212)
      (message := [prev, c 124, c 133, c 118, k 1]) (by decide)))
    have b := readEarlier (Live.need live (bus := 212)
      (message := [prev, c 124, c 134, c 118, c 138]) (by decide))
    simp only [total] at a
    rw [lz, rm, zero_rest _ _ _ _ (fun _ => lt) (by simp), ConLeche.Level.rest, ← lz]
    simpa [total, namedLevel, a] using b
  · have lz : L(traces, cell row.cur 124) = .zero :=
      congrArg namedLevel (lhs.isZero (live.gated (by decide : on 56 (c 125) ∈ zeroMaxNone.zeros)))
    have rm := read_max rhs (Live.column live (col := 132) (rhs := k 3) (by decide))
    have lt := row_neg live small (gate := c 56) (lo := 144) (by decide) live.selected
    have a := code_eq_zero (readEarlier (Live.need live (bus := 212)
      (message := [prev, c 124, c 133, c 118, k 0]) (by decide)))
    simp only [total] at a
    rw [lz, rm, zero_rest _ _ _ _ (fun _ => lt) (by simp), ConLeche.Level.rest, ← lz]
    simp [namedLevel, a, levelResultCode]
  · have li := read_imax lhs (Live.column live (col := 125) (rhs := k 4) (by decide))
    have ri := read_imax rhs (Live.column live (col := 132) (rhs := k 4) (by decide))
    have x := Live.column live (col := 133) (rhs := c 126) (by decide)
    have y := Live.column live (col := 134) (rhs := c 127) (by decide)
    have sign := row_nonneg live (gate := c 57) (lo := 144) (by decide) live.selected
    simp only [total] at x y
    rw [li, ri, x, y]
    simp [ConLeche.Level.leqCore, ConLeche.Level.rest, sign, levelResultCode]

end VLean.K.Nested.Leq
