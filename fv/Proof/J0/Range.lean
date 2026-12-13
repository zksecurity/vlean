import Spec.J0.Generated
import Proof.Swirl.Tables

/-!
The range providers of the J0 key, from successful `table` calls on the exported AIRs.

* `air21_table`: `RangeCheckerAir<8>`. 256 rows, column 0 holds the row index, and every event is
  a range-bus request `(17, [x, 8])` with `x.val < 256`.
* `air40_table`: `PowerCheckerAir<2, 32>`. 32 rows, columns 0 and 1 hold `i` and `2 ^ i`, and every
  event is `(17, [x, 5])` or `(18, [x, 2 ^ x.val])` with `x.val < 32`.
* `air2_table`: `UnsetPvsAir` without public values. Every event has count zero.

The height is derived from the last-row constraint, with the height bound `maxLog = 19` of the
circuit keeping `2 ^ k - 1` below the field order. No shape is assumed.
-/

set_option autoImplicit false
namespace VLean.J0
open VLean.Swirl VLean.J0.Generated

/-! ## BabyBear arithmetic -/

private theorem ofNat_val (i : Nat) (h : i < 2013265921) : (ofNat i).val = i := by
  simp [ofNat, Fin.ofNat, Nat.mod_eq_of_lt h]

private theorem ofNat_succ (i : Nat) : ofNat (i + 1) = ofNat i + 1 := by
  apply Fin.ext
  simp [ofNat, Fin.ofNat, Fin.val_add]

private theorem ofNat_inj {i j : Nat} (hi : i < 2013265921) (hj : j < 2013265921)
    (h : ofNat i = ofNat j) : i = j := by
  have := congrArg Fin.val h
  rwa [ofNat_val i hi, ofNat_val j hj] at this

private theorem sub_eq_zero' {x y : F} (h : x - y = 0) : x = y := by
  have := congrArg Fin.val h
  apply Fin.ext
  simp [Fin.sub_def] at this
  omega

private theorem one_mul_eq_zero {y : F} (h : (1 : F) * y = 0) : y = 0 := by
  have := congrArg Fin.val h
  apply Fin.ext
  simp [Fin.mul_def] at this
  have := y.isLt
  simp only [Fin.val_zero]
  omega

/-! ## Constraint inversion -/

private theorem eval_mul {params : Array F} {r : Frame} {a b : Expr} {v : F}
    (h : eval params r (.mul a b) = some v) :
    ∃ x y, eval params r a = some x ∧ eval params r b = some y ∧ v = x * y := by
  simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, hv⟩ := h
  exact ⟨x, y, hx, hy, (Option.some.inj hv).symm⟩

private theorem eval_sub {params : Array F} {r : Frame} {a b : Expr} {v : F}
    (h : eval params r (.sub a b) = some v) :
    ∃ x y, eval params r a = some x ∧ eval params r b = some y ∧ v = x - y := by
  simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, hv⟩ := h
  exact ⟨x, y, hx, hy, (Option.some.inj hv).symm⟩

private theorem eval_add {params : Array F} {r : Frame} {a b : Expr} {v : F}
    (h : eval params r (.add a b) = some v) :
    ∃ x y, eval params r a = some x ∧ eval params r b = some y ∧ v = x + y := by
  simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, hv⟩ := h
  exact ⟨x, y, hx, hy, (Option.some.inj hv).symm⟩

private theorem eval_cur {params : Array F} {r : Frame} {i : Nat} {v : F} :
    eval params r (.cur i) = some v ↔ r.cur[i]? = some v := Iff.rfl

private theorem eval_next {params : Array F} {r : Frame} {i : Nat} {v : F} :
    eval params r (.next i) = some v ↔ r.next[i]? = some v := Iff.rfl

private theorem eval_lit {params : Array F} {r : Frame} {x v : F} :
    eval params r (.lit x) = some v ↔ x = v := by
  simp [eval]

/-- A constraint guarded by the first-row selector. -/
private theorem guard_first {params : Array F} {r : Frame} {e : Expr}
    (h : eval params r (.mul .first e) = some 0) :
    ∃ x, eval params r e = some x ∧ (r.first = true → x = 0) := by
  obtain ⟨s, x, hs, hx, hv⟩ := eval_mul h
  refine ⟨x, hx, fun hf => ?_⟩
  simp [eval, hf] at hs
  subst hs
  exact one_mul_eq_zero hv.symm

/-- A constraint guarded by the last-row selector. -/
private theorem guard_last {params : Array F} {r : Frame} {e : Expr}
    (h : eval params r (.mul .last e) = some 0) :
    ∃ x, eval params r e = some x ∧ (r.last = true → x = 0) := by
  obtain ⟨s, x, hs, hx, hv⟩ := eval_mul h
  refine ⟨x, hx, fun hf => ?_⟩
  simp [eval, hf] at hs
  subst hs
  exact one_mul_eq_zero hv.symm

/-- A constraint guarded by the transition selector. -/
private theorem guard_transition {params : Array F} {r : Frame} {e : Expr}
    (h : eval params r (.mul .transition e) = some 0) :
    ∃ x, eval params r e = some x ∧ (r.last = false → x = 0) := by
  obtain ⟨s, x, hs, hx, hv⟩ := eval_mul h
  refine ⟨x, hx, fun hf => ?_⟩
  simp [eval, hf] at hs
  subst hs
  exact one_mul_eq_zero hv.symm

/-! ## One frame of each AIR -/

/-- The constraints of AIR 21 on one frame: column 0 starts at 0, increments, and ends at 255. -/
private theorem air21_frame {params : Array F} {r : Frame}
    (hz : ∀ e ∈ air21.zeros, eval params r e = some 0) :
    ∃ a, r.cur[0]? = some a ∧ (r.first = true → a = 0) ∧ (r.last = true → a = 255) ∧
      (r.last = false → r.next[0]? = some (a + 1)) := by
  have z0 := hz (.mul .first (.cur 0)) (by simp [air21])
  have z1 := hz (.mul .transition (.sub (.add (.cur 0) (.lit 1)) (.next 0))) (by simp [air21])
  have z2 := hz (.mul .last (.sub (.cur 0) (.lit 255))) (by simp [air21])
  obtain ⟨a, ha, h0⟩ := guard_first z0
  obtain ⟨y, hy, h1⟩ := guard_transition z1
  obtain ⟨z, hz', h2⟩ := guard_last z2
  rw [eval_cur] at ha
  obtain ⟨u, w, hu, hw, rfl⟩ := eval_sub hy
  obtain ⟨c, l, hc, hl, rfl⟩ := eval_add hu
  obtain ⟨c', l', hc', hl', rfl⟩ := eval_sub hz'
  rw [eval_cur] at hc hc'
  rw [eval_lit] at hl hl'
  rw [eval_next] at hw
  have hca : c = a := Option.some.inj (hc.symm.trans ha)
  have hca' : c' = a := Option.some.inj (hc'.symm.trans ha)
  subst hca hca' hl hl'
  refine ⟨_, ha, h0, fun hl => sub_eq_zero' (h2 hl), fun hf => ?_⟩
  rw [← sub_eq_zero' (h1 hf)] at hw
  exact hw

/-- The constraints of AIR 40 on one frame: column 0 counts, column 1 doubles, from `(0, 1)`
to log `31`. -/
private theorem air40_frame {params : Array F} {r : Frame}
    (hz : ∀ e ∈ air40.zeros, eval params r e = some 0) :
    ∃ a b, r.cur[0]? = some a ∧ r.cur[1]? = some b ∧
      (r.first = true → a = 0 ∧ b = 1) ∧ (r.last = true → a = 31) ∧
      (r.last = false → r.next[0]? = some (a + 1) ∧ r.next[1]? = some (b * 2)) := by
  have z0 := hz (.mul .first (.cur 0)) (by simp [air40])
  have z1 := hz (.mul .first (.sub (.cur 1) (.lit 1))) (by simp [air40])
  have z2 := hz (.mul .transition (.sub (.add (.cur 0) (.lit 1)) (.next 0))) (by simp [air40])
  have z3 := hz (.mul .transition (.sub (.mul (.cur 1) (.lit 2)) (.next 1))) (by simp [air40])
  have z4 := hz (.mul .last (.sub (.cur 0) (.lit 31))) (by simp [air40])
  obtain ⟨a, ha, h0⟩ := guard_first z0
  obtain ⟨y1, hy1, h1⟩ := guard_first z1
  obtain ⟨y2, hy2, h2⟩ := guard_transition z2
  obtain ⟨y3, hy3, h3⟩ := guard_transition z3
  obtain ⟨y4, hy4, h4⟩ := guard_last z4
  rw [eval_cur] at ha
  obtain ⟨b, l1, hb, hl1, rfl⟩ := eval_sub hy1
  obtain ⟨u2, w2, hu2, hw2, rfl⟩ := eval_sub hy2
  obtain ⟨c2, l2, hc2, hl2, rfl⟩ := eval_add hu2
  obtain ⟨u3, w3, hu3, hw3, rfl⟩ := eval_sub hy3
  obtain ⟨c3, l3, hc3, hl3, rfl⟩ := eval_mul hu3
  obtain ⟨c4, l4, hc4, hl4, rfl⟩ := eval_sub hy4
  rw [eval_cur] at hb hc2 hc3 hc4
  rw [eval_lit] at hl1 hl2 hl3 hl4
  rw [eval_next] at hw2 hw3
  have hc2a : c2 = a := Option.some.inj (hc2.symm.trans ha)
  have hc4a : c4 = a := Option.some.inj (hc4.symm.trans ha)
  have hc3b : c3 = b := Option.some.inj (hc3.symm.trans hb)
  subst hc2a hc4a hc3b hl1 hl2 hl3 hl4
  refine ⟨_, _, ha, hb, fun hf => ⟨h0 hf, sub_eq_zero' (h1 hf)⟩,
    fun hl => sub_eq_zero' (h4 hl), fun hf => ⟨?_, ?_⟩⟩
  · rw [← sub_eq_zero' (h2 hf)] at hw2
    exact hw2
  · rw [← sub_eq_zero' (h3 hf)] at hw3
    exact hw3

/-- The constraints of AIR 2 on one frame: column 1 is zero. -/
private theorem air2_frame {params : Array F} {r : Frame}
    (hz : ∀ e ∈ air2.zeros, eval params r e = some 0) : r.cur[1]? = some 0 :=
  eval_cur.mp (hz (.cur 1) (by simp [air2]))

/-! ## Columns of a trace -/

/-- The cell of column `c` in row `i`. -/
private def col (rows : Trace) (c i : Nat) : Option F := (rows[i]?).bind (·[c]?)

private theorem frame_cur_col (rows : Trace) (pvs : Array F) (c i : Nat) :
    (frameAt rows pvs i).cur[c]? = col rows c i := by
  unfold frameAt col
  cases rows[i]? <;> simp

private theorem frame_next_col (rows : Trace) (pvs : Array F) (c i : Nat) :
    (frameAt rows pvs i).next[c]? = col rows c ((i + 1) % rows.size) := by
  unfold frameAt col
  cases rows[(i + 1) % rows.size]? <;> simp

private theorem col_some {rows : Trace} {c i : Nat} {x : F} (h : col rows c i = some x) :
    ∃ r, rows[i]? = some r ∧ r[c]? = some x := by
  simpa [col, Option.bind_eq_some_iff] using h

/-- Counting up: `v 0 = 0` and `v (i + 1) = v i + 1` give `v i = i`. -/
private theorem counter_eq (n : Nat) (v : Nat → F) (h0 : v 0 = 0)
    (hs : ∀ i, i + 1 < n → v (i + 1) = v i + 1) : ∀ i, i < n → v i = ofNat i := by
  intro i
  induction i with
  | zero => intro _; rw [h0]; rfl
  | succ i ih =>
    intro hi
    rw [hs i hi, ih (by omega), ofNat_succ]

/-- Doubling: `v 0 = 1` and `v (i + 1) = 2 * v i` give `v i = 2 ^ i`. -/
private theorem doubling_eq (n : Nat) (v : Nat → F) (h0 : v 0 = 1)
    (hs : ∀ i, i + 1 < n → v (i + 1) = v i * 2) : ∀ i, i < n → v i = (2 : F) ^ i := by
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact (Fin.pow_zero _).symm
  | succ i ih =>
    intro hi
    rw [hs i hi, ih (by omega), Fin.pow_succ]

/-- The last row of a column counting from zero with `2 ^ k` rows, `k ≤ 19`, holds `2 ^ k - 1`;
if that is `L` then there are `L + 1` rows. -/
private theorem height_of_last (k L : Nat) (hk : k ≤ 19) (hL : L < 2013265921)
    (h : ofNat (2 ^ k - 1) = ofNat L) : 2 ^ k = L + 1 := by
  have hp : 2 ^ k ≤ 2 ^ 19 := Nat.pow_le_pow_right (by omega) hk
  have := ofNat_inj (by omega) hL h
  have := Nat.two_pow_pos k
  omega

/-! ## Successful tables -/

/-- A present table has `2 ^ k` rows, and its zero constraints hold on every frame. -/
private theorem table_present (a : Air) (s : AirShape) (params pvs : Array F) (k : Nat)
    (rows : Trace) (es : List Event) (h : table a s params pvs (some k) (some rows) = some es) :
    rows.size = 2 ^ k ∧
      ∀ i, i < 2 ^ k → ∀ e ∈ a.zeros, eval params (frameAt rows pvs i) e = some 0 := by
  have hf := table_facts a s params pvs (some k) (some rows) es h
  obtain ⟨r', hr, hsz, _⟩ := hf.present k rfl
  have hr' : rows = r' := Option.some.inj hr
  subst hr'
  exact ⟨hsz, fun i hi e he =>
    table_zero a s params pvs (some k) (some rows) es hf i (by simpa [hsz] using hi) e he⟩

/-- Selectors on row `i` of a trace with `2 ^ k` rows. -/
private theorem frame_selectors (rows : Trace) (pvs : Array F) (k i : Nat)
    (hsz : rows.size = 2 ^ k) :
    ((frameAt rows pvs i).first = true ↔ i = 0) ∧
      ((frameAt rows pvs i).last = true ↔ i + 1 = 2 ^ k) ∧
      (i + 1 < 2 ^ k → ∀ c, (frameAt rows pvs i).next[c]? = col rows c (i + 1)) := by
  refine ⟨by simp [frameAt_first], by simp [frameAt_last, hsz], fun hlt c => ?_⟩
  rw [frame_next_col, hsz, Nat.mod_eq_of_lt hlt]

private theorem last_false {rows : Trace} {pvs : Array F} {k i : Nat}
    (hsz : rows.size = 2 ^ k) (hlt : i + 1 < 2 ^ k) : (frameAt rows pvs i).last = false := by
  have := (frame_selectors rows pvs k i hsz).2.1
  cases hl : (frameAt rows pvs i).last
  · rfl
  · rw [hl] at this
    have := this.mp rfl
    omega

/-- Column 0 of AIR 21 as a sequence. -/
private theorem air21_seq (params pvs : Array F) (k : Nat) (rows : Trace)
    (hsz : rows.size = 2 ^ k)
    (hz : ∀ i, i < 2 ^ k → ∀ e ∈ air21.zeros, eval params (frameAt rows pvs i) e = some 0) :
    ∃ v : Nat → F, (∀ i, i < 2 ^ k → col rows 0 i = some (v i)) ∧ v 0 = 0 ∧
      (∀ i, i + 1 < 2 ^ k → v (i + 1) = v i + 1) ∧ v (2 ^ k - 1) = 255 := by
  have step : ∀ i, i < 2 ^ k → ∃ a, col rows 0 i = some a ∧ (i = 0 → a = 0) ∧
      (i + 1 = 2 ^ k → a = 255) ∧ (i + 1 < 2 ^ k → col rows 0 (i + 1) = some (a + 1)) := by
    intro i hi
    obtain ⟨a, hc, hf, hl, ht⟩ := air21_frame (hz i hi)
    obtain ⟨sf, sl, sn⟩ := frame_selectors rows pvs k i hsz
    rw [frame_cur_col] at hc
    refine ⟨a, hc, fun h0 => hf (sf.mpr h0), fun h1 => hl (sl.mpr h1), fun hlt => ?_⟩
    have := ht (last_false hsz hlt)
    rwa [sn hlt] at this
  refine ⟨fun i => (col rows 0 i).getD 0, fun i hi => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, hc, _⟩ := step i hi
    simp [hc]
  · obtain ⟨a, hc, h0, _⟩ := step 0 (Nat.two_pow_pos k)
    simp [hc, h0 rfl]
  · intro i hi
    obtain ⟨a, hc, _, _, ht⟩ := step i (by omega)
    simp [hc, ht hi]
  · have hpos := Nat.two_pow_pos k
    obtain ⟨a, hc, _, hl, _⟩ := step (2 ^ k - 1) (by omega)
    simp [hc, hl (by omega)]

/-- Columns 0 and 1 of AIR 40 as sequences. -/
private theorem air40_seq (params pvs : Array F) (k : Nat) (rows : Trace)
    (hsz : rows.size = 2 ^ k)
    (hz : ∀ i, i < 2 ^ k → ∀ e ∈ air40.zeros, eval params (frameAt rows pvs i) e = some 0) :
    ∃ v w : Nat → F, (∀ i, i < 2 ^ k → col rows 0 i = some (v i) ∧ col rows 1 i = some (w i)) ∧
      v 0 = 0 ∧ w 0 = 1 ∧ (∀ i, i + 1 < 2 ^ k → v (i + 1) = v i + 1 ∧ w (i + 1) = w i * 2) ∧
      v (2 ^ k - 1) = 31 := by
  have step : ∀ i, i < 2 ^ k → ∃ a b, col rows 0 i = some a ∧ col rows 1 i = some b ∧
      (i = 0 → a = 0 ∧ b = 1) ∧ (i + 1 = 2 ^ k → a = 31) ∧
      (i + 1 < 2 ^ k → col rows 0 (i + 1) = some (a + 1) ∧ col rows 1 (i + 1) = some (b * 2)) := by
    intro i hi
    obtain ⟨a, b, hca, hcb, hf, hl, ht⟩ := air40_frame (hz i hi)
    obtain ⟨sf, sl, sn⟩ := frame_selectors rows pvs k i hsz
    rw [frame_cur_col] at hca hcb
    refine ⟨a, b, hca, hcb, fun h0 => hf (sf.mpr h0), fun h1 => hl (sl.mpr h1), fun hlt => ?_⟩
    have := ht (last_false hsz hlt)
    rwa [sn hlt 0, sn hlt 1] at this
  refine ⟨fun i => (col rows 0 i).getD 0, fun i => (col rows 1 i).getD 0,
    fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hca, hcb, _⟩ := step i hi
    simp [hca, hcb]
  · obtain ⟨a, b, hca, hcb, h0, _⟩ := step 0 (Nat.two_pow_pos k)
    simp [hca, (h0 rfl).1]
  · obtain ⟨a, b, hca, hcb, h0, _⟩ := step 0 (Nat.two_pow_pos k)
    simp [hcb, (h0 rfl).2]
  · intro i hi
    obtain ⟨a, b, hca, hcb, _, _, ht⟩ := step i (by omega)
    simp [hca, hcb, (ht hi).1, (ht hi).2]
  · have hpos := Nat.two_pow_pos k
    obtain ⟨a, b, hca, hcb, _, hl, _⟩ := step (2 ^ k - 1) (by omega)
    simp [hca, hl (by omega)]

/-! ## Events -/

private theorem msg_cur_lit {params : Array F} {r : Frame} {c : Nat} {l : F} {msg : List F}
    (h : [Expr.cur c, .lit l].mapM (eval params r) = some msg) :
    ∃ a, r.cur[c]? = some a ∧ msg = [a, l] := by
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, eval_cur, eval_lit] at h
  obtain ⟨a, ha, b, ⟨l', hl', y, rfl, rfl⟩, rfl⟩ := h
  exact ⟨a, ha, by rw [hl']⟩

private theorem msg_cur_cur {params : Array F} {r : Frame} {c d : Nat} {msg : List F}
    (h : [Expr.cur c, .cur d].mapM (eval params r) = some msg) :
    ∃ a b, r.cur[c]? = some a ∧ r.cur[d]? = some b ∧ msg = [a, b] := by
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, eval_cur] at h
  obtain ⟨a, ha, b, ⟨b', hb', y, rfl, rfl⟩, rfl⟩ := h
  exact ⟨a, b', ha, hb', rfl⟩

/-! ## The three tables -/

/-- AIR 21, `RangeCheckerAir<8>`: a successful table of height `2 ^ k ≤ 2 ^ 19` has 256 rows
holding `0, 1, …, 255` in column 0, and every event is a range-bus request of a value below
256 with bound 8. -/
theorem air21_table (s : AirShape) (params pvs : Array F) (k : Nat) (rows : Trace)
    (es : List Event) (hk : k ≤ 19)
    (h : table air21 s params pvs (some k) (some rows) = some es) :
    k = 8 ∧ rows.size = 256 ∧
      (∀ i, i < 256 → ∃ r, rows[i]? = some r ∧ r[0]? = some (ofNat i)) ∧
      ∀ e ∈ es, ∃ x : F, x.val < 256 ∧ e.1 = (17, [x, 8]) := by
  obtain ⟨hsz, hz⟩ := table_present air21 s params pvs k rows es h
  obtain ⟨v, hcol, h0, hs, hl⟩ := air21_seq params pvs k rows hsz hz
  have hv := counter_eq (2 ^ k) v h0 hs
  have hpos := Nat.two_pow_pos k
  have hlast : ofNat (2 ^ k - 1) = ofNat 255 :=
    (hv (2 ^ k - 1) (by omega)).symm.trans hl
  have hh : 2 ^ k = 256 := height_of_last k 255 hk (by decide) hlast
  have hk8 : k = 8 := by
    by_cases hlt : k < 8
    · have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : k ≤ 7)
      omega
    · by_cases hgt : 8 < k
      · have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 9 ≤ k)
        omega
      · omega
  subst hk8
  refine ⟨rfl, hsz.trans hh, fun i hi => ?_, fun e he => ?_⟩
  · have := hcol i (by omega)
    rw [hv i (by omega)] at this
    exact col_some this
  · have hf := table_facts air21 s params pvs (some 8) (some rows) es h
    obtain ⟨i, hi, it, hit, msg, cnt, hm, _, rfl⟩ :=
      table_event_interaction air21 s params pvs (some 8) (some rows) es hf e he
    simp only [Option.getD_some] at hi hm
    have hi' : i < 2 ^ 8 := by simpa [hsz] using hi
    simp only [air21, List.mem_singleton] at hit
    subst hit
    obtain ⟨a, ha, rfl⟩ := msg_cur_lit hm
    rw [frame_cur_col, hcol i hi', hv i hi'] at ha
    obtain rfl := Option.some.inj ha
    refine ⟨ofNat i, ?_, rfl⟩
    rw [ofNat_val i (by omega)]
    omega

/-- AIR 40, `PowerCheckerAir<2, 32>`: a successful table of height `2 ^ k ≤ 2 ^ 19` has 32 rows
holding `i` and `2 ^ i` in columns 0 and 1, and every event is either a range-bus request with
bound 5 or a power-bus pair `(x, 2 ^ x)`, for `x` below 32. -/
theorem air40_table (s : AirShape) (params pvs : Array F) (k : Nat) (rows : Trace)
    (es : List Event) (hk : k ≤ 19)
    (h : table air40 s params pvs (some k) (some rows) = some es) :
    k = 5 ∧ rows.size = 32 ∧
      (∀ i, i < 32 →
        ∃ r, rows[i]? = some r ∧ r[0]? = some (ofNat i) ∧ r[1]? = some ((2 : F) ^ i)) ∧
      ∀ e ∈ es, ∃ x : F, x.val < 32 ∧ (e.1 = (17, [x, 5]) ∨ e.1 = (18, [x, (2 : F) ^ x.val])) := by
  obtain ⟨hsz, hz⟩ := table_present air40 s params pvs k rows es h
  obtain ⟨v, w, hcol, h0, w0, hs, hl⟩ := air40_seq params pvs k rows hsz hz
  have hv := counter_eq (2 ^ k) v h0 (fun i hi => (hs i hi).1)
  have hw := doubling_eq (2 ^ k) w w0 (fun i hi => (hs i hi).2)
  have hpos := Nat.two_pow_pos k
  have hlast : ofNat (2 ^ k - 1) = ofNat 31 :=
    (hv (2 ^ k - 1) (by omega)).symm.trans hl
  have hh : 2 ^ k = 32 := height_of_last k 31 hk (by decide) hlast
  have hk5 : k = 5 := by
    by_cases hlt : k < 5
    · have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : k ≤ 4)
      omega
    · by_cases hgt : 5 < k
      · have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ k)
        omega
      · omega
  subst hk5
  refine ⟨rfl, hsz.trans hh, fun i hi => ?_, fun e he => ?_⟩
  · obtain ⟨hc0, hc1⟩ := hcol i (by omega)
    rw [hv i (by omega)] at hc0
    rw [hw i (by omega)] at hc1
    obtain ⟨r, hr, hr0⟩ := col_some hc0
    obtain ⟨r', hr', hr1⟩ := col_some hc1
    obtain rfl : r' = r := Option.some.inj (hr'.symm.trans hr)
    exact ⟨r', hr, hr0, hr1⟩
  · have hf := table_facts air40 s params pvs (some 5) (some rows) es h
    obtain ⟨i, hi, it, hit, msg, cnt, hm, _, rfl⟩ :=
      table_event_interaction air40 s params pvs (some 5) (some rows) es hf e he
    simp only [Option.getD_some] at hi hm
    have hi' : i < 2 ^ 5 := by simpa [hsz] using hi
    have hi32 : i < 32 := by omega
    obtain ⟨hc0, hc1⟩ := hcol i hi'
    rw [hv i hi'] at hc0
    rw [hw i hi'] at hc1
    simp only [air40, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · obtain ⟨a, b, ha, hb, rfl⟩ := msg_cur_cur hm
      rw [frame_cur_col, hc0] at ha
      rw [frame_cur_col, hc1] at hb
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      refine ⟨ofNat i, by rw [ofNat_val i (by omega)]; exact hi32, Or.inr ?_⟩
      show (powerBus, [ofNat i, (2 : F) ^ i]) = (18, [ofNat i, (2 : F) ^ (ofNat i).val])
      rw [ofNat_val i (by omega)]
      rfl
    · obtain ⟨a, ha, rfl⟩ := msg_cur_lit hm
      rw [frame_cur_col, hc0] at ha
      obtain rfl := Option.some.inj ha
      exact ⟨ofNat i, by rw [ofNat_val i (by omega)]; exact hi32, Or.inl rfl⟩

/-- AIR 2, `UnsetPvsAir` with no public values: its count column is forced to zero, so every
event of a successful table, present or absent, has count zero. -/
theorem air2_table (s : AirShape) (params pvs : Array F) (h : Option Nat) (t : Option Trace)
    (es : List Event) (hs : table air2 s params pvs h t = some es) :
    ∀ e ∈ es, e.2 = 0 := by
  intro e he
  have hf := table_facts air2 s params pvs h t es hs
  obtain ⟨i, hi, it, hit, msg, cnt, _, hc, rfl⟩ :=
    table_event_interaction air2 s params pvs h t es hf e he
  simp only [air2, List.mem_singleton] at hit
  subst hit
  have h1 := air2_frame (fun e' he' => table_zero air2 s params pvs h t es hf i hi e' he')
  have h2 : (frameAt (t.getD #[]) pvs i).cur[1]? = some cnt := eval_cur.mp hc
  exact (Option.some.inj (h2.symm.trans h1))

private theorem net_zero_of_counts (es : List Event) (hz : ∀ e ∈ es, e.2 = 0) (key : Key) :
    net es key = 0 := by
  unfold net
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, ih (fun e' he' => hz e' (List.mem_cons_of_mem _ he')),
      hz e List.mem_cons_self]
    by_cases hk : e.1 = key <;> simp [hk]
    all_goals rfl

/-- The events of AIR 2 net to zero on every key. -/
theorem air2_table_balanced (s : AirShape) (params pvs : Array F) (h : Option Nat)
    (t : Option Trace) (es : List Event) (hs : table air2 s params pvs h t = some es) :
    Balanced es :=
  net_zero_of_counts es (air2_table s params pvs h t es hs)

end VLean.J0
