import Proof.K.LevelNorm.Offset

/-! Every unit request on the LLt bus is a strict order of levels. The two
structural rules request the order of a child of the left base, which is
smaller than the left level. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Swirl Expressions Core
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame}

/-- rule/order.rs `Rule::level_order("offset")`. -/
theorem ltOffset_sound (h : Checked key params pvs heights traces events)
    (live : Live params events ltOffset r) {u v : F}
    (message : ltOffset.message.map (total params r) = [u, v]) :
    LLt (Levels.read traces u) (Levels.read traces v) := by
  have eqs : [cell r.cur 20, cell r.cur 27] = [u, v] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have left : LOffset (Levels.read traces (cell r.cur 20)) (Levels.read traces (cell r.cur 34))
      (cell r.cur 41).val :=
    h.offsets (live.request (bus := 112) (message := [c 20, c 34, c 41]) (by decide))
  have right : LOffset (Levels.read traces (cell r.cur 27)) (Levels.read traces (cell r.cur 34))
      (cell r.cur 44).val :=
    h.offsets (live.request (bus := 112) (message := [c 27, c 34, c 44]) (by decide))
  have leftBound : (cell r.cur 41).val < 2 ^ 28 := live.bound (col := 41) (by decide)
  have rightBound : (cell r.cur 44).val < 2 ^ 28 := live.bound (col := 44) (by decide)
  have gap : (total params r (.add (.add (k (-1)) (.mul (c 41) (k (-1)))) (c 44))).val
      < 2 ^ 28 :=
    live.range ⟨c 0, .add (.add (k (-1)) (.mul (c 41) (k (-1)))) (c 44), 47, 48⟩ (by decide)
      live.active
  simp only [total] at gap
  exact .llt_offset _ _ _ _ _ left right (Range.lt28 leftBound rightBound gap (by grind)).1

section Bases

/-- The offsets of the three rules that only test the kinds of the bases.
Their fields are a 20, b 27, ka 34, kb 37, x 40, y 47. -/
theorem kind_bases (h : Checked key params pvs heights traces events) {m : Member}
    (live : Live params events m r)
    (readX : level m.selector 40 ∈ m.reads) (readY : level m.selector 47 ∈ m.reads)
    (left : need m.selector 112 [c 20, c 40, c 34] ∈ m.reads)
    (right : need m.selector 112 [c 27, c 47, c 37] ∈ m.reads) :
    Shape (Levels.read traces) (cell r.cur 40) (cell r.cur 41) (cell r.cur 42) (cell r.cur 43) ∧
    Shape (Levels.read traces) (cell r.cur 47) (cell r.cur 48) (cell r.cur 49) (cell r.cur 50) ∧
    LOffset (Levels.read traces (cell r.cur 20)) (Levels.read traces (cell r.cur 40))
      (cell r.cur 34).val ∧
    LOffset (Levels.read traces (cell r.cur 27)) (Levels.read traces (cell r.cur 47))
      (cell r.cur 37).val :=
  ⟨live.shape h.batch h.levels (start := 40) readX,
    live.shape h.batch h.levels (start := 47) readY,
    h.offsets (live.request (bus := 112) (message := [c 20, c 40, c 34]) left),
    h.offsets (live.request (bus := 112) (message := [c 27, c 47, c 37]) right)⟩

end Bases

/-- rule/order.rs `Rule::level_order("zero")`. -/
theorem ltZero_sound (h : Checked key params pvs heights traces events)
    (live : Live params events ltZero r) {u v : F}
    (message : ltZero.message.map (total params r) = [u, v]) :
    LLt (Levels.read traces u) (Levels.read traces v) := by
  have eqs : [cell r.cur 20, cell r.cur 27] = [u, v] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  obtain ⟨x, y, left, right⟩ :=
    kind_bases h live (by decide) (by decide) (by decide) (by decide)
  have zero : cell r.cur 41 = 0 := live.poly (e := c 41) (by decide)
  have inverse := live.poly
    (e := .sub (.mul (c 48) (c 55)) (.add (k 1) (.mul (c 54) (k (-1))))) (by decide)
  have indicator : cell r.cur 54 = 0 := live.poly (e := c 54) (by decide)
  simp only [total] at inverse
  rw [x.zero_of_tag zero] at left
  refine .llt_zero _ _ _ _ _ left right ?_
  intro isZero
  rw [y.tag_of_zero isZero, indicator] at inverse
  have one : (1 : F) = 0 := by grind
  exact absurd one (by decide)

/-- rule/order.rs `Rule::level_order("max")`. -/
theorem ltMax_sound (h : Checked key params pvs heights traces events)
    (live : Live params events ltMax r) {u v : F}
    (message : ltMax.message.map (total params r) = [u, v]) :
    LLt (Levels.read traces u) (Levels.read traces v) := by
  have eqs : [cell r.cur 20, cell r.cur 27] = [u, v] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  obtain ⟨x, y, left, right⟩ :=
    kind_bases h live (by decide) (by decide) (by decide) (by decide)
  have tag : cell r.cur 41 = 3 := live.column (col := 41) (rhs := k 3) (by decide)
  have kinds := live.poly
    (e := .mul (.add (k (-4)) (c 48)) (.add (k (-1)) (c 48))) (by decide)
  simp only [total] at kinds
  rw [x.max_of_tag tag] at left
  refine .llt_max _ _ _ _ _ _ _ left right ?_
  rcases (babyBear_mul_eq_zero _ _).mp kinds with four | one
  · exact .inr ⟨_, _, y.imax_of_tag (by grind)⟩
  · exact .inl ⟨_, y.param_of_tag (by grind)⟩

/-- rule/order.rs `Rule::level_order("imax")`. -/
theorem ltIMax_sound (h : Checked key params pvs heights traces events)
    (live : Live params events ltIMax r) {u v : F}
    (message : ltIMax.message.map (total params r) = [u, v]) :
    LLt (Levels.read traces u) (Levels.read traces v) := by
  have eqs : [cell r.cur 20, cell r.cur 27] = [u, v] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  obtain ⟨x, y, left, right⟩ :=
    kind_bases h live (by decide) (by decide) (by decide) (by decide)
  have tagX : cell r.cur 41 = 4 := live.column (col := 41) (rhs := k 4) (by decide)
  have tagY : cell r.cur 48 = 1 := live.column (col := 48) (rhs := k 1) (by decide)
  rw [x.imax_of_tag tagX] at left
  rw [y.param_of_tag tagY] at right
  exact .llt_imax _ _ _ _ _ _ _ left right

/-- rule/order.rs `Rule::level_order("param")`. -/
theorem ltParam_sound (h : Checked key params pvs heights traces events)
    (live : Live params events ltParam r) {u v : F}
    (message : ltParam.message.map (total params r) = [u, v]) :
    LLt (Levels.read traces u) (Levels.read traces v) := by
  have eqs : [cell r.cur 20, cell r.cur 27] = [u, v] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have x : Shape (Levels.read traces) (cell r.cur 46) (cell r.cur 47) (cell r.cur 48)
      (cell r.cur 49) := live.shape h.batch h.levels (start := 46) (by decide)
  have y : Shape (Levels.read traces) (cell r.cur 53) (cell r.cur 54) (cell r.cur 55)
      (cell r.cur 56) := live.shape h.batch h.levels (start := 53) (by decide)
  have left : LOffset (Levels.read traces (cell r.cur 20)) (Levels.read traces (cell r.cur 46))
      (cell r.cur 40).val :=
    h.offsets (live.request (bus := 112) (message := [c 20, c 46, c 40]) (by decide))
  have right : LOffset (Levels.read traces (cell r.cur 27)) (Levels.read traces (cell r.cur 53))
      (cell r.cur 43).val :=
    h.offsets (live.request (bus := 112) (message := [c 27, c 53, c 43]) (by decide))
  have tagX : cell r.cur 47 = 1 := live.column (col := 47) (rhs := k 1) (by decide)
  have indexX : cell r.cur 48 = cell r.cur 34 := live.column (col := 48) (rhs := c 34) (by decide)
  have tagY : cell r.cur 54 = 1 := live.column (col := 54) (rhs := k 1) (by decide)
  have indexY : cell r.cur 55 = cell r.cur 37 := live.column (col := 55) (rhs := c 37) (by decide)
  have leftBound : (cell r.cur 34).val < 2 ^ 28 := live.bound (col := 34) (by decide)
  have rightBound : (cell r.cur 37).val < 2 ^ 28 := live.bound (col := 37) (by decide)
  have gap : (total params r (.add (.add (k (-1)) (.mul (c 34) (k (-1)))) (c 37))).val
      < 2 ^ 28 :=
    live.range ⟨c 4, .add (.add (k (-1)) (.mul (c 34) (k (-1)))) (c 37), 60, 61⟩ (by decide)
      live.active
  simp only [total] at gap
  rw [x.param_of_tag tagX, indexX] at left
  rw [y.param_of_tag tagY, indexY] at right
  exact .llt_param _ _ _ _ _ _ left right (Range.lt28 leftBound rightBound gap (by grind)).1

/-- rule/order.rs `Rule::level_order("lhs")`. -/
theorem ltLhs_sound (h : Checked key params pvs heights traces events)
    (live : Live params events ltLhs r) {u v : F}
    (message : ltLhs.message.map (total params r) = [u, v])
    (child : ∀ {u' v' : F}, ((140, [u', v']), (1 : F)) ∈ events →
      size (Levels.read traces u') < size (Levels.read traces u) →
      LLt (Levels.read traces u') (Levels.read traces v')) :
    LLt (Levels.read traces u) (Levels.read traces v) := by
  have eqs : [cell r.cur 20, cell r.cur 27] = [u, v] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have x : Shape (Levels.read traces) (cell r.cur 68) (cell r.cur 69) (cell r.cur 70)
      (cell r.cur 71) := live.shape h.batch h.levels (start := 68) (by decide)
  have y : Shape (Levels.read traces) (cell r.cur 75) (cell r.cur 76) (cell r.cur 77)
      (cell r.cur 78) := live.shape h.batch h.levels (start := 75) (by decide)
  have left : LOffset (Levels.read traces (cell r.cur 20)) (Levels.read traces (cell r.cur 68))
      (cell r.cur 34).val :=
    h.offsets (live.request (bus := 112) (message := [c 20, c 68, c 34]) (by decide))
  have right : LOffset (Levels.read traces (cell r.cur 27)) (Levels.read traces (cell r.cur 75))
      (cell r.cur 37).val :=
    h.offsets (live.request (bus := 112) (message := [c 27, c 75, c 37]) (by decide))
  have kinds := live.poly
    (e := .mul (.add (k (-3)) (c 69)) (.add (k (-4)) (c 69))) (by decide)
  have xl : cell r.cur 70 = cell r.cur 40 := live.column (col := 70) (rhs := c 40) (by decide)
  have xr : cell r.cur 71 = cell r.cur 54 := live.column (col := 71) (rhs := c 54) (by decide)
  have same : cell r.cur 76 = cell r.cur 69 := live.column (col := 76) (rhs := c 69) (by decide)
  have yl : cell r.cur 77 = cell r.cur 47 := live.column (col := 77) (rhs := c 47) (by decide)
  have yr : cell r.cur 78 = cell r.cur 61 := live.column (col := 78) (rhs := c 61) (by decide)
  have req : ((140, [cell r.cur 40, cell r.cur 47]), (1 : F)) ∈ events :=
    live.request (bus := 140) (message := [c 40, c 47]) (by decide)
  simp only [total] at kinds
  rw [xl, xr] at x
  rw [yl, yr, same] at y
  rcases (babyBear_mul_eq_zero _ _).mp kinds with three | four
  · have tag : cell r.cur 69 = 3 := by grind
    have nodeX := x.max_of_tag tag
    have nodeY := y.max_of_tag tag
    have small : size (Levels.read traces (cell r.cur 40)) <
        size (Levels.read traces (cell r.cur 20)) := by
      rcases offset_size left with eq | lt
      · rw [eq, nodeX, size_max]
        omega
      · rw [nodeX, size_max] at lt
        omega
    rw [nodeX] at left
    rw [nodeY] at right
    exact .llt_lhs _ _ _ _ false (Levels.read traces (cell r.cur 40))
      (Levels.read traces (cell r.cur 54)) (Levels.read traces (cell r.cur 47))
      (Levels.read traces (cell r.cur 61)) left right (child req small)
  · have tag : cell r.cur 69 = 4 := by grind
    have nodeX := x.imax_of_tag tag
    have nodeY := y.imax_of_tag tag
    have small : size (Levels.read traces (cell r.cur 40)) <
        size (Levels.read traces (cell r.cur 20)) := by
      rcases offset_size left with eq | lt
      · rw [eq, nodeX, size_imax]
        omega
      · rw [nodeX, size_imax] at lt
        omega
    rw [nodeX] at left
    rw [nodeY] at right
    exact .llt_lhs _ _ _ _ true (Levels.read traces (cell r.cur 40))
      (Levels.read traces (cell r.cur 54)) (Levels.read traces (cell r.cur 47))
      (Levels.read traces (cell r.cur 61)) left right (child req small)

/-- rule/order.rs `Rule::level_order("rhs")`. -/
theorem ltRhs_sound (h : Checked key params pvs heights traces events)
    (live : Live params events ltRhs r) {u v : F}
    (message : ltRhs.message.map (total params r) = [u, v])
    (child : ∀ {u' v' : F}, ((140, [u', v']), (1 : F)) ∈ events →
      size (Levels.read traces u') < size (Levels.read traces u) →
      LLt (Levels.read traces u') (Levels.read traces v')) :
    LLt (Levels.read traces u) (Levels.read traces v) := by
  have eqs : [cell r.cur 20, cell r.cur 27] = [u, v] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have x : Shape (Levels.read traces) (cell r.cur 61) (cell r.cur 62) (cell r.cur 63)
      (cell r.cur 64) := live.shape h.batch h.levels (start := 61) (by decide)
  have y : Shape (Levels.read traces) (cell r.cur 68) (cell r.cur 69) (cell r.cur 70)
      (cell r.cur 71) := live.shape h.batch h.levels (start := 68) (by decide)
  have left : LOffset (Levels.read traces (cell r.cur 20)) (Levels.read traces (cell r.cur 61))
      (cell r.cur 34).val :=
    h.offsets (live.request (bus := 112) (message := [c 20, c 61, c 34]) (by decide))
  have right : LOffset (Levels.read traces (cell r.cur 27)) (Levels.read traces (cell r.cur 68))
      (cell r.cur 37).val :=
    h.offsets (live.request (bus := 112) (message := [c 27, c 68, c 37]) (by decide))
  have kinds := live.poly
    (e := .mul (.add (k (-3)) (c 62)) (.add (k (-4)) (c 62))) (by decide)
  have xl : cell r.cur 63 = cell r.cur 40 := live.column (col := 63) (rhs := c 40) (by decide)
  have xr : cell r.cur 64 = cell r.cur 47 := live.column (col := 64) (rhs := c 47) (by decide)
  have same : cell r.cur 69 = cell r.cur 62 := live.column (col := 69) (rhs := c 62) (by decide)
  have yl : cell r.cur 70 = cell r.cur 40 := live.column (col := 70) (rhs := c 40) (by decide)
  have yr : cell r.cur 71 = cell r.cur 54 := live.column (col := 71) (rhs := c 54) (by decide)
  have req : ((140, [cell r.cur 47, cell r.cur 54]), (1 : F)) ∈ events :=
    live.request (bus := 140) (message := [c 47, c 54]) (by decide)
  simp only [total] at kinds
  rw [xl, xr] at x
  rw [yl, yr, same] at y
  rcases (babyBear_mul_eq_zero _ _).mp kinds with three | four
  · have tag : cell r.cur 62 = 3 := by grind
    have nodeX := x.max_of_tag tag
    have nodeY := y.max_of_tag tag
    have small : size (Levels.read traces (cell r.cur 47)) <
        size (Levels.read traces (cell r.cur 20)) := by
      rcases offset_size left with eq | lt
      · rw [eq, nodeX, size_max]
        omega
      · rw [nodeX, size_max] at lt
        omega
    rw [nodeX] at left
    rw [nodeY] at right
    exact .llt_rhs _ _ _ _ false (Levels.read traces (cell r.cur 40))
      (Levels.read traces (cell r.cur 47)) (Levels.read traces (cell r.cur 54)) left right
      (child req small)
  · have tag : cell r.cur 62 = 4 := by grind
    have nodeX := x.imax_of_tag tag
    have nodeY := y.imax_of_tag tag
    have small : size (Levels.read traces (cell r.cur 47)) <
        size (Levels.read traces (cell r.cur 20)) := by
      rcases offset_size left with eq | lt
      · rw [eq, nodeX, size_imax]
        omega
      · rw [nodeX, size_imax] at lt
        omega
    rw [nodeX] at left
    rw [nodeY] at right
    exact .llt_rhs _ _ _ _ true (Levels.read traces (cell r.cur 40))
      (Levels.read traces (cell r.cur 47)) (Levels.read traces (cell r.cur 54)) left right
      (child req small)

/-- Every unit request on the LLt bus is a strict order. -/
theorem Checked.orders (h : Checked key params pvs heights traces events) :
    Orders traces events := by
  have step : ∀ (bound : Nat) {u v : F}, size (Levels.read traces u) < bound →
      ((140, [u, v]), (1 : F)) ∈ events →
      LLt (Levels.read traces u) (Levels.read traces v) := by
    intro bound
    induction bound with
    | zero =>
      intro _ _ lt
      exact absurd lt (Nat.not_lt_zero _)
    | succ bound ih =>
      intro u v lt sent
      obtain ⟨m, row, live, bus, message⟩ :=
        provider_of_request h.batch h.inventory (by decide) sent
      have among : m ∈ [ltOffset, ltZero, ltMax, ltIMax, ltParam, ltLhs, ltRhs] :=
        on_bus live.listed bus
      simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ltOffset_sound h live message
      · exact ltZero_sound h live message
      · exact ltMax_sound h live message
      · exact ltIMax_sound h live message
      · exact ltParam_sound h live message
      · exact ltLhs_sound h live message
          (fun sent' smaller => ih (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ lt)) sent')
      · exact ltRhs_sound h live message
          (fun sent' smaller => ih (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ lt)) sent')
  unfold Orders
  intro u v sent
  exact step _ (Nat.lt_succ_self _) sent

#print axioms Checked.orders

end VLean.K.LevelNorm
