import Proof.K.LevelNorm.Facts

/-! Every unit request on the LFlat bus is a leaf of a `max` tree. The two
child rules request the leaf of a child, a smaller level. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Swirl Expressions Core
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame}

/-- rule/order.rs `Rule::level_leaf("leaf")`. -/
theorem flatLeaf_sound (h : Checked key params pvs heights traces events)
    (live : Live params events flatLeaf r) {u t : F}
    (message : flatLeaf.message.map (total params r) = [u, t]) :
    LFlat (Levels.read traces u) (Levels.read traces t) := by
  have eqs : [cell r.cur 20, cell r.cur 20] = [u, t] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 20) (cell r.cur 21) (cell r.cur 22)
      (cell r.cur 23) := live.shape h.batch h.levels (start := 20) (by decide)
  have kind : cell r.cur 21 ≠ 3 :=
    live.kind_ne (kind := 21) (tag := 3) (ind := 27) (fun _ mem => mem)
  exact .lflat_leaf _ (shape.not_max kind)

/-- rule/order.rs `Rule::level_leaf("l")`. -/
theorem flatL_sound (h : Checked key params pvs heights traces events)
    (live : Live params events flatL r) {u t : F}
    (message : flatL.message.map (total params r) = [u, t])
    (child : ∀ {u' t' : F}, ((141, [u', t']), (1 : F)) ∈ events →
      size (Levels.read traces u') < size (Levels.read traces u) →
      LFlat (Levels.read traces u') (Levels.read traces t')) :
    LFlat (Levels.read traces u) (Levels.read traces t) := by
  have eqs : [cell r.cur 34, cell r.cur 41] = [u, t] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 34) (cell r.cur 35) (cell r.cur 36)
      (cell r.cur 37) := live.shape h.batch h.levels (start := 34) (by decide)
  have tag : cell r.cur 35 = 3 := live.column (col := 35) (rhs := k 3) (by decide)
  have left : cell r.cur 36 = cell r.cur 20 := live.column (col := 36) (rhs := c 20) (by decide)
  have right : cell r.cur 37 = cell r.cur 27 := live.column (col := 37) (rhs := c 27) (by decide)
  have node := shape.max_of_tag tag
  rw [left, right] at node
  have req : ((141, [cell r.cur 20, cell r.cur 41]), (1 : F)) ∈ events :=
    live.request (bus := 141) (message := [c 20, c 41]) (by decide)
  have inner := child req (by rw [node, size_max]; omega)
  rw [node]
  exact .lflat_l _ _ _ inner

/-- rule/order.rs `Rule::level_leaf("r")`. -/
theorem flatR_sound (h : Checked key params pvs heights traces events)
    (live : Live params events flatR r) {u t : F}
    (message : flatR.message.map (total params r) = [u, t])
    (child : ∀ {u' t' : F}, ((141, [u', t']), (1 : F)) ∈ events →
      size (Levels.read traces u') < size (Levels.read traces u) →
      LFlat (Levels.read traces u') (Levels.read traces t')) :
    LFlat (Levels.read traces u) (Levels.read traces t) := by
  have eqs : [cell r.cur 34, cell r.cur 41] = [u, t] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 34) (cell r.cur 35) (cell r.cur 36)
      (cell r.cur 37) := live.shape h.batch h.levels (start := 34) (by decide)
  have tag : cell r.cur 35 = 3 := live.column (col := 35) (rhs := k 3) (by decide)
  have left : cell r.cur 36 = cell r.cur 20 := live.column (col := 36) (rhs := c 20) (by decide)
  have right : cell r.cur 37 = cell r.cur 27 := live.column (col := 37) (rhs := c 27) (by decide)
  have node := shape.max_of_tag tag
  rw [left, right] at node
  have req : ((141, [cell r.cur 27, cell r.cur 41]), (1 : F)) ∈ events :=
    live.request (bus := 141) (message := [c 27, c 41]) (by decide)
  have inner := child req (by rw [node, size_max]; omega)
  rw [node]
  exact .lflat_r _ _ _ inner

/-- Every unit request on the LFlat bus is a leaf. -/
theorem Checked.flats (h : Checked key params pvs heights traces events) :
    Flats traces events := by
  have step : ∀ (bound : Nat) {u t : F}, size (Levels.read traces u) < bound →
      ((141, [u, t]), (1 : F)) ∈ events →
      LFlat (Levels.read traces u) (Levels.read traces t) := by
    intro bound
    induction bound with
    | zero =>
      intro _ _ lt
      exact absurd lt (Nat.not_lt_zero _)
    | succ bound ih =>
      intro u t lt sent
      obtain ⟨m, row, live, bus, message⟩ :=
        provider_of_request h.batch h.inventory (by decide) sent
      have among : m ∈ [flatLeaf, flatL, flatR] := on_bus live.listed bus
      simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl
      · exact flatLeaf_sound h live message
      · exact flatL_sound h live message
          (fun sent' smaller => ih (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ lt)) sent')
      · exact flatR_sound h live message
          (fun sent' smaller => ih (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ lt)) sent')
  unfold Flats
  intro u t sent
  exact step _ (Nat.lt_succ_self _) sent

#print axioms Checked.flats

end VLean.K.LevelNorm
