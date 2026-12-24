import Proof.K.LevelNorm.Offset

/-! Every unit request on the LDomN bus is a domination of a normal form by
an array of normal forms. The `max` rule requests the domination of both
children, which are smaller levels. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Swirl Expressions Core
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame}

/-- rule/order.rs `Rule::level_domination(true, "max")`. -/
theorem domNMax_sound (h : Checked key params pvs heights traces events)
    (live : Live params events domNMax r) {u args : F}
    (message : domNMax.message.map (total params r) = [u, args])
    (child : ∀ {u' args' : F}, ((146, [u', args']), (1 : F)) ∈ events →
      size (Levels.read traces u') < size (Levels.read traces u) →
      LDomN (Levels.read traces u') (Arrays.readLevels traces args')) :
    LDomN (Levels.read traces u) (Arrays.readLevels traces args) := by
  have eqs : [cell r.cur 40, cell r.cur 27] = [u, args] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 40) (cell r.cur 41) (cell r.cur 42)
      (cell r.cur 43) := live.shape h.batch h.levels (start := 40) (by decide)
  have tag : cell r.cur 41 = 3 := live.column (col := 41) (rhs := k 3) (by decide)
  have left : cell r.cur 42 = cell r.cur 20 := live.column (col := 42) (rhs := c 20) (by decide)
  have right : cell r.cur 43 = cell r.cur 33 := live.column (col := 43) (rhs := c 33) (by decide)
  have node := shape.max_of_tag tag
  rw [left, right] at node
  have reqL : ((146, [cell r.cur 20, cell r.cur 27]), (1 : F)) ∈ events :=
    live.request (bus := 146) (message := [c 20, c 27]) (by decide)
  have reqR : ((146, [cell r.cur 33, cell r.cur 27]), (1 : F)) ∈ events :=
    live.request (bus := 146) (message := [c 33, c 27]) (by decide)
  have domL := child reqL (by rw [node, size_max]; omega)
  have domR := child reqR (by rw [node, size_max]; omega)
  rw [node]
  exact .ldomn_max _ _ _ domL domR

/-- rule/order.rs `Rule::level_domination(true, "leaf")`. -/
theorem domNLeaf_sound (h : Checked key params pvs heights traces events)
    (live : Live params events domNLeaf r) {u args : F}
    (message : domNLeaf.message.map (total params r) = [u, args]) :
    LDomN (Levels.read traces u) (Arrays.readLevels traces args) := by
  have eqs : [cell r.cur 20, cell r.cur 27] = [u, args] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 20) (cell r.cur 21) (cell r.cur 22)
      (cell r.cur 23) := live.shape h.batch h.levels (start := 20) (by decide)
  have base : Shape (Levels.read traces) (cell r.cur 33) (cell r.cur 34) (cell r.cur 35)
      (cell r.cur 36) := live.shape h.batch h.levels (start := 33) (by decide)
  have kind : cell r.cur 21 ≠ 3 :=
    live.kind_ne (kind := 21) (tag := 3) (ind := 63) (fun _ mem => List.mem_append_left _ mem)
  have entry : LGet (Arrays.readLevels traces (cell r.cur 27)) (cell r.cur 47).val
      (Levels.read traces (cell r.cur 56)) :=
    Arrays.lget h.batch h.arrays h.get
      (live.request (bus := 9) (message := [c 27, c 47, c 56]) (by decide))
  have left : LOffset (Levels.read traces (cell r.cur 20)) (Levels.read traces (cell r.cur 33))
      (cell r.cur 50).val :=
    h.offsets (live.request (bus := 112) (message := [c 20, c 33, c 50]) (by decide))
  have right : LOffset (Levels.read traces (cell r.cur 56)) (Levels.read traces (cell r.cur 40))
      (cell r.cur 53).val :=
    h.offsets (live.request (bus := 112) (message := [c 56, c 40, c 53]) (by decide))
  have leftBound : (cell r.cur 50).val < 2 ^ 28 := live.bound (col := 50) (by decide)
  have gap : (total params r (.add (.mul (c 50) (k (-1))) (c 53))).val < 2 ^ 28 :=
    live.range ⟨c 19, .add (.mul (c 50) (k (-1))) (c 53), 65, 66⟩ (by decide) live.active
  have numeral := live.poly (e := .mul (c 34) (c 67)) (by decide)
  have pick := live.poly
    (e := .mul (.add (k 1) (.mul (c 67) (k (-1)))) (.add (.mul (c 33) (k (-1))) (c 40)))
    (by decide)
  simp only [total] at gap numeral pick
  have order := le28 (left := cell r.cur 50) (right := cell r.cur 53) leftBound gap (by grind)
  refine .ldomn_leaf _ _ _ _ _ _ _ _ (shape.not_max kind) entry left right order ?_
  rcases (babyBear_mul_eq_zero _ _).mp pick with one | same
  · have indicator : cell r.cur 67 = 1 := by grind
    rw [indicator] at numeral
    exact .inl (base.zero_of_tag (by grind))
  · have eq : cell r.cur 40 = cell r.cur 33 := by grind
    exact .inr (congrArg (Levels.read traces) eq)

/-- Every unit request on the LDomN bus is a domination. -/
theorem Checked.dominations (h : Checked key params pvs heights traces events) :
    Dominations traces events := by
  have step : ∀ (bound : Nat) {u args : F}, size (Levels.read traces u) < bound →
      ((146, [u, args]), (1 : F)) ∈ events →
      LDomN (Levels.read traces u) (Arrays.readLevels traces args) := by
    intro bound
    induction bound with
    | zero =>
      intro _ _ lt
      exact absurd lt (Nat.not_lt_zero _)
    | succ bound ih =>
      intro u args lt sent
      obtain ⟨m, row, live, bus, message⟩ :=
        provider_of_request h.batch h.inventory (by decide) sent
      have among : m ∈ [domNMax, domNLeaf] := on_bus live.listed bus
      simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      · exact domNMax_sound h live message
          (fun sent' smaller => ih (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ lt)) sent')
      · exact domNLeaf_sound h live message
  unfold Dominations
  intro u args sent
  exact step _ (Nat.lt_succ_self _) sent

#print axioms Checked.dominations

end VLean.K.LevelNorm
