import Proof.K.LevelNorm.Facts

/-! Every unit request on the LOffset bus is an offset. Its providers are
the two standalone AIRs 105 and 106. The successor rule requests the offset
of the predecessor, a smaller level. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Swirl Expressions Core
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame}

/-- rule/simplify.rs `Rule::level_simplification("loffset", "base")`. -/
theorem offsetBase_sound (h : Checked key params pvs heights traces events)
    (live : Live params events offsetBase r) {l b n : F}
    (message : offsetBase.message.map (total params r) = [l, b, n]) :
    LOffset (Levels.read traces l) (Levels.read traces b) n.val := by
  have eqs : [cell r.cur 1, cell r.cur 1, (0 : F)] = [l, b, n] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 1) (cell r.cur 2) (cell r.cur 3)
      (cell r.cur 4) := live.shape h.batch h.levels (start := 1) (by decide)
  have kind : cell r.cur 2 ≠ 2 :=
    live.kind_ne (kind := 2) (tag := 2) (ind := 8) (fun _ mem => mem)
  exact .loffset_base _ (shape.not_succ kind)

/-- rule/simplify.rs `Rule::level_simplification("loffset", "succ")`. -/
theorem offsetSucc_sound (h : Checked key params pvs heights traces events)
    (live : Live params events offsetSucc r) {l b n : F}
    (message : offsetSucc.message.map (total params r) = [l, b, n])
    (child : ∀ {l' b' n' : F}, ((112, [l', b', n']), (1 : F)) ∈ events →
      size (Levels.read traces l') < size (Levels.read traces l) →
      LOffset (Levels.read traces l') (Levels.read traces b') n'.val) :
    LOffset (Levels.read traces l) (Levels.read traces b) n.val := by
  have eqs : [cell r.cur 18, cell r.cur 8, (1 : F) + cell r.cur 15] = [l, b, n] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 18) (cell r.cur 19) (cell r.cur 20)
      (cell r.cur 21) := live.shape h.batch h.levels (start := 18) (by decide)
  have tag : cell r.cur 19 = 2 := live.column (col := 19) (rhs := k 2) (by decide)
  have link : cell r.cur 20 = cell r.cur 1 := live.column (col := 20) (rhs := c 1) (by decide)
  have node := shape.succ_of_tag tag
  rw [link] at node
  have req : ((112, [cell r.cur 1, cell r.cur 8, cell r.cur 15]), (1 : F)) ∈ events :=
    live.request (bus := 112) (message := [c 1, c 8, c 15]) (by decide)
  have bound : (cell r.cur 15).val < 2 ^ 28 := live.bound (col := 15) (by decide)
  have grows := size_succ (Levels.read traces (cell r.cur 1))
  have inner := child req (by rw [node]; omega)
  rw [valAddOne bound, node]
  exact .loffset_succ _ _ _ inner

/-- Every unit request on the LOffset bus is an offset. -/
theorem Checked.offsets (h : Checked key params pvs heights traces events) :
    Offsets traces events := by
  have step : ∀ (bound : Nat) {l b n : F}, size (Levels.read traces l) < bound →
      ((112, [l, b, n]), (1 : F)) ∈ events →
      LOffset (Levels.read traces l) (Levels.read traces b) n.val := by
    intro bound
    induction bound with
    | zero =>
      intro _ _ _ lt
      exact absurd lt (Nat.not_lt_zero _)
    | succ bound ih =>
      intro l b n lt sent
      obtain ⟨m, row, live, bus, message⟩ :=
        provider_of_request h.batch h.inventory (by decide) sent
      have among : m ∈ [offsetBase, offsetSucc] := on_bus live.listed bus
      simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      · exact offsetBase_sound h live message
      · exact offsetSucc_sound h live message
          (fun sent' smaller => ih (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ lt)) sent')
  unfold Offsets
  intro l b n sent
  exact step _ (Nat.lt_succ_self _) sent

#print axioms Checked.offsets

end VLean.K.LevelNorm
