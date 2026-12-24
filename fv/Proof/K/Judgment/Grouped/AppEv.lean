import Proof.K.Judgment.Grouped.Sides

/-! `defeq-app-ev`, member 11 of AIR 234: application congruence with the
evaluation guards of `Rule::congruence_sides`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions
open Application (Store)
open Normal (Active)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- The need of the left side is set where the guard of the left side holds. -/
private theorem need_left (bin ua ub ca cb st : Prop) [Decidable bin] [Decidable ua]
    [Decidable ub] [Decidable ca] [Decidable cb] [Decidable st]
    (prim : bin ∨ ua) (exclusive : ¬(bin ∧ ua)) (noOffset : ¬(ua ∧ ub))
    (evaluates : (ca ∧ cb) ∨ st) :
    (((if bin then (1 : F) else 0) + (if ua then 1 else 0)) +
        ((if ua then 1 else 0) * (if ub then 1 else 0)) * (-1)) *
      (((if st then (1 : F) else 0) + (if ca then 1 else 0) * (if cb then 1 else 0)) +
        (((if ca then 1 else 0) * (if cb then 1 else 0)) * (if st then 1 else 0)) * (-1)) = 1 := by
  by_cases h1 : bin <;> by_cases h2 : ua <;> by_cases h3 : ub <;> by_cases h4 : ca <;>
    by_cases h5 : cb <;> by_cases h6 : st <;>
    simp only [h1, h2, h3, h4, h5, h6, ite_true, ite_false] <;>
    first | decide | (exfalso; tauto)

private theorem need_right (bin ua ub ca cb st : Prop) [Decidable bin] [Decidable ua]
    [Decidable ub] [Decidable ca] [Decidable cb] [Decidable st]
    (prim : bin ∨ ub) (exclusive : ¬(bin ∧ ub)) (noOffset : ¬(ua ∧ ub))
    (evaluates : (ca ∧ cb) ∨ st) :
    (((if bin then (1 : F) else 0) + (if ub then 1 else 0)) +
        ((if ua then 1 else 0) * (if ub then 1 else 0)) * (-1)) *
      (((if st then (1 : F) else 0) + (if ca then 1 else 0) * (if cb then 1 else 0)) +
        (((if ca then 1 else 0) * (if cb then 1 else 0)) * (if st then 1 else 0)) * (-1)) = 1 := by
  by_cases h1 : bin <;> by_cases h2 : ua <;> by_cases h3 : ub <;> by_cases h4 : ca <;>
    by_cases h5 : cb <;> by_cases h6 : st <;>
    simp only [h1, h2, h3, h4, h5, h6, ite_true, ite_false] <;>
    first | decide | (exfalso; tauto)

/-- A classified subject of class zero enables its Normal premise. -/
theorem Classified.unclassified {env : Environment} {e : VLean.Expr} {binary unary : F}
    (h : Classified env e binary unary) (zero : primitiveClass env e = 0) :
    (1 + binary * (-1)) + unary * (-1) = 1 := by
  rw [h.binary, h.unary, zero]
  decide

/-- A subject of nonzero class has one of the two outputs. -/
theorem Classified.primitive {env : Environment} {e : VLean.Expr} {binary unary : F}
    (_ : Classified env e binary unary) (nonzero : primitiveClass env e ≠ 0) :
    (primitiveClass env e ≠ 0 ∧ primitiveClass env e ≠ 15) ∨ primitiveClass env e = 15 := by
  by_cases fifteen : primitiveClass env e = 15
  · exact .inr fifteen
  · exact .inl ⟨nonzero, fifteen⟩

theorem appEv_row (h : Active params events appEv r)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (reader : d.readLevels = Arrays.readLevels traces)
    (classes : ReadsPrimitive d Γ.1 events) (natOp : Shape.ReadsNatOp d Γ.1 events)
    (safes : checkNatSafe key = true) (ranges : Normal.checkStuckRanks key = true)
    (normalRows : Normal.checkInventory key = true)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur 95).val)
    (normals : Normal.Below (d.reading traces) Γ events (cell r.cur 95).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 95).val)
    {mode : Bool} (strictMode : mode = true → cell r.cur 100 = 1) :
    DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 14)) (readExpr d traces (cell r.cur 35))
      mode := by
  obtain ⟨strict, flag⟩ := flag_of h (field := 74) (gate := 100) (by decide) (by decide)
  have a := app_read h store (node := 14) (fn := 56) (arg := 77) (by decide) (by decide)
  have b := app_read h store (node := 35) (fn := 65) (arg := 86) (by decide) (by decide)
  have functions := optional_defeq h routing (site := appFunctions) (parent := 95)
    (strictCol := 100) (by decide) (by decide) (by decide) (by decide) flag earlier
  have arguments := optional_defeq h routing (site := appArguments) (parent := 95)
    (strictCol := 100) (by decide) (by decide) (by decide) (by decide) flag earlier
  have left := TopSite.classified (site := appLeft) h store reader classes natOp (by decide)
    (by decide) (readExpr d traces (cell r.cur 77))
  have right := TopSite.classified (site := appRight) h store reader classes natOp
    (by decide) (by decide) (readExpr d traces (cell r.cur 86))
  change Classified Γ.1 (.app (readExpr d traces (cell r.cur 56))
    (readExpr d traces (cell r.cur 77))) (cell r.cur 148) (cell r.cur 150) at left
  change Classified Γ.1 (.app (readExpr d traces (cell r.cur 65))
    (readExpr d traces (cell r.cur 86))) (cell r.cur 186) (cell r.cur 188) at right
  rw [← a] at left
  rw [← b] at right
  have closedA := closed_test h store (subject := 14) (bit := 190) (by decide) (by decide)
  have closedB := closed_test h store (subject := 35) (bit := 192) (by decide) (by decide)
  have offset := prod_eq h (x := c 150) (y := c 188) (out := 189) (by decide)
  have closed := prod_eq h (x := c 190) (y := c 192) (out := 194) (by decide)
  have closedStrict := prod_eq h (x := c 194) (y := c 100) (out := 195) (by decide)
  have needA := prod_eq h (x := (c 148 +ₑ c 150) +ₑ c 189 *ₑ k (-1)) (y := either 100 194 195)
    (out := 196) (by decide)
  have needB := prod_eq h (x := (c 186 +ₑ c 188) +ₑ c 189 *ₑ k (-1)) (y := either 100 194 195)
    (out := 197) (by decide)
  simp only [total, either] at offset closed closedStrict needA needB
  rw [closedStrict, closed, offset, left.binary, left.unary, right.unary, closedA, closedB,
    flag] at needA
  rw [closedStrict, closed, offset, right.binary, left.unary, right.unary, closedA, closedB,
    flag] at needB
  have safeA := safe_premise h store routing safes ranges (site := appSafeLeft) (parent := 95)
    (need := c 196) (by decide) (by decide) (by decide) (by decide) (by decide)
    (needed := primitiveClass Γ.1 (readExpr d traces (cell r.cur 14)) ≠ 0 ∧
      ¬(primitiveClass Γ.1 (readExpr d traces (cell r.cur 14)) = 15 ∧
        primitiveClass Γ.1 (readExpr d traces (cell r.cur 35)) = 15) ∧
      (((readExpr d traces (cell r.cur 14)).fvb = 0 ∧
        (readExpr d traces (cell r.cur 35)).fvb = 0) ∨ strict = true))
    (fun ⟨prim, noOffset, evaluates⟩ =>
      needA.trans (need_left _ _ _ _ _ _ (left.primitive prim) (fun both => both.1.2 both.2)
        noOffset evaluates))
    earlier stuckEarlier
  have safeB := safe_premise h store routing safes ranges (site := appSafeRight) (parent := 95)
    (need := c 197) (by decide) (by decide) (by decide) (by decide) (by decide)
    (needed := primitiveClass Γ.1 (readExpr d traces (cell r.cur 35)) ≠ 0 ∧
      ¬(primitiveClass Γ.1 (readExpr d traces (cell r.cur 14)) = 15 ∧
        primitiveClass Γ.1 (readExpr d traces (cell r.cur 35)) = 15) ∧
      (((readExpr d traces (cell r.cur 14)).fvb = 0 ∧
        (readExpr d traces (cell r.cur 35)).fvb = 0) ∨ strict = true))
    (fun ⟨prim, noOffset, evaluates⟩ =>
      needB.trans (need_right _ _ _ _ _ _ (right.primitive prim) (fun both => both.1.2 both.2)
        noOffset evaluates))
    earlier stuckEarlier
  have normalA : primitiveClass Γ.1 (readExpr d traces (cell r.cur 14)) = 0 →
      Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 14)) 2 :=
    fun zero => normal_premise h store normalRows (gate := unclassified appLeft.inner)
      (subject := 14) (rank := 210) (parent := 95) (by decide) (by decide) (by decide)
      (left.unclassified zero) normals
  have normalB : primitiveClass Γ.1 (readExpr d traces (cell r.cur 35)) = 0 →
      Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 35)) 2 :=
    fun zero => normal_premise h store normalRows (gate := unclassified appRight.inner)
      (subject := 35) (rank := 213) (parent := 95) (by decide) (by decide) (by decide)
      (right.unclassified zero) normals
  have sides : congruenceSides Γ.1 (Recursive.NatSafe (Recursive.Full Γ.1 Γ.2))
      (Recursive.Normal (Recursive.Full Γ.1 Γ.2)) (readExpr d traces (cell r.cur 14))
      (readExpr d traces (cell r.cur 35)) (readExpr d traces (cell r.cur 26))
      (readExpr d traces (cell r.cur 47)) strict := by
    unfold congruenceSides
    exact ⟨safeA, safeB, normalA, normalB⟩
  have output : DefEqOutput (readExpr d traces (cell r.cur 14))
      (readExpr d traces (cell r.cur 35)) strict mode := by
    refine ⟨Stuck.closed h store (subject := 14) (by decide) (by decide),
      Stuck.closed h store (subject := 35) (by decide) (by decide), ?_⟩
    cases mode with
    | false => exact .inl rfl
    | true =>
      have on := strictMode rfl
      rw [flag] at on
      cases strict with
      | true => exact .inr rfl
      | false => exact absurd on (by decide)
  rw [a, b] at sides output ⊢
  exact Recursive.baseFull (.defeq_app_ev _ _ _ _ _ _ strict mode functions arguments sides
    output)

end VLean.K.Judgment.Grouped
