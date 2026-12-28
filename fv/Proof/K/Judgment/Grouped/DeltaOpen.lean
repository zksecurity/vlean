import Proof.K.Judgment.Grouped.Sides
import Proof.K.Judgment.Grouped.Apps

/-! `defeq-delta-nat`, member 12 of AIR 234, `Rule::delta_open`: a pinned
binary primitive applied to at most two arguments is unfolded on the left,
and the right side carries the guards of `Rule::other_side`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions
open Application (Store)
open Normal (Active)
open Stuck (complement)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- The need of the right side is set where its guard holds. -/
private theorem need_open (bin un ca cf st : Prop) [Decidable bin] [Decidable un]
    [Decidable ca] [Decidable cf] [Decidable st]
    (prim : bin ∨ un) (exclusive : ¬(bin ∧ un)) (evaluates : (ca ∧ cf) ∨ st) :
    ((if bin then (1 : F) else 0) + (if un then 1 else 0)) *
      (((if st then (1 : F) else 0) + (if ca then 1 else 0) * (if cf then 1 else 0)) +
        (((if ca then 1 else 0) * (if cf then 1 else 0)) * (if st then 1 else 0)) * (-1)) = 1 := by
  by_cases h1 : bin <;> by_cases h2 : un <;> by_cases h4 : ca <;> by_cases h5 : cf <;>
    by_cases h6 : st <;>
    simp only [h1, h2, h4, h5, h6, ite_true, ite_false] <;>
    first | decide | (exfalso; tauto)

theorem deltaOpen_row (h : Active params events deltaOpen r)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (types : Constants.checkDeclarationRanks key = true)
    (valuesAt : Delta.checkValueProviders key = true)
    (reader : d.readLevels = Arrays.readLevels traces)
    (classes : ReadsPrimitive d Γ.1 events) (natOp : Shape.ReadsNatOp d Γ.1 events)
    (inst : Constants.ReadsLInstS d traces events) (apps : ReadsApps d traces events)
    (safes : checkNatSafe key = true) (ranges : Normal.checkStuckRanks key = true)
    (normalRows : Normal.checkInventory key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 123).val)
    (values : Delta.ReadsConstValue key params pvs traces events d Γ (cell r.cur 123).val)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur 123).val)
    (normals : Normal.Below (d.reading traces) Γ events (cell r.cur 123).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 123).val)
    {mode : Bool} (strictMode : mode = true → cell r.cur 128 = 1) :
    DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 14)) (readExpr d traces (cell r.cur 39))
      mode := by
  obtain ⟨strict, flag⟩ := flag_of h (field := 102) (gate := 128) (by decide) (by decide)
  obtain ⟨p, head, positive, binary, value, type, instantiate⟩ :=
    primitive_value (site := openSite) (parent := 123) h store (by decide) (by decide)
      (by decide) (by decide) types valuesAt reader classes inst decl values earlier
  change readExpr d traces (cell r.cur 93) = .const (d.slot (cell r.cur 69)) [] at head
  -- The two spines over the argument array.
  have spine : readExpr d traces (cell r.cur 14) =
      (Arrays.readArray d traces (cell r.cur 32)).foldl VLean.Expr.app
        (readExpr d traces (cell r.cur 93)) :=
    apps (h.request (message := [c 93, c 32, c 14]) (by decide))
  have unfolded : readExpr d traces (cell r.cur 23) =
      (Arrays.readArray d traces (cell r.cur 32)).foldl VLean.Expr.app
        (readExpr d traces (cell r.cur 114)) :=
    apps (h.request (message := [c 114, c 32, c 23]) (by decide))
  rw [head] at spine
  obtain ⟨length, bound⟩ : (Arrays.readArray d traces (cell r.cur 32)).length =
      (cell r.cur 36).val ∧ (cell r.cur 36).val < 2 ^ 28 :=
    h.arrayLength store (start := 32) (by decide)
  have gap := h.bound (s := ⟨c 12, k 2 +ₑ c 36 *ₑ k (-1), 146, 147⟩) (by decide) h.live
  simp only [total] at gap
  have arity : (Arrays.readArray d traces (cell r.cur 32)).length ≤ 2 := by
    have sum : (2 : F) = ((2 : F) + cell r.cur 36 * (-1)) + cell r.cur 36 := by grind
    have vals := congrArg Fin.val sum
    rw [Fin.val_add] at vals
    have two : (2 : F).val = 2 := rfl
    rw [two] at vals
    rw [length]
    omega
  have pairTest := h.test (value := k (-2) +ₑ c 36) (bit := 148) (inverse := 149) (by decide)
  have pair : (Arrays.readArray d traces (cell r.cur 32)).length = 2 → cell r.cur 148 = 1 := by
    intro two
    have count : cell r.cur 36 = 2 := Fin.ext (length.symm.trans two)
    refine pairTest.trans (ite_eq_left ?_)
    simp only [total, count]
    decide
  -- Both sides closed.
  have closedA := closed_test h store (subject := 14) (bit := 212) (by decide) (by decide)
  have closedFull := closed_test h store (subject := 48) (bit := 214) (by decide) (by decide)
  have both := prod_eq h (x := c 212) (y := c 214) (out := 216) (by decide)
  simp only [total] at both
  have openPair : (Arrays.readArray d traces (cell r.cur 32)).length = 2 →
      ¬((readExpr d traces (cell r.cur 14)).fvb = 0 ∧
        (readExpr d traces (cell r.cur 48)).fvb = 0) := by
    rintro two ⟨closedLeft, closedRight⟩
    have zero : cell r.cur 216 = 0 :=
      Stuck.gated_zero h (gate := c 148) (e := c 216) (by decide) (pair two)
    rw [both, closedA, closedFull, ite_eq_left closedLeft, ite_eq_left closedRight] at zero
    exact absurd zero (by decide)
  have lazy : (Arrays.readArray d traces (cell r.cur 32)).length = 2 → strict = false := by
    intro two
    have zero : cell r.cur 128 = 0 :=
      Stuck.gated_zero h (gate := c 148) (e := c 128) (by decide) (pair two)
    rw [flag] at zero
    cases strict with
    | false => rfl
    | true => exact absurd zero (by decide)
  have rest := optional_defeq h routing (site := openRest) (parent := 123) (strictCol := 128)
    (by decide) (by decide) (by decide) (by decide) flag earlier
  change (readExpr d traces (cell r.cur 23) ≠ readExpr d traces (cell r.cur 39) →
    DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 23)) (readExpr d traces (cell r.cur 39))
      strict) at rest
  rw [unfolded] at rest
  have reduce := Stuck.optionalRed h routing (site := openFull) (parent := 123) (Γ := Γ)
    (d := d) (by decide) (by decide) (by decide) (by decide) earlier
  -- The class of the reduced right side and its guards.
  have cls := SubjectSite.classified (site := openSubject) h store reader classes natOp
    (by decide) (by decide)
  change Classified Γ.1 (readExpr d traces (cell r.cur 48)) (cell r.cur 208)
    (cell r.cur 210) at cls
  have prim : cell r.cur 211 = cell r.cur 208 + cell r.cur 210 := by
    have zero := h.poly (e := (c 208 +ₑ c 210) -ₑ c 211) (by decide)
    simp only [total] at zero
    grind
  have closedStrict := prod_eq h (x := c 216) (y := c 128) (out := 217) (by decide)
  have need := prod_eq h (x := c 208 +ₑ c 210) (y := (c 128 +ₑ c 216) +ₑ c 217 *ₑ k (-1))
    (out := 218) (by decide)
  simp only [total] at closedStrict need
  rw [closedStrict, both, cls.binary, cls.unary, closedA, closedFull, flag] at need
  have safety := safe_premise h store routing safes ranges (site := openSafe) (parent := 123)
    (need := c 218) (by decide) (by decide) (by decide) (by decide) (by decide)
    (needed := primitiveClass Γ.1 (readExpr d traces (cell r.cur 48)) ≠ 0 ∧
      (((readExpr d traces (cell r.cur 14)).fvb = 0 ∧
        (readExpr d traces (cell r.cur 48)).fvb = 0) ∨ strict = true))
    (fun ⟨nonzero, evaluates⟩ =>
      need.trans (need_open _ _ _ _ _ (cls.primitive nonzero) (fun two => two.1.2 two.2)
        evaluates))
    earlier stuckEarlier
  have guard : primitiveClass Γ.1 (readExpr d traces (cell r.cur 48)) = 0 →
      Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 48)) 2 := by
    intro zero
    refine normal_premise h store normalRows (gate := complement 211) (subject := 48)
      (rank := 225) (parent := 123) (by decide) (by decide) (by decide) ?_ normals
    simp only [total, complement]
    rw [prim, cls.binary, cls.unary, zero]
    decide
  have output : DefEqOutput (readExpr d traces (cell r.cur 14))
      (readExpr d traces (cell r.cur 39)) strict mode := by
    refine ⟨Stuck.closed h store (subject := 14) (by decide) (by decide),
      Stuck.closed h store (subject := 39) (by decide) (by decide), ?_⟩
    cases mode with
    | false => exact .inl rfl
    | true =>
      have on := strictMode rfl
      rw [flag] at on
      cases strict with
      | true => exact .inr rfl
      | false => exact absurd on (by decide)
  exact Recursive.baseFull (.defeq_delta_nat (d.slot (cell r.cur 69)) p
    (readExpr d traces (cell r.cur 114)) (readExpr d traces (cell r.cur 105))
    (readExpr d traces (cell r.cur 14)) (readExpr d traces (cell r.cur 39))
    (readExpr d traces (cell r.cur 48)) (readExpr d traces (cell r.cur 60))
    (Arrays.readArray d traces (cell r.cur 32)) strict mode positive binary value type
    instantiate spine.symm arity rest reduce openPair lazy safety guard output)

end VLean.K.Judgment.Grouped
