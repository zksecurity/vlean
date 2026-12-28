import Proof.K.Judgment.StringRules.Expansion

/-! The two DefEq registers of AIR 233, `defeq-string` in mode zero and in
strict mode. The expansion of the literal, its optional reduction, the
optional comparison of the reduct with the right side and the ConstType
premise of `String.ofList` all lie strictly below the rank of the row. The
right side names `String.ofList` explicitly, so the row does not read its
axiom set. The provider of the requested expansion does, for the constant at
the same address. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context)
open LevelNorm (Member Split on eq need natural)
open Normal (Active)
open Stuck (complement)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- The comparison of the reduct with the right side. Equal identifiers
decode to equal terms. Otherwise the row requests the comparison below its
rank, in the mode of its strict flag. -/
private theorem tail (h : Active params events defeq r)
    (routing : Routing key params pvs traces events) {strict : Bool}
    (flag : cell r.cur 50 = if strict then 1 else 0)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 45).val) :
    readExpr d traces (cell r.cur 33) ≠ readExpr d traces (cell r.cur 15) →
      DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 33)) (readExpr d traces (cell r.cur 15))
        strict := by
  intro different
  have live : cell r.cur 3 = 1 := h.live
  have ids : cell r.cur 33 ≠ cell r.cur 15 :=
    fun same => different (congrArg (readExpr d traces) same)
  have nz : total params r defeqDifference ≠ 0 := by
    simp only [defeqDifference, total]
    grind
  have indicator := h.test (value := defeqDifference) (bit := 99) (inverse := 100) (by decide)
  rw [ite_eq_right nz] at indicator
  have gate : cell r.cur 101 = 1 := by
    have z := h.poly (e := complement 99 -ₑ c 101) (by decide)
    simp only [complement, total, indicator] at z
    grind
  have sent : ((21, [cell r.cur 33, cell r.cur 15, cell r.cur 50, cell r.cur 102]),
      (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      Stuck.gated_request h (gate := c 101) (bus := 21) (msg := [c 33, c 15, c 50, c 102])
        (by decide) gate
  rw [flag] at sent
  obtain ⟨bound, supplies⟩ := routing.ranked (bus := 21)
    (pre := [cell r.cur 33, cell r.cur 15, if strict then 1 else 0]) (by decide) sent
  have lt : (cell r.cur 102).val < (cell r.cur 45).val :=
    Stuck.smaller h (gate := c 3 *ₑ c 101) (parent := 45) (rank := 102) (by decide) (by decide)
      (by simp only [total, live, gate, Fin.one_mul]) bound
  exact ih.defeq lt supplies

/-- The AIR 233 case of `Remaining.defeq`: a string literal is compared
with an application of `String.ofList` through its expansion. -/
theorem defeq_string_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F} {mode : Bool}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (reads : RankedReads key params pvs heights traces events d Γ rank.val)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, rank])
    (selected : route.air = 233)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    DefEq Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) mode := by
  obtain ⟨h, rfl, rfl, rfl, strictMode⟩ := defeq_of_provider inventory routing provider selected
  let v := cell (frameAt trace pv j).cur
  obtain ⟨strict, bit⟩ := Stuck.bit h (col := 42) (by decide)
  have copy : v 42 = v 50 := h.column (rhs := c 50) (by decide)
  have flag : v 50 = if strict then 1 else 0 := copy.symm.trans bit
  have output : mode = false ∨ strict = true := by
    cases mode with
    | false => exact .inl rfl
    | true =>
      have one := strictMode rfl
      cases strict with
      | false => exact absurd (flag.symm.trans one) (by decide)
      | true => exact .inr rfl
  have expSent : ((117, [v 6, v 24, v 51]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 117) (message := [c 6, c 24, c 51]) (by decide)
  have expLt : (v 51).val < (v 45).val :=
    Stuck.smaller h (gate := c 3) (parent := 45) (rank := 51) (by decide) (by decide) h.live
      (expansionRank reads.store.batch inventory expSent)
  obtain ⟨str, expansion⟩ :=
    expansion_of_request inventory routing reads decl ih expSent expLt.le
  have right : readExpr d traces (v 15) =
      .app (readExpr d traces (v 17)) (readExpr d traces (v 18)) :=
    app_record h reads.store (start := 15) (by decide) (by decide)
  have head : readExpr d traces (v 17) = .const (d.slot (v 55)) [] :=
    defeqHead.shape h (parent := 45) (by decide) reads.store reads.levels reads.reader
      reads.arrays
  have headDecl : stringConstant Γ.1 (d.slot (v 55)) .ofList 0 (v 90).val :=
    defeqHead.declared h (parent := 45) (by decide) reads.store reads.ranks decl
      reads.types ih (ofList_of_request reads expSent expLt.le)
  have step : readExpr d traces (v 24) = readExpr d traces (v 33) ∨
      Red Γ.1 Γ.2 (readExpr d traces (v 24)) (readExpr d traces (v 33)) :=
    Stuck.optionalRed h routing (site := defeqRed) (parent := 45) (by decide) (by decide)
      (by decide) (by decide) ih
  have rest := tail h routing flag ih
  have closedLeft : (readExpr d traces (v 6)).lbr = 0 :=
    Stuck.closed h reads.store (subject := 6) (by decide) (by decide)
  have closedRight : (readExpr d traces (v 15)).lbr = 0 :=
    Stuck.closed h reads.store (subject := 15) (by decide) (by decide)
  change DefEq Γ.1 Γ.2 (readExpr d traces (v 6)) (readExpr d traces (v 15)) mode
  rw [right, head] at rest closedRight ⊢
  rw [str] at closedLeft ⊢
  exact Recursive.baseFull (.defeq_string _ _ _ _ _ _ strict mode expansion headDecl step rest
    ⟨closedLeft, closedRight, output⟩)

end VLean.K.Judgment.StringRules
