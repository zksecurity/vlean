import Proof.K.Judgment.Constants.DeclarationRanks

/-! The two standalone constant typing AIRs from `Rule::typing`.
Their columns and requests coincide, except for the conclusion bus. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Constants
open Swirl Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def layout (air : Nat) : Rule.Layout where
  air := air
  left := 34
  right := 1
  rank := 61
  reads := [
    .request 7 (List.range' 10 24) (c 0),
    Rule.record 46,
    .request 6 (List.range' 55 6) (c 0),
    equalWhen 0 35 (k 3),
    equalWhen 0 36 (c 10),
    equalWhen 0 37 (c 55),
    equalWhen 0 59 (c 43),
    .request 24 [10, 43, 46, 66] (c 0),
    Rule.smaller 61 66,
    .request 109 [46, 55, 1] (c 0)]

private def typingRoute (air bus : Nat) : Route :=
  ⟨air, 15, bus, [c 34, c 1, c 61], 69, .standalone 0⟩

private def typingMatches (key : OracleCircuit) (air bus : Nat) : Bool :=
  (layout air).matches key &&
  (key.circuit.airs[air]?).any fun a =>
    decide (a.interactions[15]? = some (typingRoute air bus).provider)

def checkInventory (key : OracleCircuit) : Bool :=
  typingMatches key 137 18 && typingMatches key 147 19 && checkDeclarationRanks key

#guard Generated.candidateCircuit.any checkInventory

variable {events : List Event} {params : Array F} {r : Frame}

/-- The requests and equations used to interpret either constant provider.
The declaration rank is the field on bus 24. The slot-store record has its
own rank and is kept intact for the declaration interpretation. -/
structure Active (events : List Event) (r : Frame) : Prop where
  subject : Application.ExprRequest events r 34
  result : Application.ExprRequest events r 1
  ty : Application.ExprRequest events r 46
  slot : ((7, L.cols r.cur 10 24), (1 : F)) ∈ events
  levels : ((6, [cell r.cur 55, cell r.cur 56, cell r.cur 57, cell r.cur 58,
    cell r.cur 59, cell r.cur 60]), (1 : F)) ∈ events
  declaration : ((24, [cell r.cur 10, cell r.cur 43, cell r.cur 46, cell r.cur 66]),
    (1 : F)) ∈ events
  instantiate : ((109, [cell r.cur 46, cell r.cur 55, cell r.cur 1]), (1 : F)) ∈ events
  tag : cell r.cur 35 = 3
  subjectSlot : cell r.cur 36 = cell r.cur 10
  subjectLevels : cell r.cur 37 = cell r.cur 55
  arity : cell r.cur 59 = cell r.cur 43
  subjectClosed : cell r.cur 39 = 0
  resultClosed : cell r.cur 6 = 0
  parentBound : (cell r.cur 61).val < 2 ^ 28
  gapBound : (cell r.cur 61 - cell r.cur 66 - 1).val < 2 ^ 28

private theorem active {air : Nat} (h : Rule.Active (layout air) params events r) : Active events r := by
  have request {bus : Nat} {cols : List Nat}
      (mem : Requirement.request bus cols (c 0) ∈ (layout air).reqs) :
      ((bus, cols.map (cell r.cur)), (1 : F)) ∈ events :=
    h.checked.requestAt mem h.checked.live
  have gap := h.checked.splitAt (gate := c 0) (value := Rule.gap 61 66)
    (lo := 67) (hi := 68) (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]) h.checked.live
  have eq : total #[] r (Rule.gap 61 66) = cell r.cur 61 - cell r.cur 66 - 1 := by
    simp only [Rule.gap, total]
    grind
  rw [eq] at gap
  exact ⟨h.expr (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]), h.expr (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]), h.expr (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]),
    request (cols := List.range' 10 24) (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]),
    request (cols := List.range' 55 6) (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]),
    request (cols := [10,43,46,66]) (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]),
    request (cols := [46,55,1]) (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]),
    h.col (v := k 3) (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]), h.col (v := c 10) (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]),
    h.col (v := c 55) (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]), h.col (v := c 43) (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]),
    h.col (v := k 0) (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]), h.col (v := k 0) (by simp [layout, Rule.Layout.reqs, Rule.record, Rule.smaller]), h.rank, gap⟩

theorem of_provider {key : OracleCircuit} {pvs : List (Array F)} {traces : List (Option Trace)}
    {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
    {bus : Nat} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus [x,y,rank])
    (selected : route.air = 137 ∨ route.air = 147) (onBus : IsJudgmentBus bus) :
    let r := frameAt trace pv j
    Active events r ∧ cell r.cur 34 = x ∧ cell r.cur 1 = y ∧ cell r.cur 61 = rank := by
  have both := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inventory).1
  have sites : ∀ air, air = 137 ∨ air = 147 → (layout air).matches key = true := by
    rintro _ (rfl | rfl)
    · exact (Bool.and_eq_true_iff.mp both.1).1
    · exact (Bool.and_eq_true_iff.mp both.2).1
  obtain ⟨h, cells⟩ := Rule.of_provider (l := layout route.air)
    (sites _ selected) routing provider rfl onBus (by
      intro t listed eq
      rcases selected with check | infer
      · have mem : t ∈ routes.filter (fun u => u.air == 137) :=
          List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr (eq.trans check)⟩
        change t ∈ [typingRoute 137 18] at mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨rfl, rfl⟩
      · have mem : t ∈ routes.filter (fun u => u.air == 147) :=
          List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr (eq.trans infer)⟩
        change t ∈ [typingRoute 147 19] at mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨rfl, rfl⟩)
  exact ⟨active h, cells⟩

end VLean.K.Judgment.Constants
