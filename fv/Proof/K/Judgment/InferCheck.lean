import Proof.K.Judgment.Requests

/-! AIR 152 turns a Check premise into an Infer conclusion. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl Core Core.Families JudgmentRouting

private def diff : Swirl.Expr :=
  .add (.add (.lit (-1)) (.cur 19)) (.mul (.cur 24) (.lit (-1)))

private def premise : Interaction :=
  ⟨18, [.cur 10, .cur 1, .cur 24], .cur 0, 1⟩

def checkInferFromCheck (key : OracleCircuit) : Bool :=
  (key.circuit.airs[152]?).any fun a =>
    decide (premise ∈ a.interactions) &&
    Range.splitMatches a (.cur 0) diff (.cur 25) (.cur 26)

/-- Every way to conclude Check in the existing rules supplies the
scope premise to infer_check, including the projection rule. -/
theorem infer_of_check {Γ : Context} {x y : VLean.Expr} (h : Check Γ.1 Γ.2 x y) :
    Infer Γ.1 Γ.2 x y := by
  apply Recursive.baseFull (.infer_check _ _ h _)
  obtain ⟨_, rule, _⟩ := h
  cases rule with
  | core row =>
    cases row with
    | base r => cases r <;> assumption
    | check_proj => assumption

theorem infer_of_check_row {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {trace : Trace} {pv : Array F}
    {j : Nat} {out events : List Event} {x y k : F} {d : Point.Reading} {Γ : Context}
    (inventory : checkInferFromCheck key = true)
    (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 19 [x,y,k])
    (selected : route.air = 152)
    (ih : Point.Below key params pvs traces events d Γ k.val) :
    Infer Γ.1 Γ.2 (d.expr x) (d.expr y) := by
  have found : route ∈ routes.filter (fun t => t.air == 152) :=
    List.mem_filter.mpr ⟨provider.listed, beq_iff_eq.mpr selected⟩
  have same : route = ⟨152, 9, 19, [.cur 10, .cur 1, .cur 19], 27, .standalone 0⟩ := by
    change route ∈ [_] at found
    exact List.mem_singleton.mp found
  subst route
  let r := frameAt trace pv j
  have live : cell r.cur 0 = 1 := provider.live
  obtain ⟨_, _, _, eq⟩ := provider.received
  have msg := congrArg (fun e : Event => e.1.2) eq
  change [cell r.cur 10, cell r.cur 1, cell r.cur 19] = [x, y, k] at msg
  simp only [List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl⟩ := msg
  have atAir : key.circuit.airs[152]? = some a := provider.airAt
  simp only [checkInferFromCheck, atAir, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at inventory
  have sent : ((18, [cell r.cur 10, cell r.cur 1, cell r.cur 24]), (1 : F)) ∈ events := by
    have emitted := provider.included _ (L.row_emit provider.accepted inventory.1)
    change ((18, [cell r.cur 10, cell r.cur 1, cell r.cur 24]), cell r.cur 0) ∈ events at emitted
    rwa [live] at emitted
  obtain ⟨childBound, child⟩ := routing.ranked (bus := 18) (pre := [cell r.cur 10, cell r.cur 1])
    (k := cell r.cur 24) (by decide) sent
  have self : HasProvider key params pvs traces events 19 [cell r.cur 10, cell r.cur 1, cell r.cur 19] :=
    ⟨_, _, _, _, _, _, provider⟩
  have parentBound := Ranks.MatchedProvider.rank_lt (bus := 19)
    (pre := [cell r.cur 10, cell r.cur 1]) (rank := cell r.cur 19)
    routing.ranks (by decide) routing.range self.matched
  have delta := Range.split_of_row routing.range provider.accepted provider.included inventory.2 live
  have lt := (Range.lt28 childBound parentBound delta.2
    (Range.strictDifferenceMatches_sound (diff := diff) (left := .cur 24) (right := .cur 19)
      (by decide))).1
  exact infer_of_check (ih.check lt child)

end VLean.K.Judgment
