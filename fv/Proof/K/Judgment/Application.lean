import Proof.K.Judgment.Application.Eager
import Proof.K.Judgment.Induction

/-! The three application cases of the simultaneous K judgment induction.
Only unit Inst and Address semantics come from the external helper stores. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Application
open Swirl Core Core.Families Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {v : Variant} {r : Frame}

private theorem of_provider {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j : Nat} {out : List Event} {bus : Nat} {x y rank : F}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus [x, y, rank])
    (selected : route.air = v.air) (onBus : IsJudgmentBus bus) :
    let r := frameAt trace pv j
    Active v params r events ∧ x = cell r.cur v.app ∧ y = cell r.cur v.result ∧
      rank = cell r.cur v.rank ∧ rank.val < 2 ^ 28 := by
  have found : route ∈ routes.filter (fun t => t.air == v.air) :=
    List.mem_filter.mpr ⟨provider.listed, beq_iff_eq.mpr selected⟩
  have same : route = v.route := by
    cases v <;> exact List.mem_singleton.mp found
  subst route
  let r := frameAt trace pv j
  have live : cell r.cur 0 = 1 := by cases v <;> exact provider.live
  obtain ⟨_, _, _, eq⟩ := provider.received
  have msg := congrArg (fun e : Event => e.1.2) eq
  have payload : [cell r.cur v.app, cell r.cur v.result, cell r.cur v.rank] = [x, y, rank] := by
    cases v <;> exact msg
  simp only [List.cons.injEq, and_true] at payload
  obtain ⟨eqX, eqY, eqRank⟩ := payload
  have self : HasProvider key params pvs traces events bus [x,y,rank] :=
    ⟨_, _, _, _, _, _, provider⟩
  have bound := Ranks.MatchedProvider.rank_lt (bus := bus) (pre := [x,y]) (rank := rank)
    routing.ranks (by rcases onBus with h | h | h | h <;> rw [h] <;> decide) routing.range self.matched
  exact ⟨Active.of_row inventory (by cases v <;> exact provider.airAt)
    routing.range provider.accepted provider.included live, eqX.symm, eqY.symm, eqRank.symm, bound⟩

private structure ExpressionData (v : Variant) (d : Decoders)
    (traces : List (Option Trace)) (r : Frame) : Prop where
  app : readExpr d traces (cell r.cur v.app) =
    .app (readExpr d traces (cell r.cur v.fn)) (readExpr d traces (cell r.cur v.arg))
  pi : readExpr d traces (cell r.cur v.pi) =
    .pi (readExpr d traces (cell r.cur 1)) (readExpr d traces (cell r.cur v.body))
  instantiate : Inst (readExpr d traces (cell r.cur v.body))
    [readExpr d traces (cell r.cur v.arg)] 0 (readExpr d traces (cell r.cur v.result))
  closed : closedPair (readExpr d traces (cell r.cur v.app)) (readExpr d traces (cell r.cur v.result))

private theorem expressionData (h : Active v params r events)
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events) :
    ExpressionData v d traces r := by
  have col {i : Nat} {rhs : Swirl.Expr} (mem : equalWhen 0 i rhs ∈ zeros v) :
      cell r.cur i = total params r rhs := h.column mem h.live
  have app : ExprRequest events r v.app := h.recordAt (by cases v <;> decide)
  have pi : ExprRequest events r v.pi := h.recordAt (by cases v <;> decide)
  have result : ExprRequest events r v.result := h.recordAt (by cases v <;> decide)
  have nil := h.recordAt (bus := 5) (start := v.nil) (width := 7) (by cases v <;> decide)
  have args := h.recordAt (bus := 5) (start := v.args) (width := 7) (by cases v <;> decide)
  have single := store.singleton (by exact nil) (by exact args)
    (col (i := v.nil+1) (rhs := k 0) (by cases v <;> decide))
    (col (i := v.args+1) (rhs := k 1) (by cases v <;> decide))
    (col (i := v.args+2) (rhs := c v.nil) (by cases v <;> decide))
  rw [col (i := v.args+3) (rhs := c v.arg) (by cases v <;> decide)] at single
  have unit : ((10, [cell r.cur v.body, cell r.cur v.args, 0, cell r.cur v.result]), (1 : F)) ∈ events :=
    h.requestAt (gate := 0) (msg := [c v.body, c v.args, k 0, c v.result]) (by cases v <;> decide) h.live
  have plug := inst unit
  rw [single] at plug
  have appEq := store.app app.fields (col (rhs := k 4) (by cases v <;> decide))
  rw [col (i := v.app+2) (rhs := c v.fn) (by cases v <;> decide),
    col (i := v.app+3) (rhs := c v.arg) (by cases v <;> decide)] at appEq
  have piEq := store.pi pi.fields (col (rhs := k 6) (by cases v <;> decide))
  rw [col (i := v.pi+2) (rhs := c 1) (by cases v <;> decide),
    col (i := v.pi+3) (rhs := c v.body) (by cases v <;> decide)] at piEq
  have appClosed := store.lbr app
  have resultClosed := store.lbr result
  rw [col (i := v.app+5) (rhs := k 0) (by cases v <;> decide)] at appClosed
  rw [col (i := v.result+5) (rhs := k 0) (by cases v <;> decide)] at resultClosed
  exact ⟨appEq, piEq, plug, appClosed, resultClosed⟩

private theorem typeReduction (h : Active v params r events)
    (routing : Routing key params pvs traces events) (parent : (cell r.cur v.rank).val < 2 ^ 28)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur v.rank).val) :
    readExpr d traces (cell r.cur v.fnType) = readExpr d traces (cell r.cur v.pi) ∨
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur v.fnType)) (readExpr d traces (cell r.cur v.pi)) := by
  by_cases same : cell r.cur v.fnType = cell r.cur v.pi
  · exact .inl (congrArg (readExpr d traces) same)
  · have active := h.optional_one (bit := v.col 104 95) (inverse := v.col 105 96)
        (gate := (reductionSite v).gate) (fun _ mem => List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ mem))) same
    obtain ⟨lt, p⟩ := h.ranked routing (s := reductionSite v) (by cases v <;> decide) active
      (by cases v <;> decide) parent
    exact .inr (ih.red lt p)

private theorem checkedArguments (h : Active v params r events) (checking : v ≠ .infer)
    (routing : Routing key params pvs traces events) (parent : (cell r.cur v.rank).val < 2 ^ 28)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur v.rank).val) :
    Check Γ.1 Γ.2 (readExpr d traces (cell r.cur v.fn)) (readExpr d traces (cell r.cur v.fnType)) ∧
    Check Γ.1 Γ.2 (readExpr d traces (cell r.cur 55)) (readExpr d traces (cell r.cur 10)) ∧
    (readExpr d traces (cell r.cur 10) ≠ readExpr d traces (cell r.cur 1) →
      DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 10)) (readExpr d traces (cell r.cur 1)) v.mode) := by
  obtain ⟨lt, p⟩ := h.ranked routing (s := functionSite v) (by cases v <;> decide) h.live
    (by cases v <;> decide) parent
  have fn : Check Γ.1 Γ.2 (readExpr d traces (cell r.cur v.fn)) (readExpr d traces (cell r.cur v.fnType)) := by
    cases v with
    | check => exact ih.check lt p
    | checkOpen => exact ih.check lt p
    | infer => exact (checking rfl).elim
  obtain ⟨argLt, arg⟩ := h.ranked routing (s := argumentSite) (by cases v <;> first | decide | contradiction)
    h.live (by decide) parent
  refine ⟨fn, ih.check argLt arg, fun ne => ?_⟩
  have indices : cell r.cur 10 ≠ cell r.cur 1 :=
    fun eq => ne (congrArg (readExpr d traces) eq)
  have active := h.optional_one (bit := 113) (inverse := 114) (gate := 115)
    (fun e mem => List.mem_append_left _ (List.mem_append_right _ (by simpa [checking] using mem))) indices
  obtain ⟨convLt, conv⟩ := h.ranked routing (s := conversionSite v)
    (by cases v <;> first | decide | contradiction) active (by cases v <;> decide) parent
  exact ih.defeq (mode := v.mode) convLt conv

/-- AIR 138 uses the eager-safe conversion mode of `check_app`. -/
theorem check_app_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x,y,rank])
    (selected : route.air = 138)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Check Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl, parent⟩ := of_provider (v := .check) inventory routing provider selected (by decide)
  have data := expressionData h store inst
  have toPi := typeReduction h routing parent ih
  rw [data.pi] at toPi
  obtain ⟨fn, arg, domain⟩ := checkedArguments h (by decide) routing parent ih
  change Check Γ.1 Γ.2 (readExpr d traces _) (readExpr d traces _)
  rw [data.app]
  have closed := data.closed
  rw [data.app] at closed
  exact Recursive.baseFull (.check_app _ _ _ _ _ _ _ fn toPi arg domain data.instantiate
    closed)

/-- AIR 139 checks the eagerReduce guard before using open conversion. -/
theorem check_app_open_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F} {refs : References} {arena : Nat → Vector F 8} {log : J0.Log}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events)
    (address : ReadsEagerAddress params d refs Γ.1 events)
    (setup : ExportCore.SetupReplay arena params log)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x,y,rank])
    (selected : route.air = 139)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Check Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl, parent⟩ := of_provider (v := .checkOpen) inventory routing provider selected (by decide)
  have data := expressionData h store inst
  have toPi := typeReduction h routing parent ih
  rw [data.pi] at toPi
  obtain ⟨fn, arg, domain⟩ := checkedArguments h (by decide) routing parent ih
  have guard := h.notEager store address (eagerPin_negative setup)
  change Check Γ.1 Γ.2 (readExpr d traces _) (readExpr d traces _)
  rw [data.app]
  have closed := data.closed
  rw [data.app] at closed
  exact Recursive.baseFull (.check_app_open _ _ _ _ _ _ _ fn toPi arg domain guard
    data.instantiate closed)

/-- AIR 148 needs only inference on the function, optional reduction to Pi,
and instantiation. -/
theorem infer_app_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d) (inst : ReadsInst d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 19 [x,y,rank])
    (selected : route.air = 148)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Infer Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl, parent⟩ := of_provider (v := .infer) inventory routing provider selected (by decide)
  have data := expressionData h store inst
  have toPi := typeReduction h routing parent ih
  rw [data.pi] at toPi
  obtain ⟨lt, fn⟩ := h.ranked routing (s := functionSite .infer) (by decide) h.live (by decide) parent
  change Infer Γ.1 Γ.2 (readExpr d traces _) (readExpr d traces _)
  rw [data.app]
  have closed := data.closed
  rw [data.app] at closed
  exact Recursive.baseFull (.infer_app _ _ _ _ _ _ (ih.infer lt fn) toPi
    data.instantiate closed)

#print axioms check_app_row
#print axioms check_app_open_row
#print axioms infer_app_row

end VLean.K.Judgment.Application
