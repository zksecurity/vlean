import Proof.K.Judgment.Equality.Premises
import Proof.K.Judgment.Binders.Stores

/-! AIRs 174 and 175 open both bodies with the same fresh free variable
whose type is the domain on the left. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Equality
open Swirl Core Core.Families JudgmentRouting Expressions
open Application (Store ExprRequest ReadsInst)
open Point (Reading Below guardedZero record)
open private readFVar readLam from Proof.K.Judgment.Binders.Stores

variable {key : OracleCircuit} {a : Air} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {r : Frame}
  {out events : List Event} {d : Decoders} {Γ : Context} {rule : Rule}

theorem Active.fresh (h : Active rule a params r out events)
    (store : Store key params pvs heights traces events d) {start depth lo hi : Nat}
    (mem : record 3 start 9 ∈ rule.reads)
    (split : slack depth (start+6) lo hi ∈ rule.splits) :
    (readExpr d traces (cell r.cur start)).fvb ≤ (cell r.cur depth).val := by
  have sent : ExprRequest events r start := h.recordAt mem
  have fvb := (store.batch.unit_attributes store.expressions store.agrees sent.fields).2.1
  have bound := (Arrays.entry_bounds store.batch store.expressions sent.fields).2
  have diff := (Range.split_of_row store.batch.bounds h.accepted h.included
    (rule.split_mem h.matched split) h.live).2
  let x := cell r.cur (start+6)
  let delta := cell r.cur depth + x * (-1)
  have small : delta.val < 2 ^ 28 := diff
  have sum : x + delta = cell r.cur depth := by unfold delta; grind
  have lift := congrArg Fin.val sum
  have b : x.val < 2 ^ 28 := bound
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : x.val + delta.val < 2013265921)] at lift
  change _ = x.val at fvb
  omega

theorem Active.array (h : Active rule a params r out events) {start : Nat}
    (mem : record 5 start 7 ∈ rule.reads) :
    ((5, L.cols r.cur start 7), (1 : F)) ∈ events := by
  simpa only [emit, Point.record, List.map_map, Function.comp_def, total, h.live, L.cols]
    using h.send mem

theorem Active.substitute (h : Active rule a params r out events)
    (inst : ReadsInst d traces events) {body args result : Nat}
    (mem : ⟨10, [.cur body, .cur args, .lit 0, .cur result], .cur 0, 1⟩ ∈ rule.reads) :
    Inst (readExpr d traces (cell r.cur body)) (Arrays.readArray d traces (cell r.cur args)) 0
      (readExpr d traces (cell r.cur result)) := by
  have sent : ((10, [cell r.cur body, cell r.cur args, 0, cell r.cur result]), (1 : F)) ∈ events := by
    simpa only [emit, List.map_cons, List.map_nil, total, h.live] using h.send mem
  exact inst sent

theorem Active.binding (h : Active rule a params r out events)
    (store : Store key params pvs heights traces events d)
    {lam : Bool} {start domain body : Nat} (mem : record 3 start 9 ∈ rule.reads)
    (tag : eq (start+1) (.lit (if lam then 5 else 6)) ∈ rule.zeros)
    (first : eq (start+2) (.cur domain) ∈ rule.zeros)
    (second : eq (start+3) (.cur body) ∈ rule.zeros) :
    readExpr d traces (cell r.cur start) = (if lam then Expr.lam else Expr.pi)
      (readExpr d traces (cell r.cur domain)) (readExpr d traces (cell r.cur body)) := by
  have sent : ExprRequest events r start := h.recordAt mem
  have dom : cell r.cur (start+2) = cell r.cur domain := h.column _ _ first
  have child : cell r.cur (start+3) = cell r.cur body := h.column _ _ second
  rw [← dom, ← child]
  cases lam
  · exact store.pi sent.fields (h.column _ _ tag)
  · exact readLam store sent.fields (h.column _ _ tag)

theorem Active.binderArgs {lam : Bool} (h : Active (binder lam) a params r out events)
    (store : Store key params pvs heights traces events d) :
    Arrays.readArray d traces (cell r.cur (offset lam+28)) =
      [.fvar (cell r.cur (offset lam+44)).val (readExpr d traces (cell r.cur 1))] := by
  have nil := h.array (start := offset lam+47) (by cases lam <;> decide)
  have args := h.array (start := offset lam+28) (by cases lam <;> decide)
  have variableRow : ExprRequest events r (offset lam+93) := h.recordAt (by cases lam <;> decide)
  have xEq := readFVar store variableRow.fields
    (h.column _ (.lit 1) (by cases lam <;> decide))
  rw [h.column (offset lam+93+2) (.cur (offset lam+44)) (by cases lam <;> decide),
    h.column (offset lam+93+3) (.cur 1) (by cases lam <;> decide)] at xEq
  have zero := h.zero (e := guardedZero 0 (.cur (offset lam+48))) (by cases lam <;> decide)
  simp only [guardedZero, total, h.live, Fin.one_mul] at zero
  have single := store.singleton (by exact nil) (by exact args) zero
    (h.column (offset lam+29) (.lit 1) (by cases lam <;> decide))
    (h.column (offset lam+30) (.cur (offset lam+47)) (by cases lam <;> decide))
  have entry : cell r.cur (offset lam+31) = cell r.cur (offset lam+93) :=
    h.column _ (.cur _) (by cases lam <;> decide)
  rw [entry, xEq] at single
  exact single

theorem Active.check (h : Active rule a params r out events)
    (routing : Routing key params pvs traces events) {read : Reading}
    (ih : Below key params pvs traces events read Γ (cell r.cur rule.header.rank).val)
    {gate left right child low high : Nat}
    (mem : ⟨18, [.cur left, .cur right, .cur child], .cur gate, 1⟩ ∈ rule.reads)
    (split : childSplit gate rule.header.rank child low high ∈ rule.splits)
    (on : cell r.cur gate = 1) :
    Check Γ.1 Γ.2 (read.expr (cell r.cur left)) (read.expr (cell r.cur right)) := by
  have sent : ((18, [cell r.cur left, cell r.cur right, cell r.cur child]), (1 : F)) ∈ events := by
    simpa only [emit, List.map_cons, List.map_nil, total, on] using h.send mem
  obtain ⟨bound, provider⟩ := routing.ranked (by decide : IsJudgmentBus 18)
    (pre := [cell r.cur left, cell r.cur right]) sent
  exact ih.check (h.child_lt routing.range split on bound) provider

/-- Lambda comparison checks the opened bodies when they differ and
compares their types in mode zero when the type identifiers differ. -/
theorem Active.comparison (h : Active (binder true) a params r out events)
    (routing : Routing key params pvs traces events) {read : Reading}
    (ih : Below key params pvs traces events read Γ (cell r.cur 120).val) :
    ∃ u v comparisonMode,
      (read.expr (cell r.cur 81) ≠ read.expr (cell r.cur 102) →
        Check Γ.1 Γ.2 (read.expr (cell r.cur 81)) u) ∧
      (read.expr (cell r.cur 81) ≠ read.expr (cell r.cur 102) →
        Check Γ.1 Γ.2 (read.expr (cell r.cur 102)) v) ∧
      (read.expr (cell r.cur 81) ≠ read.expr (cell r.cur 102) → u ≠ v →
        DefEq Γ.1 Γ.2 u v comparisonMode) := by
  refine ⟨read.expr (cell r.cur 19), read.expr (cell r.cur 28), false, ?_⟩
  rcases h.gate (left := 81) (right := 102) (indicator := 136) (gate := 138)
    (by decide) with on | ⟨_, same⟩
  · refine ⟨fun _ => h.check routing ih (gate := 138) (child := 142) (low := 143) (high := 144)
        (by decide) (by decide) on,
      fun _ => h.check routing ih (gate := 138) (child := 145) (low := 146) (high := 147)
        (by decide) (by decide) on, ?_⟩
    intro _ diff
    rcases h.gate (left := 19) (right := 28) (indicator := 148) (gate := 150)
      (by decide) with enabled | ⟨_, same⟩
    · have sent : ((21, [cell r.cur 19, cell r.cur 28, 0, cell r.cur 151]), (1 : F)) ∈ events := by
        simpa only [emit, List.map_cons, List.map_nil, total, enabled] using
          h.send (it := ⟨21, [.cur 19, .cur 28, .lit 0, .cur 151], .cur 150, 1⟩) (by decide)
      obtain ⟨lt, provider⟩ := routing.ranked (by decide : IsJudgmentBus 21)
        (pre := [cell r.cur 19, cell r.cur 28, 0]) sent
      exact ih.defeq (h.child_lt routing.range (low := 152) (high := 153) (by decide) enabled lt)
        provider
    · exact (diff (congrArg read.expr same)).elim
  · simp [same]

set_option maxHeartbeats 1500000 in
theorem defeq_of_binder {route : Route} {trace : Trace} {pv : Array F} {j : Nat} {x y k : F}
    {lam mode : Bool}
    (inventory : checkEquality key = true)
    (buses : JudgmentRouting.checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (terms : ReadsTerms (d.reading traces) events)
    (inst : ReadsInst d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = (binder lam).header.air)
    (ih : Below key params pvs traces events (d.reading traces) Γ k.val) :
    DefEq Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) mode := by
  obtain ⟨h, rfl, rfl, rfl, strict, gate, allowed⟩ :=
    opened inventory (rule := binder lam) (by cases lam <;> simp [rules]) provider air
  have freshL := h.fresh store (start := offset lam+19) (depth := offset lam+44)
    (lo := offset lam+114) (hi := offset lam+115) (by cases lam <;> decide) (by cases lam <;> decide)
  have freshR := h.fresh store (start := offset lam+35) (depth := offset lam+44)
    (lo := offset lam+116) (hi := offset lam+117) (by cases lam <;> decide) (by cases lam <;> decide)
  have left := h.binding store (lam := lam) (start := offset lam+19) (domain := 1)
    (body := offset lam+54) (by cases lam <;> decide) (by cases lam <;> decide)
    (by cases lam <;> decide) (by cases lam <;> decide)
  have right := h.binding store (lam := lam) (start := offset lam+35) (domain := 10)
    (body := offset lam+75) (by cases lam <;> decide) (by cases lam <;> decide)
    (by cases lam <;> decide) (by cases lam <;> decide)
  have plugL := h.substitute inst (body := offset lam+54) (args := offset lam+28)
    (result := offset lam+63) (by cases lam <;> decide)
  have plugR := h.substitute inst (body := offset lam+75) (args := offset lam+28)
    (result := offset lam+84) (by cases lam <;> decide)
  rw [h.binderArgs store] at plugL plugR
  have dom := h.unlessSame store.batch buses routing.ranks ih (gate := offset lam+110)
    (left := 1) (right := 10) (indicator := offset lam+108) (child := offset lam+111)
    (low := offset lam+112) (high := offset lam+113) (by cases lam <;> decide)
    (by cases lam <;> decide) (by cases lam <;> decide) gate
  have body := h.unlessSame store.batch buses routing.ranks ih (gate := offset lam+120)
    (left := offset lam+63) (right := offset lam+84) (indicator := offset lam+118)
    (child := offset lam+121) (low := offset lam+122) (high := offset lam+123)
    (by cases lam <;> decide) (by cases lam <;> decide) (by cases lam <;> decide) gate
  have closedL := h.closed terms (start := offset lam+19) (by cases lam <;> decide)
    (by cases lam <;> decide)
  have closedR := h.closed terms (start := offset lam+35) (by cases lam <;> decide)
    (by cases lam <;> decide)
  change (readExpr d traces _).lbr = 0 at closedL closedR
  change DefEq _ _ (readExpr d traces (cell _ (offset lam+19)))
    (readExpr d traces (cell _ (offset lam+35))) _
  rw [left] at closedL freshL ⊢
  rw [right] at closedR freshR ⊢
  cases lam
  · exact base (Γ := Γ) (.defeq_pi _ _ _ _ _ _ _ strict mode dom freshL freshR plugL plugR
      body ⟨closedL, closedR, allowed⟩)
  · exact base (Γ := Γ) (.defeq_lam _ _ _ _ _ _ _ strict mode dom freshL freshR plugL plugR
      body (h.comparison routing ih) ⟨closedL, closedR, allowed⟩)

end VLean.K.Judgment.Equality
