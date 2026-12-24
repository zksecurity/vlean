import Proof.K.Judgment.Conversion.Inventory
import Proof.K.Judgment.Equality.Binding
import Proof.K.Judgment.Equality.Constant

set_option autoImplicit false
namespace VLean.K.Judgment.Conversion

open Swirl Core Core.Families JudgmentRouting Equality Expressions
open Point (Reading Below guardedZero record)
open Application (Store ExprRequest)

theorem opened {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {trace : Trace} {pv : Array F}
    {j : Nat} {out events : List Event} {x y k : F} {mode : Bool} {rule : Rule}
    (inventory : checkInventory key = true) (listed : rule ∈ rules)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = rule.header.air) :
    Opened rule a params (frameAt trace pv j) out events x y k mode := by
  have matched := matches_at inventory listed (air ▸ provider.airAt)
  have zero {e : Swirl.Expr} (mem : e ∈ rule.header.zeros) :
      total params (frameAt trace pv j) e = 0 :=
    L.row_zero provider.accepted (rule.header_zero matched mem)
  have gateBit := zero (e := .mul (.cur 0) (.add (.lit (-1)) (.cur 0)))
    (by simp [Header.zeros])
  have strictBit := zero (e := guardedZero 0 (.mul (.cur rule.header.strict)
    (.add (.lit (-1)) (.cur rule.header.strict)))) (by simp [Header.zeros])
  have product := zero (e := .sub (.mul (.cur 0) (.cur rule.header.strict))
    (.cur rule.header.strictGate)) (by simp [Header.zeros])
  simp only [guardedZero, total] at gateBit strictBit product
  obtain ⟨m, _, _, msg⟩ := provider.received
  have payload : route.message.map (total params (frameAt trace pv j)) =
      [x, y, if mode then 1 else 0, k] := congrArg (fun e : Event => e.1.2) msg
  have live := provider.live
  rcases provides listed provider.listed air with ⟨message, gate⟩ | ⟨message, gate⟩
  · rw [message] at payload
    rw [gate] at live
    simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
    obtain ⟨left, right, modeEq, rank⟩ := payload
    have modeFalse : mode = false := by
      cases mode
      · rfl
      · exact absurd modeEq (by decide)
    refine ⟨⟨matched, provider.accepted, provider.included, live⟩, left.symm, right.symm,
      rank.symm, ?_⟩
    rw [live, Fin.one_mul] at strictBit product
    rcases (babyBear_mul_eq_zero _ _).mp strictBit with off | on
    · exact ⟨false, by grind, .inl modeFalse⟩
    · exact ⟨true, by grind, .inr rfl⟩
  · rw [message] at payload
    rw [gate] at live
    simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
    obtain ⟨left, right, _, rank⟩ := payload
    rw [live] at product
    have rowLive : cell (frameAt trace pv j).cur 0 = 1 := by
      rcases (babyBear_mul_eq_zero _ _).mp gateBit with off | on
      · rw [off, Fin.zero_mul] at product
        exact absurd product (by decide)
      · grind
    exact ⟨⟨matched, provider.accepted, provider.included, rowLive⟩, left.symm, right.symm,
      rank.symm, true, live, .inr rfl⟩

/-- The semantics of the actual unit requests on Normal bus 155. The
request includes a rank, but Normal has no field in `Point.Below`. -/
def ReadsNormal (d : Reading) (Γ : Context) (events : List Event) : Prop :=
  ∀ {i stage rank : F}, ((155, [i, stage, rank]), (1 : F)) ∈ events →
    Recursive.Normal (Recursive.Full Γ.1 Γ.2) (d.expr i) stage.val

variable {key : OracleCircuit} {a : Air} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {r : Frame}
  {out events : List Event} {d : Decoders} {Γ : Context} {rule : Rule}

theorem readNormal (h : Active rule a params r out events)
    {read : Reading} (norms : ReadsNormal read Γ events) {term rank : Nat} {stage : F}
    (mem : normal term stage rank ∈ rule.reads) :
    Recursive.Normal (Recursive.Full Γ.1 Γ.2) (read.expr (cell r.cur term)) stage.val :=
  norms (by simpa only [normal, emit, List.map_cons, List.map_nil, total, h.live] using h.send mem)

theorem readInfer (h : Active rule a params r out events)
    (routing : Routing key params pvs traces events) {read : Reading}
    (ih : Below key params pvs traces events read Γ (cell r.cur rule.header.rank).val)
    {left right child low high : Nat}
    (mem : request 19 0 [left, right, child] ∈ rule.reads)
    (split : childSplit 0 rule.header.rank child low high ∈ rule.splits) :
    Infer Γ.1 Γ.2 (read.expr (cell r.cur left)) (read.expr (cell r.cur right)) := by
  have sent : ((19, [cell r.cur left, cell r.cur right, cell r.cur child]), (1 : F)) ∈ events := by
    simpa only [request, emit, List.map_cons, List.map_nil, total, h.live] using h.send mem
  obtain ⟨bound, provider⟩ := routing.ranked (by decide : IsJudgmentBus 19)
    (pre := [cell r.cur left, cell r.cur right]) sent
  exact ih.infer (h.child_lt routing.range split h.live bound) provider

theorem readOptionalRed (h : Active rule a params r out events)
    (routing : Routing key params pvs traces events) {read : Reading}
    (ih : Below key params pvs traces events read Γ (cell r.cur rule.header.rank).val)
    {left right child gate indicator low high : Nat}
    (opt : ∀ e ∈ optional left right indicator gate, e ∈ rule.zeros)
    (mem : request 20 gate [left, right, child] ∈ rule.reads)
    (split : childSplit gate rule.header.rank child low high ∈ rule.splits) :
    read.expr (cell r.cur left) = read.expr (cell r.cur right) ∨
      Red Γ.1 Γ.2 (read.expr (cell r.cur left)) (read.expr (cell r.cur right)) := by
  rcases h.gate opt with on | ⟨_, same⟩
  · have sent : ((20, [cell r.cur left, cell r.cur right, cell r.cur child]), (1 : F)) ∈ events := by
      simpa only [request, emit, List.map_cons, List.map_nil, total, on] using h.send mem
    obtain ⟨bound, provider⟩ := routing.ranked (by decide : IsJudgmentBus 20)
      (pre := [cell r.cur left, cell r.cur right]) sent
    exact .inr (ih.red (h.child_lt routing.range split on bound) provider)
  · exact .inl (congrArg read.expr same)

theorem readOptionalDefEq (h : Active rule a params r out events)
    (routing : Routing key params pvs traces events) {read : Reading}
    (ih : Below key params pvs traces events read Γ (cell r.cur rule.header.rank).val)
    {left right child gate indicator low high : Nat} {strict : Bool} {modeExpr : Swirl.Expr}
    (opt : ∀ e ∈ optional left right indicator gate, e ∈ rule.zeros)
    (mem : ⟨21, [.cur left, .cur right, modeExpr, .cur child], .cur gate, 1⟩ ∈ rule.reads)
    (split : childSplit gate rule.header.rank child low high ∈ rule.splits)
    (modeEq : total params r modeExpr = if strict then 1 else 0)
    (different : read.expr (cell r.cur left) ≠ read.expr (cell r.cur right)) :
    DefEq Γ.1 Γ.2 (read.expr (cell r.cur left)) (read.expr (cell r.cur right)) strict := by
  rcases h.gate opt with on | ⟨_, same⟩
  · have sent : ((21, [cell r.cur left, cell r.cur right, if strict then 1 else 0,
        cell r.cur child]), (1 : F)) ∈ events := by
      simpa only [emit, List.map_cons, List.map_nil, total, modeEq, on] using h.send mem
    obtain ⟨bound, provider⟩ := routing.ranked (by decide : IsJudgmentBus 21)
      (pre := [cell r.cur left, cell r.cur right, if strict then 1 else 0]) sent
    exact ih.defeq (h.child_lt routing.range split on bound) provider
  · exact (different (congrArg read.expr same)).elim

theorem tagBit (h : Active rule a params r out events)
    {gate tag bit inverse : Nat} {kind : F}
    (test : tagTest gate tag kind bit inverse ∈ rule.zeros)
    (live : cell r.cur gate = 1) (same : cell r.cur tag = kind) :
    cell r.cur bit = 1 := by
  have z := h.zero test
  simp only [tagTest, zeroTestBack, guardedZero, total, live, Fin.one_mul, same] at z
  grind

theorem lambdaTag (store : Store key params pvs heights traces events d) {start : Nat}
    (sent : ExprRequest events r start)
    (isLam : (readExpr d traces (cell r.cur start)).isLam = true) :
    cell r.cur (start+1) = 5 := by
  obtain ⟨row, eq, ht, _, _⟩ := store.read_ctor sent.fields
  rw [eq] at isLam
  unfold construct at isLam
  simp only [ht] at isLam
  split at isLam <;> simp [Expr.isLam, Primitive.Literal.expr] at isLam
  exact Fin.ext (by assumption)

theorem piTag (store : Store key params pvs heights traces events d) {start : Nat}
    (sent : ExprRequest events r start)
    (isPi : (readExpr d traces (cell r.cur start)).isPi = true) :
    cell r.cur (start+1) = 6 := by
  obtain ⟨row, eq, ht, _, _⟩ := store.read_ctor sent.fields
  rw [eq] at isPi
  unfold construct at isPi
  simp only [ht] at isPi
  split at isPi <;> simp [Expr.isPi, Primitive.Literal.expr] at isPi
  exact Fin.ext (by assumption)

end VLean.K.Judgment.Conversion
