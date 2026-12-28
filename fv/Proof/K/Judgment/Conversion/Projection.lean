import Proof.K.Judgment.Normal.Consumer

/-! Term interpretation of both providers on AIR 180. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Conversion

open Swirl Core Core.Families JudgmentRouting Equality Expressions
open Point (Below record)
open Application (Store ExprRequest)

variable {key : OracleCircuit} {a : Air} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {r : Frame}
  {out events : List Event} {d : Decoders} {Γ : Context} {rule : Rule}

private theorem readProjection (h : Active rule a params r out events)
    (store : Store key params pvs heights traces events d)
    {start type index target : Nat}
    (mem : record 3 start 9 ∈ rule.reads) (tag : eq (start+1) (.lit 8) ∈ rule.zeros)
    (first : eq (start+2) (.cur type) ∈ rule.zeros)
    (second : eq (start+3) (.cur index) ∈ rule.zeros)
    (third : eq (start+4) (.cur target) ∈ rule.zeros) :
    readExpr d traces (cell r.cur start) =
      .proj (d.slot (cell r.cur type)) (cell r.cur index).val (readExpr d traces (cell r.cur target)) := by
  have sent : ExprRequest events r start := h.recordAt mem
  obtain ⟨row, shape, ht, hx, hy, hz⟩ :=
    store.batch.unit_constructor store.expressions store.agrees sent.fields
  have t := h.column _ _ tag
  have x := h.column _ _ first
  have y := h.column _ _ second
  have z := h.column _ _ third
  simpa [construct, ht, hx, hy, hz, total, t, x, y, z] using shape

theorem defeq_of_proj {route : Route} {trace : Trace} {pv : Array F} {j : Nat} {x y k : F}
    {mode : Bool}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (terms : ReadsTerms (d.reading traces) events)
    (normalRows : Normal.checkInventory key = true)
    (consumerRanks : Normal.checkConsumerRanks key = true)
    (norms : Normal.Below (d.reading traces) Γ events k.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = 180)
    (ih : Below key params pvs traces events (d.reading traces) Γ k.val) :
    DefEq Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) mode := by
  obtain ⟨h, rfl, rfl, rfl, strict, gate, allowed⟩ :=
    opened inventory (rule := proj) (by simp [rules]) provider air
  have left := readProjection h store (start := 1) (type := 19) (index := 43) (target := 49)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have right := readProjection h store (start := 10) (type := 19) (index := 43) (target := 58)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have closedL := h.closed terms (start := 1) (by decide) (by decide)
  have closedR := h.closed terms (start := 10) (by decide) (by decide)
  have normalL := Normal.readBelow .projLeft store.batch normalRows consumerRanks
      (by have rowAt := provider.airAt; rw [air] at rowAt; exact rowAt) h norms
  have normalR := Normal.readBelow .projRight store.batch normalRows consumerRanks
      (by have rowAt := provider.airAt; rw [air] at rowAt; exact rowAt) h norms
  have targets := readOptionalDefEq h routing ih (left := 49) (right := 58)
    (indicator := 73) (gate := 75) (child := 76) (low := 77) (high := 78)
    (strict := strict) (modeExpr := .cur 72)
    (fun _ mem => List.mem_append_right _ mem) (by decide) (by decide) gate
  change (readExpr d traces _).lbr = 0 at closedL closedR
  change Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces _) 1 at normalL normalR
  simp only [Normal.Consumer.term] at normalL normalR
  change DefEq _ _ (readExpr d traces (cell _ 1)) (readExpr d traces (cell _ 10)) _
  rw [left] at closedL normalL ⊢
  rw [right] at closedR normalR ⊢
  exact base (Γ := Γ) (.defeq_proj _ _ _ _ strict mode targets normalL normalR
    ⟨closedL, closedR, allowed⟩)

end VLean.K.Judgment.Conversion
