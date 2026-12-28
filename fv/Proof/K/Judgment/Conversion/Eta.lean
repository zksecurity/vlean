import Proof.K.Judgment.Normal.Consumer
import Proof.K.Spine

/-! Term interpretation of both providers on AIR 178. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Conversion

open Swirl Core Core.Families JudgmentRouting Equality Expressions
open Point (Below record guardedZero)
open Application (Store ExprRequest ReadsInst)
open private readFVar from Proof.K.Judgment.Binders.Stores

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {a : Air} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {r : Frame}
  {out events : List Event} {d : Decoders} {Γ : Context}

private theorem nonLambda (h : Active eta a params r out events)
    (store : Store key params pvs heights traces events d) :
    (readExpr d traces (cell r.cur 83)).isLam = false := by
  cases shape : (readExpr d traces (cell r.cur 83)).isLam with
  | false => rfl
  | true =>
    have tag := lambdaTag store (start := 83) (h.recordAt (by decide)) shape
    have one := tagBit h (bit := 190) (inverse := 191) (by decide) h.live tag
    have off := h.zero (e := guardedZero 0 (c 190)) (by decide)
    simp only [guardedZero, total, h.live, one, Fin.one_mul] at off
    exact ((by decide : (1 : F) ≠ 0) off).elim

private theorem deltaFree (h : Active eta a params r out events)
    (store : Store key params pvs heights traces events d) (slots : SlotKinds Γ.1 d events) :
    deltaFreeHead Γ.1 (readExpr d traces (cell r.cur 99)) := by
  generalize eq : readExpr d traces (cell r.cur 99) = head
  cases head <;> try trivial
  case const slot us =>
    change Γ.1.isDefOrThm slot = false
    cases unfoldable : Γ.1.isDefOrThm slot with
    | false => rfl
    | true =>
      have ⟨tag, slotEq⟩ := store.const_fields
        (ExprRequest.fields (start := 99) (h.recordAt (by decide))) eq
      have flag := tagBit h (bit := 160) (inverse := 161) (by decide) h.live tag
      have product := h.zero (e := .sub (.mul (c 0) (c 160)) (c 162)) (by decide)
      simp only [total, h.live, flag, Fin.one_mul] at product
      have on : cell r.cur 162 = 1 := by grind
      have sent : ((7, cell r.cur 101 :: L.cols r.cur 163 23), (1 : F)) ∈ events := by
        simpa only [emit, List.map_cons, List.map_map, Function.comp_def, total, on, L.cols] using
          h.send (it := ⟨7, c 101 :: (List.range' 163 23).map c, c 162, 1⟩) (by decide)
      have kind := slots (i := cell r.cur 101) (kind := cell r.cur 163)
        (tail := L.cols r.cur 164 22) sent (slotEq ▸ unfoldable)
      exfalso
      rcases kind with defKind | thmKind
      · have bit := tagBit h (bit := 186) (inverse := 187) (by decide) on defKind
        have off := h.zero (e := guardedZero 162 (c 186)) (by decide)
        simp only [guardedZero, total, on, bit, Fin.one_mul] at off
        exact (by decide : (1 : F) ≠ 0) off
      · have bit := tagBit h (bit := 188) (inverse := 189) (by decide) on thmKind
        have off := h.zero (e := guardedZero 162 (c 188)) (by decide)
        simp only [guardedZero, total, on, bit, Fin.one_mul] at off
        exact (by decide : (1 : F) ≠ 0) off

private theorem freshVar (h : Active eta a params r out events)
    (store : Store key params pvs heights traces events d) :
    readExpr d traces (cell r.cur 145) =
      .fvar (cell r.cur 80).val (readExpr d traces (cell r.cur 1)) := by
  have sent : ExprRequest events r 145 := h.recordAt (by decide)
  have shape := readFVar store sent.fields (h.column 146 (.lit 1) (by decide))
  rw [h.column 147 (c 80) (by decide), h.column 148 (c 1) (by decide)] at shape
  exact shape

private theorem freshArgs (h : Active eta a params r out events)
    (store : Store key params pvs heights traces events d) :
    Arrays.readArray d traces (cell r.cur 73) =
      [.fvar (cell r.cur 80).val (readExpr d traces (cell r.cur 1))] := by
  have nil := h.array (start := 108) (by decide)
  have args := h.array (start := 73) (by decide)
  have nilTag := h.zero (e := guardedZero 0 (c 109)) (by decide)
  simp only [guardedZero, total, h.live, Fin.one_mul] at nilTag
  have single := store.singleton (by exact nil) (by exact args) nilTag
    (h.column 74 (.lit 1) (by decide)) (h.column 75 (c 108) (by decide))
  rw [h.column 76 (c 145) (by decide)] at single
  simp only [total, freshVar h store] at single
  exact single

private theorem spine (h : Active eta a params r out events)
    (reads : Spine.ReadsSpine d traces events) :
    Core.Spine (readExpr d traces (cell r.cur 83)) (readExpr d traces (cell r.cur 99))
      (Arrays.readArray d traces (cell r.cur 92)) :=
  reads (by simpa only [request, emit, List.map_cons, List.map_nil, total, h.live] using
    (h.send (it := request 15 0 [83,99,92]) (by decide)))

set_option maxHeartbeats 1500000 in
theorem defeq_of_eta {route : Route} {trace : Trace} {pv : Array F} {j : Nat} {x y k : F}
    {mode : Bool}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (terms : ReadsTerms (d.reading traces) events)
    (normalRows : Normal.checkInventory key = true)
    (consumerRanks : Normal.checkConsumerRanks key = true)
    (norms : Normal.Below (d.reading traces) Γ events k.val)
    (slots : SlotKinds Γ.1 d events) (spines : Spine.ReadsSpine d traces events)
    (inst : ReadsInst d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = 178)
    (ih : Below key params pvs traces events (d.reading traces) Γ k.val) :
    DefEq Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) mode := by
  obtain ⟨h, rfl, rfl, rfl, strict, gate, allowed⟩ :=
    opened inventory (rule := eta) (by simp [rules]) provider air
  have left := h.binding store (lam := true) (start := 64) (domain := 1) (body := 115)
    (by decide) (by decide) (by decide) (by decide)
  have pi := h.binding store (lam := false) (start := 37) (domain := 10) (body := 19)
    (by decide) (by decide) (by decide) (by decide)
  have app := h.app terms (start := 136) (function := 83) (argument := 145)
    (by decide) (by decide) (by decide) (by decide)
  change readExpr d traces (cell _ 136) = .app (readExpr d traces _) (readExpr d traces _) at app
  rw [freshVar h store] at app
  have infer := readInfer h routing ih (left := 83) (right := 28) (child := 192)
    (low := 193) (high := 194) (by decide) (by decide)
  have reduce := readOptionalRed h routing ih (left := 28) (right := 37) (indicator := 195)
    (gate := 197) (child := 198) (low := 199) (high := 200)
    (fun _ mem => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ mem)))) (by decide) (by decide)
  change readExpr d traces _ = readExpr d traces (cell _ 37) ∨
    Red _ _ (readExpr d traces _) (readExpr d traces (cell _ 37)) at reduce
  rw [pi] at reduce
  have dom := readOptionalDefEq h routing ih (left := 1) (right := 10)
    (indicator := 201) (gate := 203) (child := 204) (low := 205) (high := 206)
    (strict := strict) (modeExpr := c 159)
    (fun _ mem => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem)))
    (by decide) (by decide) gate
  have freshL := h.fresh store (start := 64) (depth := 80) (lo := 207) (hi := 208)
    (by decide) (by decide)
  have freshR := h.fresh store (start := 83) (depth := 80) (lo := 209) (hi := 210)
    (by decide) (by decide)
  have openBody := h.substitute inst (body := 115) (args := 73) (result := 124) (by decide)
  have openType := h.substitute inst (body := 19) (args := 73) (result := 55) (by decide)
  rw [freshArgs h store] at openBody openType
  have body := readOptionalDefEq h routing ih (left := 124) (right := 136)
    (indicator := 220) (gate := 222) (child := 223) (low := 224) (high := 225)
    (strict := strict) (modeExpr := c 159) (fun _ mem => List.mem_append_right _ mem)
    (by decide) (by decide) gate
  change (readExpr d traces _ ≠ readExpr d traces (cell _ 136)) →
    DefEq _ _ (readExpr d traces _) (readExpr d traces (cell _ 136)) _ at body
  rw [app] at body
  have check := h.check routing ih (gate := 0) (left := 124) (right := 46)
    (child := 211) (low := 212) (high := 213) (by decide) (by decide) h.live
  have compare := readOptionalDefEq h routing ih (left := 46) (right := 55)
    (indicator := 214) (gate := 216) (child := 217) (low := 218) (high := 219)
    (strict := false) (modeExpr := .lit 0)
    (fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem))
    (by decide) (by decide) rfl
  have closedL := h.closed terms (start := 64) (by decide) (by decide)
  have closedR := h.closed terms (start := 83) (by decide) (by decide)
  change (readExpr d traces (cell _ 64)).lbr = 0 at closedL
  change DefEq _ _ (readExpr d traces (cell _ 64)) (readExpr d traces (cell _ 83)) _
  rw [left] at closedL freshL ⊢
  exact base (Γ := Γ) (.defeq_eta _ _ _ _ _ _ _ _ _ _ strict mode
    (spine h spines) (deltaFree h store slots) (nonLambda h store) infer reduce
    dom freshL freshR openBody body ⟨_, _, false, check, openType, compare⟩
    (Normal.readBelow .eta store.batch normalRows consumerRanks
      (by have rowAt := provider.airAt; rw [air] at rowAt; exact rowAt) h norms)
    ⟨closedL, closedR, allowed⟩)

end VLean.K.Judgment.Conversion
