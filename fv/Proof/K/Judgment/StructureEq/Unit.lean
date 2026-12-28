import Proof.K.Judgment.StructureEq.Premises

/-! Term interpretation of both providers on AIR 200, defeq-unit,
`Rule::equality("unit")`. The row compares two terms whose heads do not
unfold, at a structure with no fields. Its Infer, Red, Check, DefEq and
Normal requests, and the two ranked declaration requests, are below the
rank of the row. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StructureEq

open Swirl Core Core.Families JudgmentRouting Equality Expressions
open Point (Below record guardedZero)
open Application (Store)
open Conversion (request normal tagTest tagBit lambdaTag piTag readInfer readOptionalRed
  readOptionalDefEq)

local notation "c" => Swirl.Expr.cur
local notation "v" => Swirl.Expr.lit

variable {key : OracleCircuit} {a : Air} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {r : Frame}
  {out events : List Event} {d : Decoders} {Γ : Context}

/-- The IndData request of the row: the inductive at column 78 with the
parameter count of column 142, no indices, one constructor and no
recursion. -/
private theorem familySent (h : Active unit a params r out events) :
    ((84, [cell r.cur 78, cell r.cur 142, 0, 1, 0, cell r.cur 228]), (1 : F)) ∈ events := by
  simpa only [emit, List.map_cons, List.map_nil, total, h.live] using
    (h.send (it := ⟨84, [c 78, c 142, v 0, v 1, v 0, c 228], c 0, 1⟩) (by decide))

/-- The family is the inductive at column 78 applied to the parameters, at
universe arguments of the declared count. -/
private theorem familyHead (h : Active unit a params r out events)
    (store : Store key params pvs heights traces events d)
    (spines : Spine.ReadsSpine d traces events)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (lookups : Projection.Lookups key params pvs traces events d Γ (cell r.cur 148).val) :
    Γ.2.universeCount (d.slot (cell r.cur 78)) = (d.readLevels (cell r.cur 108)).length ∧
      Core.Spine (readExpr d traces (cell r.cur 19))
        (.const (d.slot (cell r.cur 78)) (d.readLevels (cell r.cur 108)))
        (Arrays.readArray d traces (cell r.cur 138)) := by
  have spine := readSpine h spines (subject := 19) (head := 105) (args := 138) (by decide)
  have head : readExpr d traces (cell r.cur 105) =
      .const (d.slot (cell r.cur 107)) (d.readLevels (cell r.cur 108)) :=
    readConst h store (start := 105) (by decide) (by decide)
  have slot : cell r.cur 107 = cell r.cur 78 := h.column 107 (c 78) (by decide)
  rw [head, slot] at spine
  have slotRead : ((7, L.cols r.cur 78 24), (1 : F)) ∈ events :=
    recordSent h (bus := 7) (start := 78) (width := 24) (by decide)
  have count : Γ.2.universeCount (d.slot (cell r.cur 78)) = (cell r.cur 80).val :=
    lookups.universes (slot := cell r.cur 78) (kind := cell r.cur 79) (u := cell r.cur 80)
      (tail := L.cols r.cur 81 21) slotRead (familySent h)
  have levelRead : ((6, [cell r.cur 108, cell r.cur 214, cell r.cur 215, cell r.cur 216,
      cell r.cur 217, cell r.cur 218]), (1 : F)) ∈ events := by
    simpa only [emit, List.map_cons, List.map_nil, total, h.live] using
      (h.send (it := ⟨6, [c 108, c 214, c 215, c 216, c 217, c 218], c 0, 1⟩) (by decide))
  have link : cell r.cur 80 = cell r.cur 217 := h.column 80 (c 217) (by decide)
  exact ⟨by rw [count, link, levelLength store arrays levelRead], spine⟩

/-- The declaration tables hold the family as an unindexed inductive with
one constructor and no recursion, and the constructor at column 114 as its
constructor with no fields. -/
private theorem declarations (h : Active unit a params r out events)
    (inventory : checkInventory key = true)
    (store : Store key params pvs heights traces events d)
    (lookups : Projection.Lookups key params pvs traces events d Γ (cell r.cur 148).val)
    (ih : Below key params pvs traces events (d.reading traces) Γ (cell r.cur 148).val) :
    Γ.2.ctorOf (d.slot (cell r.cur 114)) (d.slot (cell r.cur 78)) 0 ∧
      Γ.2.indData (d.slot (cell r.cur 78)) (Arrays.readArray d traces (cell r.cur 138)).length
        0 1 0 ∧
      Γ.2.ctorData (d.slot (cell r.cur 114)) (Arrays.readArray d traces (cell r.cur 138)).length
        0 (cell r.cur 231).val := by
  have paramCount : (Arrays.readArray d traces (cell r.cur 138)).length = (cell r.cur 142).val :=
    arrayLength h store (start := 138) (by decide)
  have parent : ((86, [cell r.cur 114, cell r.cur 78, 0]), (1 : F)) ∈ events := by
    simpa only [emit, List.map_cons, List.map_nil, total, h.live] using
      (h.send (it := ⟨86, [c 114, c 78, v 0], c 0, 1⟩) (by decide))
  have family := familySent h
  have ctor : ((85, [cell r.cur 114, cell r.cur 142, 0, cell r.cur 231]), (1 : F)) ∈ events := by
    simpa only [emit, List.map_cons, List.map_nil, total, h.live] using
      (h.send (it := ⟨85, [c 114, c 142, v 0, c 231], c 0, 1⟩) (by decide))
  obtain ⟨familyProvider, familyLt, familyBelow⟩ := helperBelow h store.batch (data_checked inventory).1
    (by decide) ih (pre := [cell r.cur 78, cell r.cur 142, 0, 1, 0]) (child := 228)
    (low := 229) (high := 230) family (by decide)
  obtain ⟨ctorProvider, ctorLt, ctorBelow⟩ := helperBelow h store.batch (data_checked inventory).2
    (by decide) ih (pre := [cell r.cur 114, cell r.cur 142, 0]) (child := 231)
    (low := 232) (high := 233) ctor (by decide)
  have ind := lookups.indData family familyProvider familyBelow familyLt
  have data := lookups.ctorData ctor ctorProvider ctorBelow ctorLt
  rw [← paramCount] at ind data
  exact ⟨lookups.ctorOf parent ⟨_, _, _, ctor, ctorLt⟩, ind, data⟩

/-- A lambda on the right at a Pi type turns on the gate of the Check
request, which is then below the rank of the row. -/
private theorem checkedUnit (h : Active unit a params r out events)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (ih : Below key params pvs traces events (d.reading traces) Γ (cell r.cur 148).val) :
    Recursive.unitCondition (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 53))
      (readExpr d traces (cell r.cur 10)) := by
  intro isLam isPi
  have lamTag : cell r.cur 54 = 5 := lambdaTag store (start := 53) (h.recordAt (by decide)) isLam
  have typeTag : cell r.cur 11 = 6 := piTag store (start := 10) (h.recordAt (by decide)) isPi
  have lamBit := tagBit h (gate := 0) (tag := 54) (kind := 5) (bit := 237) (inverse := 238)
    (by decide) h.live lamTag
  have piBit := tagBit h (gate := 0) (tag := 11) (kind := 6) (bit := 239) (inverse := 240)
    (by decide) h.live typeTag
  have both := h.zero (e := .sub (.mul (c 237) (c 239)) (c 241)) (by decide)
  have gated := h.zero (e := .sub (.mul (c 0) (c 241)) (c 242)) (by decide)
  simp only [total, h.live, lamBit, piBit, Fin.one_mul] at both gated
  have on : cell r.cur 242 = 1 := by grind
  exact h.check routing ih (gate := 242) (left := 53) (right := 10) (child := 243)
    (low := 244) (high := 245) (by decide) (by decide) on

/-- A live row of AIR 200 derives the comparison of its two terms in every
mode that its strict flag allows. -/
theorem defeq_of_unit_row {strict mode : Bool} (h : Active unit a params r out events)
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (terms : ReadsTerms (d.reading traces) events)
    (normalRows : Normal.checkInventory key = true)
    (norms : Normal.Below (d.reading traces) Γ events (cell r.cur 148).val)
    (slots : SlotKinds Γ.1 d events) (spines : Spine.ReadsSpine d traces events)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (lookups : Projection.Lookups key params pvs traces events d Γ (cell r.cur 148).val)
    (gate : cell r.cur 153 = if strict then 1 else 0) (allowed : mode = false ∨ strict = true)
    (ih : Below key params pvs traces events (d.reading traces) Γ (cell r.cur 148).val) :
    DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 28)) (readExpr d traces (cell r.cur 53)) mode := by
  obtain ⟨arity, head⟩ := familyHead h store spines arrays lookups
  obtain ⟨ctor, decl, ctorData⟩ := declarations h inventory store lookups ih
  have leftType := readInfer h routing ih (left := 28) (right := 1) (child := 219)
    (low := 220) (high := 221) (by decide) (by decide)
  have step := readOptionalRed h routing ih (left := 1) (right := 19) (indicator := 222)
    (gate := 224) (child := 225) (low := 226) (high := 227)
    (fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)) (by decide) (by decide)
  have rightType := readInfer h routing ih (left := 53) (right := 10) (child := 234)
    (low := 235) (high := 236) (by decide) (by decide)
  have types := readOptionalDefEq h routing ih (left := 19) (right := 10) (indicator := 246)
    (gate := 248) (child := 249) (low := 250) (high := 251) (strict := strict)
    (modeExpr := c 153) (fun _ mem => List.mem_append_right _ mem) (by decide) (by decide) gate
  have leftNormal := readNormal h store.batch normalRows norms (term := 28) (stage := 2)
    (rank := 252) (low := 253) (high := 254) (by decide) (by decide)
  have rightNormal := readNormal h store.batch normalRows norms (term := 53) (stage := 2)
    (rank := 255) (low := 256) (high := 257) (by decide) (by decide)
  have closedL := h.closed terms (start := 28) (by decide) (by decide)
  have closedR := h.closed terms (start := 53) (by decide) (by decide)
  exact Recursive.deriveFull (.core (.structureEq (.defeq_unit _ _ _ _ _ _ _ _ _ _ strict mode
    (deltaFree h store slots spines unitLeft
      (fun _ mem => List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ mem))))
      (fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)))
    (deltaFree h store slots spines unitRight
      (fun _ mem => List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ mem)))
      (fun _ mem => List.mem_append_right _ mem))
    arity head ctor leftType step decl ctorData rightType types leftNormal rightNormal
    (checkedUnit h routing store ih) ⟨closedL, closedR, allowed⟩)))

/-- Both DefEq providers of AIR 200, in the form consumed by the
simultaneous judgment induction. -/
theorem defeq_of_unit {route : Route} {trace : Trace} {pv : Array F} {j : Nat} {x y k : F}
    {mode : Bool}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (terms : ReadsTerms (d.reading traces) events)
    (normalRows : Normal.checkInventory key = true)
    (norms : Normal.Below (d.reading traces) Γ events k.val)
    (slots : SlotKinds Γ.1 d events) (spines : Spine.ReadsSpine d traces events)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (lookups : Projection.Lookups key params pvs traces events d Γ k.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = 200)
    (ih : Below key params pvs traces events (d.reading traces) Γ k.val) :
    DefEq Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) mode := by
  obtain ⟨h, rfl, rfl, rfl, strict, gate, allowed⟩ :=
    opened (rules_checked inventory) (rule := unit) (by simp [rules]) provider air
  exact defeq_of_unit_row h inventory routing store terms normalRows norms slots spines arrays
    lookups gate allowed ih

end VLean.K.Judgment.StructureEq
