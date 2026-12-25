import Proof.K.Judgment.StructureEq.Premises
import Proof.K.Judgment.StructureEq.Pairs
import Proof.K.Judgment.StructureEq.Fields
import Proof.K.Judgment.Stuck.Concat
import Proof.K.Arrays.Equality

/-! Term interpretation of both providers on AIR 197, defeq-struct,
`Rule::structure_equality`. The row compares a term whose head does not
unfold with an application of the only constructor of a structure. Its
Infer, Red, DefEq and Normal requests, and the ranked requests on the
declaration, ParameterPairs and EtaFields buses, are below the rank of the
row. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StructureEq

open Swirl Core Core.Families JudgmentRouting Equality Expressions
open Point (Below record guardedZero)
open Application (Store)
open Conversion (request normal readInfer readOptionalRed readOptionalDefEq)

local notation "c" => Swirl.Expr.cur
local notation "v" => Swirl.Expr.lit

variable {key : OracleCircuit} {a : Air} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {r : Frame}
  {out events : List Event} {d : Decoders} {Γ : Context}

/-- The IndData request of the row: the inductive at column 60 with the
parameter count of column 153, no indices, one constructor and no
recursion. -/
private theorem familySent (h : Active struct a params r out events) :
    ((84, [cell r.cur 60, cell r.cur 153, 0, 1, 0, cell r.cur 207]), (1 : F)) ∈ events := by
  simpa only [emit, List.map_cons, List.map_nil, total, h.live] using
    (h.send (it := ⟨84, [c 60, c 153, v 0, v 1, v 0, c 207], c 0, 1⟩) (by decide))

/-- `Rule::structure_constructor`: the right term is the constructor at
column 125 applied to the parameters followed by the fields, and the
declaration tables hold the constructor of an unindexed family with one
constructor and no recursion. -/
private theorem constructorOf (h : Active struct a params r out events)
    (inventory : checkInventory key = true)
    (store : Store key params pvs heights traces events d)
    (spines : Spine.ReadsSpine d traces events)
    (concat : Stuck.ReadsConcat d traces events)
    (lookups : Projection.Lookups key params pvs traces events d Γ (cell r.cur 171).val)
    (ih : Below key params pvs traces events (d.reading traces) Γ (cell r.cur 171).val) :
    StructureRows.Constructor Γ.2.toDeclarations (readExpr d traces (cell r.cur 51))
      (d.slot (cell r.cur 60)) (d.slot (cell r.cur 125)) (d.readLevels (cell r.cur 159))
      (Arrays.readArray d traces (cell r.cur 149)) (Arrays.readArray d traces (cell r.cur 109)) := by
  have spine := readSpine h spines (subject := 51) (head := 116) (args := 44) (by decide)
  have head : readExpr d traces (cell r.cur 116) =
      .const (d.slot (cell r.cur 118)) (d.readLevels (cell r.cur 119)) :=
    readConst h store (start := 116) (by decide) (by decide)
  have slot : cell r.cur 118 = cell r.cur 125 := h.column 118 (c 125) (by decide)
  have levels : cell r.cur 119 = cell r.cur 159 := h.column 119 (c 159) (by decide)
  have args : Arrays.readArray d traces (cell r.cur 44) =
      Arrays.readArray d traces (cell r.cur 149) ++ Arrays.readArray d traces (cell r.cur 109) :=
    concat (requestSent h (bus := 60) (cols := [149, 109, 44]) (by decide))
  rw [head, slot, levels, args] at spine
  have paramCount : (Arrays.readArray d traces (cell r.cur 149)).length = (cell r.cur 153).val :=
    arrayLength h store (start := 149) (by decide)
  have fieldCount : (Arrays.readArray d traces (cell r.cur 109)).length = (cell r.cur 113).val :=
    arrayLength h store (start := 109) (by decide)
  have parent : ((86, [cell r.cur 125, cell r.cur 60, 0]), (1 : F)) ∈ events := by
    simpa only [emit, List.map_cons, List.map_nil, total, h.live] using
      (h.send (it := ⟨86, [c 125, c 60, v 0], c 0, 1⟩) (by decide))
  have family := familySent h
  have ctor : ((85, [cell r.cur 125, cell r.cur 153, cell r.cur 113, cell r.cur 210]), (1 : F)) ∈
      events := requestSent h (bus := 85) (cols := [125, 153, 113, 210]) (by decide)
  obtain ⟨familyProvider, familyLt, familyBelow⟩ := helperBelow h store.batch (data_checked inventory).1
    (by decide) ih (pre := [cell r.cur 60, cell r.cur 153, 0, 1, 0]) (child := 207)
    (low := 208) (high := 209) family (by decide)
  obtain ⟨ctorProvider, ctorLt, ctorBelow⟩ := helperBelow h store.batch (data_checked inventory).2
    (by decide) ih (pre := [cell r.cur 125, cell r.cur 153, cell r.cur 113]) (child := 210)
    (low := 211) (high := 212) ctor (by decide)
  have ind := lookups.indData family familyProvider familyBelow familyLt
  have data := lookups.ctorData ctor ctorProvider ctorBelow ctorLt
  rw [← paramCount] at ind data
  rw [← fieldCount] at data
  exact ⟨spine, lookups.ctorOf parent ⟨_, _, _, ctor, ctorLt⟩, ind, _, data⟩

/-- The checked head of the left type: it is, or reduces to, the family at
column 60 applied to some parameters. The universe arguments of that
instance have the declared count and are the constructor's up to level
equality, and its parameters are the constructor's up to comparison. -/
private theorem headCondition (h : Active struct a params r out events)
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (spines : Spine.ReadsSpine d traces events)
    (levelRows : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (levelNorms : LevelNorms (d.reading traces) events)
    (lookups : Projection.Lookups key params pvs traces events d Γ (cell r.cur 171).val)
    (ih : Below key params pvs traces events (d.reading traces) Γ (cell r.cur 171).val) :
    Recursive.structureHeadCondition Γ.2.toDeclarations (Recursive.Full Γ.1 Γ.2)
      (readExpr d traces (cell r.cur 1)) (d.slot (cell r.cur 60))
      (d.readLevels (cell r.cur 159)) (Arrays.readArray d traces (cell r.cur 149)) := by
  have step := readOptionalRed h routing ih (left := 1) (right := 84) (indicator := 213)
    (gate := 215) (child := 216) (low := 217) (high := 218)
    (fun _ mem => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem)))
    (by decide) (by decide)
  change readExpr d traces (cell r.cur 1) = readExpr d traces (cell r.cur 84) ∨
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 1)) (readExpr d traces (cell r.cur 84)) at step
  have spine := readSpine h spines (subject := 84) (head := 93) (args := 102) (by decide)
  have head : readExpr d traces (cell r.cur 93) =
      .const (d.slot (cell r.cur 95)) (d.readLevels (cell r.cur 96)) :=
    readConst h store (start := 93) (by decide) (by decide)
  have slot : cell r.cur 95 = cell r.cur 60 := h.column 95 (c 60) (by decide)
  have levels : cell r.cur 96 = cell r.cur 165 := h.column 96 (c 165) (by decide)
  rw [head, slot, levels] at spine
  have slotRead : ((7, L.cols r.cur 60 24), (1 : F)) ∈ events :=
    recordSent h (bus := 7) (start := 60) (width := 24) (by decide)
  have count : Γ.2.universeCount (d.slot (cell r.cur 60)) = (cell r.cur 62).val :=
    lookups.universes (slot := cell r.cur 60) (kind := cell r.cur 61) (u := cell r.cur 62)
      (tail := L.cols r.cur 63 21) slotRead (familySent h)
  have levelRead : ((6, [cell r.cur 165, cell r.cur 166, cell r.cur 167, cell r.cur 168,
      cell r.cur 169, cell r.cur 170]), (1 : F)) ∈ events :=
    recordSent h (bus := 6) (start := 165) (width := 6) (by decide)
  have link : cell r.cur 169 = cell r.cur 62 := h.column 169 (c 62) (by decide)
  have arity : (d.readLevels (cell r.cur 165)).length =
      Γ.2.universeCount (d.slot (cell r.cur 60)) := by
    rw [levelLength store arrays levelRead, link, count]
  have same : d.readLevels (cell r.cur 159) = d.readLevels (cell r.cur 165) ∨
      LevelEqArray (d.readLevels (cell r.cur 159)) (d.readLevels (cell r.cur 165)) := by
    rcases h.gate (left := 159) (right := 165) (indicator := 219) (gate := 221)
      (fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)) with on | ⟨_, same⟩
    · have sent : ((23, [cell r.cur 159, cell r.cur 165, cell r.cur 222]), (1 : F)) ∈ events := by
        simpa only [request, emit, List.map_cons, List.map_nil, total, on] using
          (h.send (it := request 23 221 [159, 165, 222]) (by decide))
      refine .inr ?_
      rw [arrays, arrays]
      exact Arrays.Equality.eq_of_request store.batch store.arrays levelRows d.readLevel
        levelNorms sent
    · exact .inl (congrArg d.readLevels same)
  have pairsSent : ((156, [cell r.cur 149, cell r.cur 102, cell r.cur 225]), (1 : F)) ∈ events :=
    requestSent h (bus := 156) (cols := [149, 102, 225]) (by decide)
  obtain ⟨_, pairsBelow⟩ := helperBelow h store.batch (pairs_checked inventory).2 (by decide) ih
    (pre := [cell r.cur 149, cell r.cur 102]) (child := 225) (low := 226) (high := 227)
    pairsSent (by decide)
  exact ⟨_, _, _, step, spine, arity, same,
    readsParameterPairs store inventory routing pairsSent pairsBelow.2⟩

/-- A live row of AIR 197 derives the comparison of its two terms in every
mode that its strict flag allows. -/
theorem defeq_of_struct_row {strict mode : Bool} (h : Active struct a params r out events)
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (terms : ReadsTerms (d.reading traces) events)
    (normalRows : Normal.checkInventory key = true)
    (norms : Normal.Below (d.reading traces) Γ events (cell r.cur 171).val)
    (slots : SlotKinds Γ.1 d events) (spines : Spine.ReadsSpine d traces events)
    (concat : Stuck.ReadsConcat d traces events)
    (levelRows : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (levelNorms : LevelNorms (d.reading traces) events)
    (lookups : Projection.Lookups key params pvs traces events d Γ (cell r.cur 171).val)
    (gate : cell r.cur 176 = if strict then 1 else 0) (allowed : mode = false ∨ strict = true)
    (ih : Below key params pvs traces events (d.reading traces) Γ (cell r.cur 171).val) :
    DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 19)) (readExpr d traces (cell r.cur 51)) mode := by
  have leftType := readInfer h routing ih (left := 19) (right := 1) (child := 228)
    (low := 229) (high := 230) (by decide) (by decide)
  have rightType := readInfer h routing ih (left := 51) (right := 10) (child := 231)
    (low := 232) (high := 233) (by decide) (by decide)
  have types := readOptionalDefEq h routing ih (left := 1) (right := 10) (indicator := 234)
    (gate := 236) (child := 237) (low := 238) (high := 239) (strict := strict)
    (modeExpr := c 176) (fun _ mem => List.mem_append_right _ mem) (by decide) (by decide) gate
  have fieldsSent : ((89, [cell r.cur 60, cell r.cur 19, cell r.cur 109, 0, cell r.cur 240]),
      (1 : F)) ∈ events := by
    simpa only [emit, List.map_cons, List.map_nil, total, h.live] using
      (h.send (it := ⟨89, [c 60, c 19, c 109, v 0, c 240], c 0, 1⟩) (by decide))
  obtain ⟨_, fieldsBelow⟩ := helperBelow h store.batch (fields_checked inventory).2 (by decide)
    ih (pre := [cell r.cur 60, cell r.cur 19, cell r.cur 109, 0]) (child := 240) (low := 241)
    (high := 242) fieldsSent (by decide)
  have projections := readsEtaFields store inventory routing fieldsSent fieldsBelow.2
  rw [show decide ((0 : F) = 1) = false by decide] at projections
  have leftNormal := readNormal h store.batch normalRows norms (term := 19) (stage := 2)
    (rank := 243) (low := 244) (high := 245) (by decide) (by decide)
  have rightNormal := readNormal h store.batch normalRows norms (term := 51) (stage := 2)
    (rank := 246) (low := 247) (high := 248) (by decide) (by decide)
  have closedL := h.closed terms (start := 19) (by decide) (by decide)
  have closedR := h.closed terms (start := 51) (by decide) (by decide)
  exact Recursive.deriveFull (.core (.structureEq (.defeq_struct _ _ _ _ _ _ _ _ _ strict mode
    (deltaFree h store slots spines structLeft
      (fun _ mem => List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ mem))))
      (fun _ mem => List.mem_append_right _ mem))
    (constructorOf h inventory store spines concat lookups ih)
    leftType rightType types projections leftNormal rightNormal
    (headCondition h inventory routing store spines levelRows arrays levelNorms lookups ih)
    ⟨closedL, closedR, allowed⟩)))

/-- Both DefEq providers of AIR 197, in the form consumed by the
simultaneous judgment induction. -/
theorem defeq_of_struct {route : Route} {trace : Trace} {pv : Array F} {j : Nat} {x y k : F}
    {mode : Bool}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (terms : ReadsTerms (d.reading traces) events)
    (normalRows : Normal.checkInventory key = true)
    (norms : Normal.Below (d.reading traces) Γ events k.val)
    (slots : SlotKinds Γ.1 d events) (spines : Spine.ReadsSpine d traces events)
    (concat : Stuck.ReadsConcat d traces events)
    (levelRows : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (levelNorms : LevelNorms (d.reading traces) events)
    (lookups : Projection.Lookups key params pvs traces events d Γ k.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = 197)
    (ih : Below key params pvs traces events (d.reading traces) Γ k.val) :
    DefEq Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) mode := by
  obtain ⟨h, rfl, rfl, rfl, strict, gate, allowed⟩ :=
    opened (rules_checked inventory) (rule := struct) (by simp [rules]) provider air
  exact defeq_of_struct_row h inventory routing store terms normalRows norms slots spines
    concat levelRows arrays levelNorms lookups gate allowed ih

end VLean.K.Judgment.StructureEq
