import Proof.K.Judgment.Grouped.Sides
import Proof.K.Judgment.Grouped.Apps
import Proof.K.Judgment.Grouped.EtaMajor
import Proof.K.Judgment.Grouped.IotaPremises
import Proof.K.Judgment.Projection.Tail
import Proof.K.Judgment.Iota.Ranked

/-! `red-iota-eta`, member 13 of AIR 234, `Rule::iota("iota-eta")`: a
recursor applied to a major premise that reduces to a neutral term of a
structure type fires on the eta expansion of that term.

The row decodes to `RecursorRows.Row`. Its requests give the premises of
`IotaStep.red_iota_eta`:

| premise | requests |
| --- | --- |
| `Prefix` | Spine, two Concat, the snoc record of the arguments through the major premise, the recursor slot record with RecData, the level array |
| `step` | the optional Red at a smaller rank |
| `expansion` | EtaMajor at a smaller rank |
| `neutral` | Stuck at a smaller rank |
| `Public` | the constructor slot record with CtorData, two SlotPrivate, ExprPrivate |
| `CtorSpine` | Spine, Concat |
| `Fire` | the rule's Expr record, the three compressions with RecItem, LInstS, three Apps |
| `FiringCase` | CtorOf, CtorData, ConstType at a smaller rank, PiTail, and FormerPositive or IotaCertificate at a smaller rank |

The certificate flag at column 28 selects the firing premise: column 298
is its complement and gates FormerPositive, column 299 is the flag and
gates IotaCertificate.

The ranks of RecData, column 277, and of CtorData, column 292, are strictly
below the row, so the declaration and rule reads at the row's rank suffice. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (natural Split)
open Normal (Active)
open Stuck (complement)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

/-- The Core row decoded from the cells of a `red-iota-eta` row. -/
noncomputable def etaRow (d : Decoders) (traces : List (Option Trace)) (r : Frame) :
    RecursorRows.Row where
  recSlot := d.slot (cell r.cur 201)
  ctorSlot := d.slot (cell r.cur 140)
  provider := (cell r.cur 277).val
  item := (cell r.cur 137).val
  levels := d.readLevels (cell r.cur 266)
  ctorLevels := d.readLevels (cell r.cur 41)
  «prefix» := Arrays.readArray d traces (cell r.cur 185)
  indices := Arrays.readArray d traces (cell r.cur 130)
  tail := Arrays.readArray d traces (cell r.cur 252)
  major := readExpr d traces (cell r.cur 164)
  reduced := readExpr d traces (cell r.cur 173)
  ctorPrefix := Arrays.readArray d traces (cell r.cur 47)
  fields := Arrays.readArray d traces (cell r.cur 114)
  rhs := readExpr d traces (cell r.cur 234)
  shifted := readExpr d traces (cell r.cur 243)

theorem digestCols_total (params : Array F) (r : Frame) (start : Nat) :
    (digestCols start).map (total params r) = L.cols r.cur start 8 := rfl

theorem feedForward_total (params : Array F) (r : Frame) (out left : Nat) :
    (feedForward out left).map (total params r) =
      List.zipWith (· - ·) (L.cols r.cur out 8) (L.cols r.cur left 8) := by
  have expand : (feedForward out left).map (total params r) =
      [cell r.cur left * (-1) + cell r.cur out,
       cell r.cur (left+1) * (-1) + cell r.cur (out+1),
       cell r.cur (left+2) * (-1) + cell r.cur (out+2),
       cell r.cur (left+3) * (-1) + cell r.cur (out+3),
       cell r.cur (left+4) * (-1) + cell r.cur (out+4),
       cell r.cur (left+5) * (-1) + cell r.cur (out+5),
       cell r.cur (left+6) * (-1) + cell r.cur (out+6),
       cell r.cur (left+7) * (-1) + cell r.cur (out+7)] := rfl
  have minus (x y : F) : y * (-1) + x = x - y := by grind
  rw [expand]
  simp only [minus]
  rfl

/-- `Stuck.smaller` for a rank difference with its limbs in any columns. -/
theorem smaller_at (h : Active params events m r) {gate : Swirl.Expr}
    {parent rank lo hi : Nat} (own : natural m.selector parent ∈ m.splits)
    (split : (⟨gate, Normal.childDifference parent rank, lo, hi⟩ : Split) ∈ m.splits)
    (on : total params r gate = 1) (bound : (cell r.cur rank).val < 2 ^ 28) :
    (cell r.cur rank).val < (cell r.cur parent).val :=
  (Range.lt28 bound (h.natBound own) (h.bound split on)
    (Range.strictDifferenceMatches_sound (left := c rank) (right := c parent)
      (by simp [Range.strictDifferenceMatches, Normal.childDifference, Normal.previous]))).1

theorem iotaEta_row (h : Active params events iotaEta r)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (ranges : Normal.checkStuckRanks key = true)
    (types : Constants.checkDeclarationRanks key = true)
    (etaRanks : checkEtaRanks key = true)
    (reader : d.readLevels = Arrays.readLevels traces)
    (spines : Spine.ReadsSpine d traces events) (concat : Stuck.ReadsConcat d traces events)
    (apps : ReadsApps d traces events) (piTail : Projection.ReadsPiTail d traces events)
    (decls : Stuck.RankedDeclarations Γ d events (cell r.cur 272).val)
    (rules : Iota.RankedRules Γ d traces events (cell r.cur 272).val)
    (inst : Constants.ReadsLInstS d traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 272).val)
    (firing : Iota.ReadsFiring key params pvs traces events d Γ (cell r.cur 272).val)
    (expansions : ReadsEtaMajor key params pvs traces events d Γ (cell r.cur 272).val)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur 272).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 272).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 54)) (readExpr d traces (cell r.cur 63)) := by
  have live : cell r.cur 13 = 1 := h.live
  -- The recursor constant and its universe arguments.
  have slotReq := h.record (bus := 7) (start := 201) (width := 24) (by decide)
  change ((7, cell r.cur 201 :: cell r.cur 202 :: cell r.cur 203 :: cell r.cur 204 ::
    L.cols r.cur 205 20), (1 : F)) ∈ events at slotReq
  have recKind : cell r.cur 202 = 6 := h.column (col := 202) (rhs := k 6) (by decide)
  have kind : Γ.1.kind (d.slot (cell r.cur 201)) = .recursorSlot :=
    decls.kind slotReq (by rw [recKind]; rfl)
  have dataReq : ((81, [cell r.cur 201, cell r.cur 189, cell r.cur 134, cell r.cur 277]),
      (1 : F)) ∈ events :=
    h.request (message := [c 201, c 189, c 134, c 277]) (by decide)
  have sameRank : cell r.cur 295 = cell r.cur 277 :=
    h.column (col := 295) (rhs := c 277) (by decide)
  have dataLt : (cell r.cur 277).val < (cell r.cur 272).val := by
    rw [← sameRank]
    exact Stuck.smaller h (gate := c 13) (parent := 272) (rank := 295) (by decide) (by decide)
      h.live (by rw [sameRank]; exact (decls.recData dataReq).1)
  have arity : Γ.2.universeCount (d.slot (cell r.cur 201)) = (cell r.cur 203).val :=
    rules.universeCount slotReq dataReq
  have levelSent : ((6, [cell r.cur 266, cell r.cur 267, cell r.cur 268, cell r.cur 269,
      cell r.cur 270, cell r.cur 271]), (1 : F)) ∈ events :=
    h.record (bus := 6) (start := 266) (width := 6) (by decide)
  have view := Arrays.view (b := .level) store.batch store.arrays levelSent
  have levelLen : (d.readLevels (cell r.cur 266)).length = (cell r.cur 270).val := by
    rw [reader]
    simpa [Arrays.readLevels] using view.length
  have declared : cell r.cur 270 = cell r.cur 203 :=
    h.column (col := 270) (rhs := c 203) (by decide)
  have levelCount : (d.readLevels (cell r.cur 266)).length =
      Γ.2.universeCount (d.slot (cell r.cur 201)) := by
    rw [levelLen, declared, arity]
  have head : readExpr d traces (cell r.cur 121) =
      .const (d.slot (cell r.cur 201)) (d.readLevels (cell r.cur 266)) := by
    have read : readExpr d traces (cell r.cur 121) =
        .const (d.slot (cell r.cur 123)) (d.readLevels (cell r.cur 124)) :=
      Normal.const_read store (h.expr (start := 121) (by decide))
        (h.column (col := 122) (rhs := k 3) (by decide))
    have slot : cell r.cur 123 = cell r.cur 201 :=
      h.column (col := 123) (rhs := c 201) (by decide)
    have us : cell r.cur 124 = cell r.cur 266 :=
      h.column (col := 124) (rhs := c 266) (by decide)
    rw [slot, us] at read
    exact read
  -- The arguments: the prefix, the indices, the major premise and the rest.
  have before : Arrays.readArray d traces (cell r.cur 21) =
      Arrays.readArray d traces (cell r.cur 185) ++ Arrays.readArray d traces (cell r.cur 130) :=
    concat (h.request (message := [c 185, c 130, c 21]) (by decide))
  have through : Arrays.readArray d traces (cell r.cur 259) =
      Arrays.readArray d traces (cell r.cur 21) ++ [readExpr d traces (cell r.cur 164)] :=
    Stuck.array_snoc h store (start := 259) (prior := 21) (entry := 164) (by decide)
      (h.column (col := 260) (rhs := k 1) (by decide))
      (h.column (col := 261) (rhs := c 21) (by decide))
      (h.column (col := 262) (rhs := c 164) (by decide))
  have args : Arrays.readArray d traces (cell r.cur 14) =
      Arrays.readArray d traces (cell r.cur 259) ++ Arrays.readArray d traces (cell r.cur 252) :=
    concat (h.request (message := [c 259, c 252, c 14]) (by decide))
  have spine : Core.Spine (readExpr d traces (cell r.cur 54))
      (readExpr d traces (cell r.cur 121)) (Arrays.readArray d traces (cell r.cur 14)) :=
    spines (h.request (message := [c 54, c 121, c 14]) (by decide))
  rw [head, args, through, before] at spine
  have prefixLen : (Arrays.readArray d traces (cell r.cur 185)).length = (cell r.cur 189).val :=
    (h.arrayLength store (start := 185) (by decide)).1
  have indicesLen : (Arrays.readArray d traces (cell r.cur 130)).length =
      (cell r.cur 134).val :=
    (h.arrayLength store (start := 130) (by decide)).1
  have pre : RecursorRows.Prefix Γ.1 Γ.2 (readExpr d traces (cell r.cur 54))
      (etaRow d traces r) := by
    have recData := (decls.recData dataReq).2 dataLt
    rw [← prefixLen, ← indicesLen] at recData
    exact ⟨kind, levelCount, spine, recData⟩
  -- The constructor application.
  have ctorSlotReq := h.record (bus := 7) (start := 140) (width := 24) (by decide)
  change ((7, cell r.cur 140 :: cell r.cur 141 :: L.cols r.cur 142 22), (1 : F)) ∈ events
    at ctorSlotReq
  have ctorKind : cell r.cur 141 = 5 := h.column (col := 141) (rhs := k 5) (by decide)
  rw [ctorKind] at ctorSlotReq
  have ctorDataReq : ((85, [cell r.cur 140, cell r.cur 51, cell r.cur 118, cell r.cur 292]),
      (1 : F)) ∈ events :=
    h.request (message := [c 140, c 51, c 118, c 292]) (by decide)
  have ctorLt : (cell r.cur 292).val < (cell r.cur 272).val :=
    Stuck.smaller h (gate := c 13) (parent := 272) (rank := 292) (by decide) (by decide) h.live
      (decls.ctorData ctorDataReq).1
  have pub : RecursorRows.Public Γ.1 Γ.2 (etaRow d traces r) :=
    ⟨rules.constructorSlot ctorSlotReq ctorDataReq,
      decls.publicSlot (h.request (message := [c 201, k 0]) (by decide)),
      decls.publicSlot (h.request (message := [c 140, k 0]) (by decide)),
      rules.publicExpr (h.request (message := [c 234, k 0]) (by decide))⟩
  have ctorHead : readExpr d traces (cell r.cur 38) =
      .const (d.slot (cell r.cur 140)) (d.readLevels (cell r.cur 41)) := by
    have read : readExpr d traces (cell r.cur 38) =
        .const (d.slot (cell r.cur 40)) (d.readLevels (cell r.cur 41)) :=
      Normal.const_read store (h.expr (start := 38) (by decide))
        (h.column (col := 39) (rhs := k 3) (by decide))
    have slot : cell r.cur 40 = cell r.cur 140 :=
      h.column (col := 40) (rhs := c 140) (by decide)
    rw [slot] at read
    exact read
  have ctorArgs : Arrays.readArray d traces (cell r.cur 31) =
      Arrays.readArray d traces (cell r.cur 47) ++ Arrays.readArray d traces (cell r.cur 114) :=
    concat (h.request (message := [c 47, c 114, c 31]) (by decide))
  have ctorSpine : Core.Spine (readExpr d traces (cell r.cur 173))
      (readExpr d traces (cell r.cur 38)) (Arrays.readArray d traces (cell r.cur 31)) :=
    spines (h.request (message := [c 173, c 38, c 31]) (by decide))
  rw [ctorHead, ctorArgs] at ctorSpine
  have ctorPrefixLen : (Arrays.readArray d traces (cell r.cur 47)).length =
      (cell r.cur 51).val :=
    (h.arrayLength store (start := 47) (by decide)).1
  have fieldsLen : (Arrays.readArray d traces (cell r.cur 114)).length = (cell r.cur 118).val :=
    (h.arrayLength store (start := 114) (by decide)).1
  have ctorData : Γ.2.ctorData (d.slot (cell r.cur 140))
      (Arrays.readArray d traces (cell r.cur 47)).length
      (Arrays.readArray d traces (cell r.cur 114)).length (cell r.cur 292).val := by
    rw [ctorPrefixLen, fieldsLen]
    exact (decls.ctorData ctorDataReq).2 ctorLt
  -- The authenticated rule, instantiated and applied.
  have rhsAttrs : (readExpr d traces (cell r.cur 234)).lbr = (cell r.cur 239).val ∧
      (readExpr d traces (cell r.cur 234)).fvb = (cell r.cur 240).val ∧
      Core.exprLpb (readExpr d traces (cell r.cur 234)) = (cell r.cur 241).val ∧
      (cell r.cur 241).val < 2 ^ 28 :=
    store.batch.unit_attributes store.expressions store.agrees
      (h.expr (start := 234) (by decide)).fields
  have noLoose : cell r.cur 239 = 0 := h.poly (e := c 239) (by decide)
  have noFree : cell r.cur 240 = 0 := h.poly (e := c 240) (by decide)
  have gap := h.bound (s := ⟨c 13, c 203 +ₑ c 241 *ₑ k (-1), 313, 314⟩) (by decide) h.live
  simp only [total] at gap
  have lpbLe : (cell r.cur 241).val ≤ (cell r.cur 203).val :=
    Expressions.le28 rhsAttrs.2.2.2 gap (by grind)
  have addressReq : ((28, cell r.cur 140 :: L.cols r.cur 305 8), (1 : F)) ∈ events :=
    h.request (message := c 140 :: digestCols 305) (by decide)
  have hashReq : ((29, cell r.cur 234 :: L.cols r.cur 315 8), (1 : F)) ∈ events :=
    h.request (message := c 234 :: digestCols 315) (by decide)
  have itemReq : ((82, cell r.cur 201 :: cell r.cur 137 :: L.cols r.cur 339 8), (1 : F)) ∈
      events :=
    h.request (message := c 201 :: c 137 :: digestCols 339) (by decide)
  have headerReq : ((2, List.replicate 8 0 ++
      (71 :: cell r.cur 118 :: List.replicate 6 0) ++ L.cols r.cur 323 8), (1 : F)) ∈ events :=
    h.request (bus := 2) (message := List.replicate 8 (k 0) ++
      (k 71 :: c 118 :: List.replicate 6 (k 0)) ++ digestCols 323) (by decide)
  have addressHash : ((2, L.cols r.cur 323 8 ++ L.cols r.cur 305 8 ++
      List.zipWith (· - ·) (L.cols r.cur 331 8) (L.cols r.cur 323 8)), (1 : F)) ∈ events := by
    have sent := h.request (bus := 2)
      (message := digestCols 323 ++ digestCols 305 ++ feedForward 331 323) (by decide)
    simpa only [List.map_append, digestCols_total, feedForward_total] using sent
  have ruleHash : ((2, L.cols r.cur 331 8 ++ L.cols r.cur 315 8 ++
      List.zipWith (· - ·) (L.cols r.cur 339 8) (L.cols r.cur 331 8)), (1 : F)) ∈ events := by
    have sent := h.request (bus := 2)
      (message := digestCols 331 ++ digestCols 315 ++ feedForward 339 331) (by decide)
    simpa only [List.map_append, digestCols_total, feedForward_total] using sent
  have item := rules.recItem (L.cols_length ..) (L.cols_length ..) (L.cols_length ..)
    (L.cols_length ..) (L.cols_length ..) addressReq hashReq headerReq addressHash ruleHash
    itemReq ⟨_, _, _, dataReq, dataLt⟩
  rw [← fieldsLen] at item
  have prefixApp : readExpr d traces (cell r.cur 192) =
      (Arrays.readArray d traces (cell r.cur 185)).foldl VLean.Expr.app
        (readExpr d traces (cell r.cur 243)) :=
    apps (h.request (message := [c 243, c 185, c 192]) (by decide))
  have fieldApp : readExpr d traces (cell r.cur 105) =
      (Arrays.readArray d traces (cell r.cur 114)).foldl VLean.Expr.app
        (readExpr d traces (cell r.cur 192)) :=
    apps (h.request (message := [c 192, c 114, c 105]) (by decide))
  have outApp : readExpr d traces (cell r.cur 63) =
      (Arrays.readArray d traces (cell r.cur 252)).foldl VLean.Expr.app
        (readExpr d traces (cell r.cur 105)) :=
    apps (h.request (message := [c 105, c 252, c 63]) (by decide))
  rw [fieldApp, prefixApp] at outApp
  have fire : RecursorRows.Fire Γ.2 (etaRow d traces r) (readExpr d traces (cell r.cur 63)) := by
    refine ⟨?_, ?_, ?_, item, inst (h.request (message := [c 234, c 266, c 243]) (by decide)),
      outApp⟩
    · exact rhsAttrs.1.trans (congrArg Fin.val noLoose)
    · exact rhsAttrs.2.1.trans (congrArg Fin.val noFree)
    · show Core.exprLpb (readExpr d traces (cell r.cur 234)) ≤
        Γ.2.universeCount (d.slot (cell r.cur 201))
      rw [rhsAttrs.2.2.1, arity]
      exact lpbLe
  -- The recursor's type at the rank of its data, and its binders through the major premise.
  have typeReq : ((24, [cell r.cur 201, cell r.cur 203, cell r.cur 204, cell r.cur 295]),
      (1 : F)) ∈ events :=
    h.request (message := [c 201, c 203, c 204, c 295]) (by decide)
  obtain ⟨typeBound, typeProvider⟩ := Constants.declaration_rank store.batch types typeReq
  have typeLt : (cell r.cur 295).val < (cell r.cur 272).val :=
    Stuck.smaller h (gate := c 13) (parent := 272) (rank := 295) (by decide) (by decide) h.live
      typeBound
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow store.batch slotReq
  have recType := decl typeReq found typeProvider typeLt (below_of_lt earlier typeLt)
  rw [sameRank, ← declared, ← levelLen] at recType
  have throughLen : (Arrays.readArray d traces (cell r.cur 259)).length =
      (cell r.cur 263).val :=
    (h.arrayLength store (start := 259) (by decide)).1
  have tail : PiTail (readExpr d traces (cell r.cur 204)) (cell r.cur 263).val
      (readExpr d traces (cell r.cur 225)) :=
    piTail (h.request (message := [c 204, c 263, c 225]) (by decide))
  have depth : (cell r.cur 263).val =
      (Arrays.readArray d traces (cell r.cur 185)).length +
        (Arrays.readArray d traces (cell r.cur 130)).length + 1 := by
    rw [← throughLen, through, before]
    simp only [List.length_append, List.length_singleton]
  rw [depth] at tail
  -- The firing premise selected by the certificate flag.
  have ctorOf : Γ.2.ctorOf (d.slot (cell r.cur 140)) (d.slot (cell r.cur 81))
      (cell r.cur 182).val :=
    rules.ctorOf (h.request (message := [c 140, c 81, c 182]) (by decide))
      ⟨_, _, _, ctorDataReq, ctorLt⟩
  obtain ⟨certified, flag⟩ := Stuck.bit h (col := 28) (by decide)
  have positiveGate : cell r.cur 298 = 1 - cell r.cur 28 := by
    have zero := h.poly (e := complement 28 -ₑ c 298) (by decide)
    simp only [complement, total] at zero
    grind
  have checkedGate : cell r.cur 28 = cell r.cur 299 :=
    h.column (col := 28) (rhs := c 299) (by decide)
  have data : Recursive.FiringCase Γ.1 Γ.2 (Recursive.Full Γ.1 Γ.2) (etaRow d traces r) := by
    cases certified with
    | false =>
      have on : cell r.cur 298 = 1 := by
        rw [positiveGate, flag]
        decide
      have sent : ((157, [cell r.cur 81, cell r.cur 300]), (1 : F)) ∈ events :=
        Stuck.gated_request h (gate := c 298) (bus := 157) (msg := [c 81, c 300]) (by decide) on
      obtain ⟨bound, positive⟩ := firing.formerPositive sent
      have lt : (cell r.cur 300).val < (cell r.cur 272).val :=
        Stuck.smaller h (gate := c 13 *ₑ c 298) (parent := 272) (rank := 300) (by decide)
          (by decide) (by simp only [total, live, on, Fin.one_mul]) bound
      obtain ⟨ar, p, count, ft, u, familyType, familyTail, pos⟩ :=
        positive lt.le (below_of_lt earlier lt)
      exact .inl ⟨d.slot (cell r.cur 81), (cell r.cur 182).val, (cell r.cur 292).val, ar, p,
        count, readExpr d traces (cell r.cur 204), readExpr d traces (cell r.cur 225), ft, u,
        ctorOf, ctorData, recType, tail, familyType, familyTail, pos⟩
    | true =>
      have on : cell r.cur 299 = 1 := checkedGate.symm.trans flag
      have sent : ((160, [cell r.cur 201, cell r.cur 266, cell r.cur 21, cell r.cur 140,
          cell r.cur 81, cell r.cur 41, cell r.cur 47, cell r.cur 31, cell r.cur 130,
          cell r.cur 292, cell r.cur 300]), (1 : F)) ∈ events :=
        Stuck.gated_request h (gate := c 299) (bus := 160)
          (msg := [c 201, c 266, c 21, c 140, c 81, c 41, c 47, c 31, c 130, c 292, c 300])
          (by decide) on
      obtain ⟨bound, certificate⟩ := firing.certificate sent slotReq
      have lt : (cell r.cur 300).val < (cell r.cur 272).val :=
        smaller_at h (gate := c 13 *ₑ c 299) (parent := 272) (rank := 300) (lo := 303)
          (hi := 304) (by decide) (by decide) (by simp only [total, live, on, Fin.one_mul])
          bound
      obtain ⟨recInstance, dom, body, ct, ctorInstance, residual, vs, ps, domIndices,
        residualParams, residualIndices, hd, linst, peel, familySpine, len, levels, pairs,
        ctorType, ctorLinst, ctorPeel, indexed⟩ := certificate lt.le (below_of_lt earlier lt)
      rw [before] at peel
      rw [ctorArgs] at ctorPeel
      exact .inr ⟨d.slot (cell r.cur 81), (cell r.cur 182).val, (cell r.cur 292).val,
        readExpr d traces (cell r.cur 204), readExpr d traces (cell r.cur 225), recInstance, dom,
        body, ct, ctorInstance, residual, vs, ps, domIndices, residualParams, residualIndices,
        hd, ctorOf, ctorData, recType, tail, linst, peel, familySpine, len, levels, pairs,
        ctorType, ctorLinst, ctorPeel, indexed⟩
  -- The major premise reduces to a neutral term, which is expanded.
  have step : Reduces Γ (readExpr d traces (cell r.cur 164))
      (readExpr d traces (cell r.cur 72)) :=
    Stuck.optionalRed h routing (site := etaMajorRed) (parent := 272) (by decide) (by decide)
      (by decide) (by decide) earlier
  have expandReq : ((90, [cell r.cur 72, cell r.cur 173, cell r.cur 286]), (1 : F)) ∈ events :=
    h.request (message := [c 72, c 173, c 286]) (by decide)
  have expandBound : (cell r.cur 286).val < 2 ^ 28 :=
    (Projection.ranked_request store.batch (List.all_eq_true.mp etaRanks 90 (by decide))
      (by decide) (pre := [cell r.cur 72, cell r.cur 173]) expandReq).1
  have expandLt : (cell r.cur 286).val < (cell r.cur 272).val :=
    Stuck.smaller h (gate := c 13) (parent := 272) (rank := 286) (by decide) (by decide) h.live
      expandBound
  have expansion := expansions expandReq expandLt (below_of_lt earlier expandLt)
  have neutral : Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 72))
      true :=
    Stuck.stuckBelow h store.batch ranges (gate := c 13) (parent := 272) (id := 72)
      (rank := 289) (neutral := true) (by decide) (by decide) h.live
      (h.request (message := [c 72, k 1, c 289]) (by decide)) stuckEarlier
  have closedE := Stuck.closed h store (subject := 54) (by decide) (by decide)
  have closedOut := Stuck.closed h store (subject := 63) (by decide) (by decide)
  exact .step _ (.iota (.red_iota_eta _ _ (readExpr d traces (cell r.cur 72))
    (etaRow d traces r) pre step expansion neutral pub ctorSpine fire data
    ⟨closedE, closedOut⟩)) (fun _ premise => premise)

end VLean.K.Judgment.Grouped
