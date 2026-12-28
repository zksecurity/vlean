import Proof.K.Judgment.StructureEq.Inventory
import Proof.K.Judgment.Conversion.Premises
import Proof.K.Judgment.Normal
import Proof.K.Judgment.Projection.Stores

/-! What a routed provider of the structure and unit comparison AIRs fixes,
and the readings shared by the two rows: the head test of
`Rule::delta_free`, the Normal premises, the lengths of the requested
arrays and the descent of a ranked helper request. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StructureEq

open Swirl Core Core.Families JudgmentRouting Equality Expressions
open Point (Reading Below guardedZero record)
open Application (Store ExprRequest)
open Conversion (tagTest request normal tagBit)

local notation "c" => Swirl.Expr.cur
local notation "v" => Swirl.Expr.lit

/-- Either provider of a listed rule AIR opens its row. The provider of
mode one is live only under the strict gate, which forces both the row
gate and the strict flag. -/
theorem opened {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {trace : Trace} {pv : Array F}
    {j : Nat} {out events : List Event} {x y k : F} {mode : Bool} {rule : Rule}
    (inventory : checkRules key = true) (listed : rule ∈ rules)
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

variable {key : OracleCircuit} {a : Air} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {r : Frame}
  {out events : List Event} {d : Decoders} {Γ : Context} {rule : Rule}

/-- A Normal request under the row gate lies strictly below the rank of the
row: its provider bounds the requested rank, and the row splits the
difference of the two ranks. The Normal arm of the induction applies. -/
theorem readNormal (h : Active rule a params r out events)
    (batch : Batch key params pvs heights traces events)
    (normalRows : Normal.checkInventory key = true) {read : Reading}
    (earlier : Normal.Below read Γ events (cell r.cur rule.header.rank).val)
    {term rank low high : Nat} {stage : F}
    (mem : normal term stage rank ∈ rule.reads)
    (split : childSplit 0 rule.header.rank rank low high ∈ rule.splits) :
    Recursive.Normal (Recursive.Full Γ.1 Γ.2) (read.expr (cell r.cur term)) stage.val := by
  have sent : ((155, [cell r.cur term, stage, cell r.cur rank]), (1 : F)) ∈ events := by
    simpa only [normal, emit, List.map_cons, List.map_nil, total, h.live] using (h.send mem)
  exact earlier
    (h.child_lt batch.bounds split h.live (Normal.rank_bound batch normalRows sent)) sent

/-- A unit request on a ranked helper bus, sent under the row gate. The
provider that answers it bounds the requested rank, and the split of the
rank difference places it strictly below the rank of the row. -/
theorem helperBelow (h : Active rule a params r out events)
    (batch : Batch key params pvs heights traces events) {bus : Nat}
    (ranked : Projection.checkRanked key bus = true) (localBus : bus ≠ 2)
    {read : Reading}
    (ih : Below key params pvs traces events read Γ (cell r.cur rule.header.rank).val)
    {pre : List F} {child low high : Nat}
    (sent : ((bus, pre ++ [cell r.cur child]), (1 : F)) ∈ events)
    (split : childSplit 0 rule.header.rank child low high ∈ rule.splits) :
    Ranks.MatchedProvider key params events bus (pre ++ [cell r.cur child]) ∧
      (cell r.cur child).val < (cell r.cur rule.header.rank).val ∧
      Below key params pvs traces events read Γ (cell r.cur child).val := by
  obtain ⟨bound, provider⟩ := Projection.ranked_request batch ranked localBus sent
  have lt := h.child_lt batch.bounds split h.live bound
  exact ⟨provider, lt, Projection.weaken ih lt.le⟩

/-- A record request under the row gate sends the columns of the record. -/
theorem recordSent (h : Active rule a params r out events) {bus start width : Nat}
    (mem : record bus start width ∈ rule.reads) :
    ((bus, L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [emit, Point.record, List.map_map, Function.comp_def, total, h.live, L.cols]
    using (h.send mem)

/-- A request of columns under the row gate sends those columns. -/
theorem requestSent (h : Active rule a params r out events) {bus : Nat} {cols : List Nat}
    (mem : request bus 0 cols ∈ rule.reads) :
    ((bus, cols.map (cell r.cur)), (1 : F)) ∈ events := by
  simpa only [request, emit, List.map_map, Function.comp_def, total, h.live] using
    (h.send mem)

/-- The spine request of a rule row. -/
theorem readSpine (h : Active rule a params r out events)
    (spines : Spine.ReadsSpine d traces events) {subject head args : Nat}
    (mem : request 15 0 [subject, head, args] ∈ rule.reads) :
    Core.Spine (readExpr d traces (cell r.cur subject)) (readExpr d traces (cell r.cur head))
      (Arrays.readArray d traces (cell r.cur args)) :=
  spines (by simpa only [request, emit, List.map_cons, List.map_nil, total, h.live] using
    (h.send mem))

/-- A requested record whose tag is the constant tag reads as the constant
at its slot and universe arguments. -/
theorem readConst (h : Active rule a params r out events)
    (store : Store key params pvs heights traces events d) {start : Nat}
    (mem : record 3 start 9 ∈ rule.reads) (tag : eq (start + 1) (v 3) ∈ rule.zeros) :
    readExpr d traces (cell r.cur start) =
      .const (d.slot (cell r.cur (start + 2))) (d.readLevels (cell r.cur (start + 3))) :=
  Normal.const_read store (h.recordAt mem) (h.column _ _ tag)

/-- The length of a requested expression array is its fifth column. -/
theorem arrayLength (h : Active rule a params r out events)
    (store : Store key params pvs heights traces events d) {start : Nat}
    (mem : record 5 start 7 ∈ rule.reads) :
    (Arrays.readArray d traces (cell r.cur start)).length = (cell r.cur (start + 4)).val := by
  have sent : ((5, [cell r.cur start, cell r.cur (start + 1), cell r.cur (start + 2),
      cell r.cur (start + 3), cell r.cur (start + 4), cell r.cur (start + 5),
      cell r.cur (start + 6)]), (1 : F)) ∈ events := h.array mem
  exact (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
    sent).1

/-- The length of a requested level array is the fifth field of its record. -/
theorem levelLength (store : Store key params pvs heights traces events d)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    {id snoc prior entry len : F} {tail : List F}
    (sent : ((6, id :: snoc :: prior :: entry :: len :: tail), (1 : F)) ∈ events) :
    (d.readLevels id).length = len.val := by
  have view := Arrays.view (b := .level) store.batch store.arrays sent
  rw [arrays, List.length_map]
  exact view.length

/-- `Rule::delta_free`: the subject is a spine whose head is not an
unfoldable constant. A constant head turns on the gate of its slot read,
and the kind read there is neither a definition nor a theorem. -/
theorem deltaFree (h : Active rule a params r out events)
    (store : Store key params pvs heights traces events d)
    (slots : SlotKinds Γ.1 d events) (spines : Spine.ReadsSpine d traces events)
    (s : Delta) (zeros : ∀ e ∈ s.zeros, e ∈ rule.zeros)
    (reads : ∀ it ∈ s.reads, it ∈ rule.reads) :
    StructureRows.DeltaFree Γ.1 (readExpr d traces (cell r.cur s.subject)) := by
  refine ⟨_, _, readSpine h spines (subject := s.subject) (head := s.head) (args := s.args)
    (reads _ (by simp [Delta.reads])), ?_⟩
  generalize shape : readExpr d traces (cell r.cur s.head) = head
  cases head <;> try trivial
  case const slot us =>
    change Γ.1.isDefOrThm slot = false
    cases unfoldable : Γ.1.isDefOrThm slot with
    | false => rfl
    | true =>
      have ⟨tag, slotEq⟩ := store.const_fields
        (ExprRequest.fields (start := s.head) (h.recordAt (reads _ (by simp [Delta.reads]))))
        shape
      have flag := tagBit h (bit := s.const) (inverse := s.const + 1)
        (zeros _ (by simp [Delta.zeros])) h.live tag
      have product := h.zero (e := .sub (.mul (c 0) (c s.const)) (c s.active))
        (zeros _ (by simp [Delta.zeros]))
      simp only [total, h.live, flag, Fin.one_mul] at product
      have on : cell r.cur s.active = 1 := by grind
      have sent : ((7, cell r.cur (s.head + 2) :: cell r.cur s.kind ::
          L.cols r.cur (s.kind + 1) 22), (1 : F)) ∈ events := by
        have emitted := h.send (it := s.slot) (reads _ (by simp [Delta.reads]))
        simpa only [Delta.slot, emit, List.range', List.map_cons, List.map_map,
          Function.comp_def, total, on, L.cols] using emitted
      have kind := slots sent (slotEq ▸ unfoldable)
      exfalso
      rcases kind with defKind | thmKind
      · have bit := tagBit h (bit := s.isDef) (inverse := s.isDef + 1)
          (zeros _ (by simp [Delta.zeros])) on defKind
        have off := h.zero (e := guardedZero s.active (c s.isDef))
          (zeros _ (by simp [Delta.zeros]))
        simp only [guardedZero, total, on, bit, Fin.one_mul] at off
        exact (by decide : (1 : F) ≠ 0) off
      · have bit := tagBit h (bit := s.isThm) (inverse := s.isThm + 1)
          (zeros _ (by simp [Delta.zeros])) on thmKind
        have off := h.zero (e := guardedZero s.active (c s.isThm))
          (zeros _ (by simp [Delta.zeros]))
        simp only [guardedZero, total, on, bit, Fin.one_mul] at off
        exact (by decide : (1 : F) ≠ 0) off

end VLean.K.Judgment.StructureEq
