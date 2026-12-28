import Proof.K.OpenExpr.Rows

/-! The declaration rank read by CONST and PROJ is field six of
the Slot record. Its natural bound comes from the live slot-store row. -/

set_option autoImplicit false
namespace VLean.K.OpenExpr
open Swirl
local notation "c" => Swirl.Expr.cur

private def slotProvider : Interaction :=
  ⟨7, c 1 :: (List.range' 7 23).map c, .neg (c 257), 0⟩

def checkOwnerInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a =>
    a.interactions.all fun i => i.bus != 7 ||
      (if i.weight == 1 then Range.requestCountBit a.zeros i.count
       else a.id == 11 && i == slotProvider)) &&
  (key.circuit.airs[11]?).any fun a =>
    a.interactions.contains slotProvider && a.zeros.contains (Stores.off 257) &&
    Range.splitMatches a (c 0) (c 13) (c 36) (c 37)

theorem slot_rank_bound {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {id rank : F} {fields : List F}
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkOwnerInventory key = true)
    (sent : ((7, id :: fields), (1 : F)) ∈ events) (rankAt : fields[6]? = some rank) :
    rank.val < 2 ^ 28 := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation)
      boundaryBus (by decide : 7 ≠ 2) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  obtain ⟨routing, atSlot⟩ := Bool.and_eq_true_iff.mp checked
  have inv := List.all_eq_true.mp (List.all_eq_true.mp routing a (List.mem_of_getElem? airAt))
    it registered
  simp only [show it.bus = 7 from congrArg (fun e : Event => e.1.1) eq,
    bne_self_eq_false, Bool.false_or] at inv
  split at inv
  · have bit := Range.requestCountBit_sound inv (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at bit
    exact (bit.elim notZero notOne).elim
  · simp only [Bool.and_eq_true, beq_iff_eq] at inv
    obtain ⟨idAt, rfl⟩ := inv
    have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
    subst index
    simp only [airAt, Option.any_some, Bool.and_eq_true, List.contains_iff_mem] at atSlot
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    have count : -cell (frameAt trace pv j).cur 257 = m := congrArg Prod.snd eq
    have live := Stores.live_of_off ((row_total accepted).1 _ atSlot.1.2) (by
      intro z
      rw [z] at count
      exact notZero count.symm)
    have message := congrArg (fun e : Event => e.1.2) eq
    change cell (frameAt trace pv j).cur 1 :: L.cols (frameAt trace pv j).cur 7 23 =
      id :: fields at message
    have fieldEq := (List.cons.inj message).2
    rw [← fieldEq] at rankAt
    change some (cell (frameAt trace pv j).cur 13) = some rank at rankAt
    rw [← Option.some.inj rankAt]
    exact (Range.split_of_row batch.bounds accepted included atSlot.2 live).2

theorem RowFacts.owner_obligation {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {k : Kind} {r : Frame}
    (facts : RowFacts events k r) (owner : k.hasOwner = true)
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkOwnerInventory key = true) :
    (cell r.cur 19).val ≤ (cell r.cur 10).val := by
  obtain ⟨slot, _, diff⟩ := facts.owner owner
  exact Expressions.le28 (slot_rank_bound batch checked slot (rank := cell r.cur 19) rfl) diff rfl

end VLean.K.OpenExpr
