import Proof.K.Slot.PublicNames.Order
import Proof.K.Slot.PublicNames.Occurrence

set_option autoImplicit false
namespace VLean.K.Slot.PublicNames

open Swirl Stores Expressions AxiomSets ExportCore

private theorem net_disjoint {events : List Event} {key : Key}
    (other : ∀ e ∈ events, e.1 ≠ key) : net events key = 0 := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    rw [net_cons, ite_eq_right (other _ List.mem_cons_self),
      ih (fun x mem => other x (List.mem_cons_of_mem _ mem))]
    rfl

private theorem net_filter_key (events : List Event) (key : Key) :
    net (events.filter fun e => decide (e.1 = key)) key = net events key := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    by_cases same : e.1 = key
    · simp [same, net_cons, ih]
    · simp [same, net_cons, ih]

/-- Recover a positive contribution at the precise key of the negative
occurrence. Filter before applying the length bound since the compression
boundary is external and its length need not be bounded here. -/
private theorem match_occurrence {events boundary : List Event} {name : List F} {id : F}
    (balanced : Balanced (events ++ boundary)) (small : events.length < 2013265921)
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2) (provided : Occurs events id name) :
    ∃ m : F, ((152, id :: name), m) ∈ events ∧ m ≠ 0 ∧ m ≠ -1 := by
  let key : Key := (152, id :: name)
  let own := events.filter fun e => decide (e.1 = key)
  have noBoundary : net boundary key = 0 := net_disjoint fun e mem eq => by
    have := boundaryBus e mem
    rw [eq] at this
    exact (by decide : (152 : Nat) ≠ 2) this
  have localBalance : Balanced own := by
    intro k
    by_cases eq : k = key
    · subst k
      have z := balanced key
      rw [net_append, noBoundary, Fin.add_zero] at z
      exact (net_filter_key events key).trans z
    · apply net_disjoint
      intro e mem eEq
      exact eq (eEq.symm.trans (of_decide_eq_true (List.mem_filter.mp mem).2))
  have ownSmall : own.length < 2013265921 := (List.length_filter_le _ events).trans_lt small
  have recv : (key, (-1 : F)) ∈ own := List.mem_filter.mpr ⟨provided, by simp⟩
  obtain ⟨m, mem, nz, nn⟩ := localBalance.match_receive ownSmall recv
  exact ⟨m, (List.mem_filter.mp mem).1, nz, nn⟩

private structure NameRow (key : OracleCircuit) (pvs : List (Array F))
    (traces : List (Option Trace)) (id : F) (name : List F)
    (a : Air) (trace : Trace) (pv : Array F) (j : Nat) : Prop where
  airAt : key.circuit.airs[12]? = some a
  traceAt : traces[12]? = some (some trace)
  pvAt : pvs[a.id]? = some pv
  inBounds : j < trace.size
  live : cell (frameAt trace pv j).cur 0 = 1
  slot : cell (frameAt trace pv j).cur 1 = id
  digest : rowDigest (frameAt trace pv j) 2 = name

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

private theorem locate (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {id : F} {name : List F}
    (provided : Occurs events id name) :
    ∃ a trace pv j, NameRow key pvs traces id name a trace pv j := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balance, onlyBus⟩ := batch.balance
  obtain ⟨m, mem, nz, nn⟩ :=
    match_occurrence balance (Generated.event_bound layout batch.evaluation) onlyBus provided
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation mem
  simp only [checkInventory, Bool.and_eq_true] at checked
  have route := List.all_eq_true.mp (List.all_eq_true.mp checked.2 a (List.mem_of_getElem? airAt)) it reg
  have bus : it.bus = 152 := congrArg (fun e : Event => e.1.1) eq
  have mass : total params (frameAt trace pv j) it.count = m := congrArg Prod.snd eq
  simp only [bus, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at route
  rcases route with ⟨air, rfl⟩ | ⟨air, rfl⟩
  · have atStore : index = 11 := (HeightLimit.covers_at cover airAt).1.symm.trans air
    subst index
    have shape := checked.1.1
    simp only [airAt, Option.any_some, checkSlot, Bool.and_eq_true] at shape
    have bit := Compression.countBit_sound shape.1.2 (row_total accepted).1
    change -total params (frameAt trace pv j) publicGate = m at mass
    rcases bit with off | on
    · exact (nz (by rw [← mass, off]; decide)).elim
    · exact (nn (by rw [← mass, on])).elim
  · have atNames : index = 12 := (HeightLimit.covers_at cover airAt).1.symm.trans air
    subst index
    have shape := checked.1.2
    simp only [airAt, Option.any_some, checkNames, Bool.and_eq_true] at shape
    have bit := Compression.countBit_sound shape.1.1.1.1.1.2 (row_total accepted).1
    change cell (frameAt trace pv j).cur 0 = m at mass
    have live : cell (frameAt trace pv j).cur 0 = 1 := bit.resolve_left (fun h => nz (mass.symm.trans h))
    have payload := congrArg (fun e : Event => e.1.2) eq
    simp only [emit, takeName, List.map_cons, total, words_eval, List.cons.injEq] at payload
    exact ⟨a, trace, pv, j, airAt, traceAt, pvAt, hj, live, payload.1, payload.2⟩

private theorem strict_order {a : Air} {trace : Trace} {pv : Array F}
    (batch : Batch key params pvs heights traces events)
    (shape : checkNames a = true) (airAt : key.circuit.airs[12]? = some a)
    (traceAt : traces[12]? = some (some trace)) (pvAt : pvs[a.id]? = some pv)
    {i j : Nat} (lt : i < j) (inside : j < trace.size)
    (live : cell (frameAt trace pv j).cur 0 = 1) :
    rowDigest (frameAt trace pv i) 2 < rowDigest (frameAt trace pv j) 2 := by
  have step (n : Nat) (hn : n + 1 < trace.size)
      (nextLive : cell (frameAt trace pv (n + 1)).cur 0 = 1) :
      cell (frameAt trace pv n).cur 0 = 1 ∧
        rowDigest (frameAt trace pv n) 2 < rowDigest (frameAt trace pv (n + 1)) 2 := by
    obtain ⟨out, accepted, included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt (j := n) (by omega)
    have constraints := shape
    simp only [checkNames, Bool.and_eq_true, List.contains_iff_mem] at constraints
    have nextCur : (frameAt trace pv n).next = (frameAt trace pv (n + 1)).cur := by
      simp [frameAt, Nat.mod_eq_of_lt hn]
    have notLast : (frameAt trace pv n).last = false := by
      simp [frameAt, show n + 1 ≠ trace.size by omega]
    have gate := L.row_zero accepted constraints.1.1.1.1.2
    simp only [nextGate, total, notLast, nextCur, nextLive] at gate
    have on : cell (frameAt trace pv n).cur 10 = 1 := by grind
    refine ⟨live_of_off (L.row_zero accepted constraints.1.1.2) (by rw [on]; decide), ?_⟩
    simpa only [rowDigest, nextCur] using digest_step shape batch.bounds accepted included on
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨prior, strict⟩ := step j inside live
    by_cases same : i = j
    · simpa only [same] using strict
    · exact lt_trans (ih (by omega) (by omega) prior) strict

/-- Two provided public-name occurrences with identical digest limbs must
identify the same slot. -/
theorem occurrences_same_id (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {id other : F} {name : List F}
    (left : Occurs events id name) (right : Occurs events other name) : id = other := by
  obtain ⟨a, trace, pv, i, leftRow⟩ := locate batch checked left
  obtain ⟨b, trace', pv', j, rightRow⟩ := locate batch checked right
  cases Option.some.inj (leftRow.airAt.symm.trans rightRow.airAt)
  cases Option.some.inj (Option.some.inj (leftRow.traceAt.symm.trans rightRow.traceAt))
  cases Option.some.inj (leftRow.pvAt.symm.trans rightRow.pvAt)
  have shape := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  simp only [leftRow.airAt, Option.any_some] at shape
  have order (i j : Nat) :=
    strict_order batch shape leftRow.airAt leftRow.traceAt leftRow.pvAt (i := i) (j := j)
  rcases lt_trichotomy i j with lt | rfl | gt
  · have strict := order i j lt rightRow.inBounds rightRow.live
    rw [leftRow.digest, rightRow.digest] at strict
    exact (lt_irrefl _ strict).elim
  · exact leftRow.slot.symm.trans rightRow.slot
  · have strict := order j i gt leftRow.inBounds leftRow.live
    rw [leftRow.digest, rightRow.digest] at strict
    exact (lt_irrefl _ strict).elim

end VLean.K.Slot.PublicNames
