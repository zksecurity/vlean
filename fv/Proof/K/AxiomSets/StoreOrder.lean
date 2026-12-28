import Proof.K.AxiomSets.Rows

/-! AIR 16 uses the same strictly increasing sequence layout as the Slot store.
Recover the physical row identity so lookups of the same axiom-set ID can be
joined across the store, prefix and point-admission AIRs. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets

open Swirl Stores LevelMax Expressions ExportCore

private def sequenceMatches (a : Air) : Bool :=
  a.zeros.contains (off 2) && a.zeros.contains nextLive &&
    Range.splitMatches a (.cur 0) (.cur 1) (.cur 3) (.cur 4) &&
    Range.splitMatches a (.cur 2) difference (.cur 5) (.cur 6)

/-- The AXSET store uses the same live-prefix and strict ID comparison as Slot. -/
def checkStoreOrder (key : OracleCircuit) : Bool :=
  (key.circuit.airs[16]?).any sequenceMatches

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkStoreOrder

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

private theorem locate_store {id len opened : F} {digest : J0.Digest}
    (batch : Batch key params pvs heights traces events) (inv : checkInventory key = true)
    (sent : Reads events id len opened digest) :
    ∃ a trace pv j, key.circuit.airs[16]? = some a ∧ traces[16]? = some (some trace) ∧
      pvs[a.id]? = some pv ∧ j < trace.size ∧
      let r := frameAt trace pv j
      cell r.cur 0 = 1 ∧ id = cell r.cur 1 ∧ len = cell r.cur 7 ∧
        opened = cell r.cur 10 ∧ digest = rowDigest r 11 := by
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inv).1).1
  obtain ⟨routing, complete⟩ := Bool.and_eq_true_iff.mp inv
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, nonzero, notOne⟩ := match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide : 34 ≠ 2) sent
  obtain ⟨i, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, row, registered, eq⟩ :=
    event_origin batch.evaluation hm
  have bus : it.bus = 34 := congrArg (fun e : Event => e.1.1) eq
  have routed := List.all_eq_true.mp (List.all_eq_true.mp routing a (List.mem_of_getElem? airAt))
    it registered
  simp only [bus, bne_self_eq_false, Bool.false_or] at routed
  split at routed
  · have bit := Range.requestCountBit_sound routed (row_total row).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at bit
    exact (bit.elim nonzero notOne).elim
  obtain ⟨_, listed, provider⟩ := List.any_eq_true.mp routed
  cases List.mem_singleton.mp listed
  simp only [Bool.and_eq_true, beq_iff_eq] at provider
  obtain ⟨airId, rfl⟩ := provider
  have index := (HeightLimit.covers_at cover airAt).1.symm.trans airId
  change i = 16 at index
  subst i
  have checked := List.all_eq_true.mp complete store List.mem_cons_self
  simp only [show store.air = 16 from rfl, airAt, Option.any_some, Member.matches,
    Bool.and_eq_true, List.contains_iff_mem] at checked
  have offChecked : off 42 ∈ a.zeros := checked.1.1.1.2
  have live := live_of_off ((row_total row).1 _ offChecked) (col := 42) (by
    intro h
    have count : -cell (frameAt trace pv j).cur 42 = m := congrArg Prod.snd eq
    rw [h] at count
    exact nonzero count.symm)
  have msg := (congrArg (fun e : Event => e.1.2) eq).symm
  simp only [emit, Member.provider, store, setRead, List.map_cons, total, words_eval,
    List.cons.injEq] at msg
  exact ⟨a, trace, pv, j, airAt, traceAt, pvAt, hj, live, msg⟩

private theorem sequence_strict {a : Air} {trace : Trace} {pv : Array F}
    (batch : Batch key params pvs heights traces events)
    (inv : checkStoreOrder key = true) (airAt : key.circuit.airs[16]? = some a)
    (traceAt : traces[16]? = some (some trace)) (pvAt : pvs[a.id]? = some pv) :
    ∀ i j, i < j → j < trace.size → cell (frameAt trace pv j).cur 0 = 1 →
      (cell (frameAt trace pv i).cur 1).val < (cell (frameAt trace pv j).cur 1).val := by
  have shape := inv
  simp only [checkStoreOrder, airAt, Option.any_some, sequenceMatches, Bool.and_eq_true,
    List.contains_iff_mem] at shape
  obtain ⟨⟨⟨offNext, transition⟩, seqSplit⟩, diffSplit⟩ := shape
  have rows (j : Nat) (hj : j < trace.size) := Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  have bounds := batch.bounds
  have bounded (j : Nat) (hj : j < trace.size) (live : cell (frameAt trace pv j).cur 0 = 1) :
      (cell (frameAt trace pv j).cur 1).val < 2 ^ 28 := by
    obtain ⟨_, row, included⟩ := rows j hj
    exact (Range.split_of_row bounds row included seqSplit live).2
  have step (j : Nat) (hj : j + 1 < trace.size)
      (live : cell (frameAt trace pv (j + 1)).cur 0 = 1) :
      cell (frameAt trace pv j).cur 0 = 1 ∧
      (cell (frameAt trace pv j).cur 1).val < (cell (frameAt trace pv (j + 1)).cur 1).val := by
    obtain ⟨_, row, included⟩ := rows j (show j < trace.size by omega)
    have next : (frameAt trace pv j).next = (frameAt trace pv (j + 1)).cur := by
      simp [frameAt, Nat.mod_eq_of_lt hj]
    have notLast : (frameAt trace pv j).last = false := by
      simp [frameAt, show j + 1 ≠ trace.size by omega]
    have gate := (row_total row).1 _ transition
    simp only [nextLive, total, notLast, next, live] at gate
    have on : cell (frameAt trace pv j).cur 2 = 1 := by grind
    have current := live_of_off ((row_total row).1 _ offNext) (by rw [on]; decide)
    have diff := (Range.split_of_row bounds row included diffSplit on).2
    have affine := Range.strictDifferenceMatches_sound (params := params) (r := frameAt trace pv j)
      (diff := difference) (left := .cur 1) (right := .next 1) (by decide)
    simp only [total, next] at affine
    exact ⟨current, (Range.lt28 (bounded j (by omega) current) (bounded (j + 1) hj live)
      diff affine).1⟩
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro lt hj live
    obtain ⟨prior, strict⟩ := step j hj live
    by_cases same : i = j
    · simpa only [same] using strict
    · exact Nat.lt_trans (ih (by omega) (by omega) prior) strict

theorem reads_agree {id l l' f f' : F} {d d' : J0.Digest}
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (left : Reads events id l f d) (right : Reads events id l' f' d') :
    l = l' ∧ f = f' ∧ d = d' := by
  obtain ⟨a, trace, pv, i, aAt, traceAt, pvAt, hi, live, idEq, lenEq, flagEq, digEq⟩ :=
    locate_store batch inventory left
  obtain ⟨a', trace', pv', j, aAt', traceAt', pvAt', hj, live', idEq', lenEq', flagEq', digEq'⟩ :=
    locate_store batch inventory right
  cases Option.some.inj (aAt.symm.trans aAt')
  cases Option.some.inj (Option.some.inj (traceAt.symm.trans traceAt'))
  cases Option.some.inj (pvAt.symm.trans pvAt')
  have sorted := sequence_strict batch order aAt traceAt pvAt
  have sameId := congrArg Fin.val (idEq.symm.trans idEq')
  have sameRow : i = j := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact (Nat.ne_of_lt (sorted i j lt hj live')) sameId
    · exact (Nat.ne_of_lt (sorted j i gt hi live)) sameId.symm
  subst j
  exact ⟨lenEq.trans lenEq'.symm, flagEq.trans flagEq'.symm, digEq.trans digEq'.symm⟩

end VLean.K.AxiomSets
