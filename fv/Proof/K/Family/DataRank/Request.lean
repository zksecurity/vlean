import Proof.K.Family.DataRank.Inventory
import Proof.K.Expressions.Rows
import Proof.K.Range.Comparison

/-! An IndData or CtorData request comes with a slot request for the same
identifier, of kind 4 or 5, at exactly the same rank. The request is on the
row of the matched provider, so nothing is assumed about the consumer. -/

set_option autoImplicit false
namespace VLean.K.Family.DataRank
open Swirl Expressions

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {bus : Nat} {id rank : F}

/-- The matching provider is active, and its own row requests the slot. -/
theorem slot_of_message {rest : List F} (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (data : bus = 84 ∨ bus = 85)
    (sent : ((bus, id :: rest), (1 : F)) ∈ events) :
    ∃ u ty v hv ax rank tail, (id :: rest).getLast? = some rank ∧
      ((7, id :: kindOf bus :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ events := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balance, ext⟩ := batch.balance
  have internal : bus ≠ 2 := by rcases data with rfl | rfl <;> decide
  obtain ⟨count, provider, nz, no⟩ :=
    Stores.match_local balance (Generated.event_bound layout batch.evaluation) ext internal sent
  obtain ⟨_, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, msg⟩ :=
    Stores.event_origin batch.evaluation provider
  obtain ⟨out', accepted', included⟩ := Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  cases Option.some.inj (accepted'.symm.trans accepted)
  have same : it.bus = bus := congrArg (fun e : Event => e.1.1) msg
  have countEq : total params (frameAt trace pv j) it.count = count := congrArg Prod.snd msg
  have fields : it.message.map (total params (frameAt trace pv j)) = id :: rest :=
    congrArg (fun e : Event => e.1.2) msg
  have satisfied := (row_total accepted).1
  have check := List.all_eq_true.mp (List.all_eq_true.mp checked a (List.mem_of_getElem? airAt)) it
    registered
  have onBus : dataBus it.bus = true := by rcases data with rfl | rfl <;> simp [dataBus, same]
  simp only [onBus, Bool.not_true, Bool.false_or, interactionMatches] at check
  split at check
  · next mult column =>
    rw [column, total, total] at countEq
    have live : cell (frameAt trace pv j).cur mult ≠ 0 := by
      intro zero
      exact nz (by rw [← countEq, zero]; rfl)
    split at check
    · next idE rankE first final =>
      have idEq : total params (frameAt trace pv j) idE = id := by
        have := congrArg List.head? fields
        simpa [first] using this
      have last := congrArg List.getLast? fields
      rw [List.getLast?_map, final, Option.map_some] at last
      obtain ⟨req, listed, shape⟩ := List.any_eq_true.mp check
      obtain ⟨u, ty, v, hv, ax, tail, eq⟩ := slotRequest_sound shape satisfied live
      refine ⟨u, ty, v, hv, ax, _, tail, last.symm, ?_⟩
      have found := included _ (L.row_emit accepted listed)
      rw [eq, idEq, same] at found
      exact found
    · contradiction
  · have bit := Range.requestCountBit_sound check satisfied
    rw [countEq] at bit
    exact (bit.elim nz no).elim

theorem slot_of_data {mid : List F} (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (data : bus = 84 ∨ bus = 85)
    (sent : ((bus, id :: (mid ++ [rank])), (1 : F)) ∈ events) :
    ∃ u ty v hv ax tail,
      ((7, id :: kindOf bus :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ events := by
  obtain ⟨u, ty, v, hv, ax, last, tail, h, found⟩ := slot_of_message batch checked data sent
  rw [← List.cons_append, List.getLast?_append, List.getLast?_singleton] at h
  have eq : rank = last := Option.some.inj h
  exact ⟨u, ty, v, hv, ax, tail, eq.symm ▸ found⟩

theorem slot_of_indData {np ni nc flag : F} (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    (sent : ((84, [id, np, ni, nc, flag, rank]), (1 : F)) ∈ events) :
    ∃ u ty v hv ax tail,
      ((7, id :: 4 :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ events :=
  slot_of_data (mid := [np, ni, nc, flag]) batch checked (.inl rfl) sent

theorem slot_of_ctorData {np nf : F} (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    (sent : ((85, [id, np, nf, rank]), (1 : F)) ∈ events) :
    ∃ u ty v hv ax tail,
      ((7, id :: 5 :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ events :=
  slot_of_data (mid := [np, nf]) batch checked (.inr rfl) sent

/-- Slot records are unique, so any slot request for the identifier has the
kind and the rank of the data message. -/
theorem slot_agrees {mid tail : List F} {kind u ty v hv ax last : F}
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (data : bus = 84 ∨ bus = 85)
    (sent : ((bus, id :: (mid ++ [rank])), (1 : F)) ∈ events)
    (slot : ((7, id :: kind :: u :: ty :: v :: hv :: ax :: last :: tail), (1 : F)) ∈ events) :
    kind = kindOf bus ∧ last = rank := by
  obtain ⟨_, _, _, _, _, _, found⟩ := slot_of_data batch checked data sent
  obtain ⟨_, balance, ext⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) slot found
  simp only [List.cons.injEq] at same
  exact ⟨same.1, same.2.2.2.2.2.2.1⟩

end VLean.K.Family.DataRank
