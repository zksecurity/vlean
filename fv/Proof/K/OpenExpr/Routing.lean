import Proof.K.OpenExpr.Inventory

set_option autoImplicit false
namespace VLean.K.OpenExpr
open Swirl J0

def UnitRequest (events : List Event) (id bound : F) (digest : Digest) : Prop :=
  ((118, id :: bound :: digest), (1 : F)) ∈ events

/-- The exact message of a nonzero OpenExprHash provider on an evaluated row. -/
structure ProviderRow (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event)
    (k : Kind) (a : Air) (trace : Trace) (pv : Array F) (j : Nat) (out : List Event)
    (id bound : F) (digest : Digest) : Prop where
  airAt : key.circuit.airs[k.air]? = some a
  traceAt : traces[k.air]? = some (some trace)
  publicAt : pvs[k.air]? = some pv
  rowIndex : j < trace.size
  registered : k.provider ∈ a.interactions
  accepted : row a params (frameAt trace pv j) = some out
  included : ∀ e ∈ out, e ∈ events
  live : cell (frameAt trace pv j).cur 0 = 1
  idEq : id = cell (frameAt trace pv j).cur 1
  boundEq : bound = cell (frameAt trace pv j).cur 10
  digestEq : digest = L.cols (frameAt trace pv j).cur k.output 8
  received : ∃ m : F, m ≠ 0 ∧ m ≠ 1 ∧
    emit params (frameAt trace pv j) k.provider = ((118, id :: bound :: digest), m)

theorem provider_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {id bound : F} {digest : Digest}
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (sent : UnitRequest events id bound digest) :
    ∃ k a trace pv j out,
      ProviderRow key params pvs traces events k a trace pv j out id bound digest := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation)
      boundaryBus (by decide : 118 ≠ 2) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  rcases inventory_at checked (List.mem_of_getElem? airAt) registered
    (congrArg (fun e : Event => e.1.1) eq) with bit | ⟨k, idAt, rfl⟩
  · have count := Range.requestCountBit_sound bit (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at count
    exact (count.elim notZero notOne).elim
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
    subst index
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    have off : Stores.off (k.output + 8) ∈ a.zeros := by
      have h := row_inventory checked airAt
      simp only [Kind.checkRow, Bool.and_eq_true, List.contains_iff_mem] at h
      tauto
    have live := Stores.live_of_off ((row_total accepted).1 _ off)
      (col := k.output + 8) (by
        intro z
        apply notZero
        have count : -cell (frameAt trace pv j).cur (k.output + 8) = m := congrArg Prod.snd eq
        rw [z] at count
        exact count.symm)
    have message := congrArg (fun e : Event => e.1.2) eq
    change (cell (frameAt trace pv j).cur 1 ::
      cell (frameAt trace pv j).cur 10 :: L.cols (frameAt trace pv j).cur k.output 8) =
      id :: bound :: digest at message
    obtain ⟨idEq, rest⟩ := List.cons.inj message
    obtain ⟨boundEq, digestEq⟩ := List.cons.inj rest
    exact ⟨k, a, trace, pv, j, out, airAt, traceAt, idAt ▸ pvAt, hj, registered, accepted, included,
      live, idEq.symm, boundEq.symm, digestEq.symm, m, notZero, notOne, eq⟩

end VLean.K.OpenExpr
