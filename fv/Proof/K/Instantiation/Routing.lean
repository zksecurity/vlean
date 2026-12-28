import Proof.K.Instantiation.Inventory
import Proof.K.Expressions.Rows

/-! Route a unit Inst request to the live provider row that balances it. -/

set_option autoImplicit false
namespace VLean.K.Instantiation
open Swirl
local notation "c" => Swirl.Expr.cur

/-- A unit request `Inst(e, s, k, out)` on bus 10, in the order of
`Rule::expr_substitution`: source, substitution array, cutoff and result. -/
def UnitRequest (events : List Event) (e s k out : F) : Prop :=
  ((10, [e, s, k, out]), (1 : F)) ∈ events

/-- The exact message of a nonzero Inst provider on an evaluated row. -/
structure ProviderRow (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event)
    (rule : Rule) (a : Air) (trace : Trace) (pv : Array F) (j : Nat) (rowOut : List Event)
    (e s k out : F) : Prop where
  listed : rule ∈ rules
  airAt : key.circuit.airs[rule.air]? = some a
  traceAt : traces[rule.air]? = some (some trace)
  publicAt : pvs[rule.air]? = some pv
  rowIndex : j < trace.size
  accepted : row a params (frameAt trace pv j) = some rowOut
  included : ∀ event ∈ rowOut, event ∈ events
  live : cell (frameAt trace pv j).cur 0 = 1
  eEq : e = cell (frameAt trace pv j).cur rule.e
  sEq : s = cell (frameAt trace pv j).cur rule.s
  kEq : k = cell (frameAt trace pv j).cur rule.k
  outEq : out = cell (frameAt trace pv j).cur rule.out
  received : ∃ m : F, m ≠ 0 ∧ m ≠ 1 ∧
    emit params (frameAt trace pv j) rule.provider = ((10, [e, s, k, out]), m)

theorem Rule.live_of_off {rule : Rule} {params : Array F} {r : Frame}
    (zero : total params r rule.off = 0) (nonzero : cell r.cur rule.mult ≠ 0) :
    cell r.cur 0 = 1 := by
  unfold Rule.off at zero
  split at zero
  · simp only [total] at zero
    have eq := ((babyBear_mul_eq_zero _ _).mp zero).resolve_right nonzero
    grind
  · exact Stores.live_of_off zero nonzero

/-- Balance leaves a unit request on the internal bus 10 to a local
contribution other than zero or one. The inventory admits only the eleven
providers for it, and the multiplicity constraint makes its row live. -/
theorem provider_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {e s k out : F}
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (sent : UnitRequest events e s k out) :
    ∃ rule a trace pv j rowOut,
      ProviderRow key params pvs traces events rule a trace pv j rowOut e s k out := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation)
      boundaryBus (by decide : 10 ≠ 2) sent
  obtain ⟨index, a, trace, pv, j, rowOut, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  rcases inventory_at checked (List.mem_of_getElem? airAt) registered
    (congrArg (fun event : Event => event.1.1) eq) with bit | ⟨rule, listed, idAt, rfl⟩
  · have count := Range.requestCountBit_sound bit (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at count
    exact (count.elim notZero notOne).elim
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
    subst index
    obtain ⟨rowOut', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst rowOut'
    have live := rule.live_of_off ((row_total accepted).1 _ (row_inventory checked listed airAt).2.1)
      (by
        intro z
        apply notZero
        have count : -cell (frameAt trace pv j).cur rule.mult = m := congrArg Prod.snd eq
        rw [z] at count
        exact count.symm)
    have message := congrArg (fun event : Event => event.1.2) eq
    change [cell (frameAt trace pv j).cur rule.e, cell (frameAt trace pv j).cur rule.s,
      cell (frameAt trace pv j).cur rule.k, cell (frameAt trace pv j).cur rule.out] =
      [e, s, k, out] at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨eEq, sEq, kEq, outEq⟩ := message
    exact ⟨rule, a, trace, pv, j, rowOut, listed, airAt, traceAt, idAt ▸ pvAt, hj, accepted,
      included, live, eEq.symm, sEq.symm, kEq.symm, outEq.symm, m, notZero, notOne, eq⟩

end VLean.K.Instantiation
