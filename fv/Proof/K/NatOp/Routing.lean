import Proof.K.NatOp.Rows
import Proof.K.Expressions.Rows

/-! The provider of a unit request on the NatOp bus of a checked K batch.

The boundary of a batch holds compression events only, so a positive unit
event on bus 147 is balanced by a local event whose count is neither zero
nor one. No interaction with a bit count emits such an event. The
inventory leaves register 33 of AIR 11, and the count of that register is
nonzero on a live row only. That row is a row of the slot store, and its
message carries the index, the class column and the flag column. -/

set_option autoImplicit false
namespace VLean.K.NatOp

open Swirl
open Stores (Store ReadAt)
open Expressions (Batch)

/-- A unit request on the NatOp bus is served by register 33 of a live row
of AIR 11. The row satisfies every polynomial of the AIR, and the message
of the request is the message of the register on this row. -/
structure Served (key : OracleCircuit) (params : Array F) (traces : List (Option Trace))
    (message : List F) (a : Air) (trace : Trace) (pv : Array F) (j : Nat) : Prop where
  airAt : key.circuit.airs[air]? = some a
  atRegister : a.interactions[register]? = some provider
  traceAt : traces[air]? = some (some trace)
  inBounds : j < trace.size
  zero : ∀ poly ∈ a.zeros, total params (frameAt trace pv j) poly = 0
  live : cell (frameAt trace pv j).cur 0 = 1
  payload : message = [cell (frameAt trace pv j).cur 1, cell (frameAt trace pv j).cur 236,
    cell (frameAt trace pv j).cur 243]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {message : List F} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}

/-- Every unit request on the NatOp bus of a checked batch is served by
register 33 of a live row of AIR 11. -/
theorem served_of_request (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true)
    (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ (a : Air) (trace : Trace) (pv : Array F) (j : Nat),
      Served key params traces message a trace pv j := by
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨count, matched, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation) boundaryBus
      (by decide : bus ≠ 2) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, _, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation matched
  have onBus : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have countEq : total params (frameAt trace pv j) it.count = count := congrArg Prod.snd eq
  have zeros := (row_total accepted).1
  obtain ⟨position, atPosition⟩ := List.mem_iff_getElem?.mp registered
  rcases interaction_of_inventory inventory (List.mem_of_getElem? airAt) atPosition onBus with
    bit | ⟨id, rfl, rfl⟩
  · have value := Range.requestCountBit_sound bit zeros
    rw [countEq] at value
    exact (value.elim notZero notOne).elim
  · have atStore : index = air := (HeightLimit.covers_at cover airAt).1.symm.trans id
    subst atStore
    obtain ⟨_, gated, _⟩ := layout_of_inventory inventory airAt
    have nonzero : cell (frameAt trace pv j).cur 244 ≠ 0 := by
      intro off
      change -cell (frameAt trace pv j).cur 244 = count at countEq
      rw [off] at countEq
      exact notZero countEq.symm
    have live : cell (frameAt trace pv j).cur 0 = 1 := by
      have poly := zeros _ gated
      simp only [inactive, total] at poly
      have factor := ((babyBear_mul_eq_zero _ _).mp poly).resolve_right nonzero
      grind
    exact ⟨a, trace, pv, j, airAt, atPosition, traceAt, hj, zeros, live,
      (congrArg (fun e : Event => e.1.2) eq).symm⟩

/-- The serving row satisfies the polynomials of the class and of the flag. -/
theorem Served.valid (h : Served key params traces message a trace pv j)
    (inventory : checkInventory key = true) : Valid params (frameAt trace pv j) :=
  ⟨h.live, fun poly mem => h.zero poly ((layout_of_inventory inventory h.airAt).2.2 poly mem)⟩

/-- The serving row is the live row of the slot store at its index. -/
theorem Served.read (h : Served key params traces message a trace pv j) :
    ReadAt traces .slot trace j (cell (frameAt trace pv j).cur 1)
      (Store.slot.fields (frameAt trace pv j).cur) :=
  ⟨h.traceAt, h.inBounds, h.live, rfl, rfl⟩

end VLean.K.NatOp
