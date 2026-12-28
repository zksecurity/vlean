import Proof.K.Expressions.Rows

/-! Local origin of a unit request on an internal bus of a checked K
batch. The boundary of a batch contributes to the compression bus only.
On any other bus a positive unit event is balanced by a local event whose
count is neither zero nor one, so the interaction that emits it does not
have a bit count. The inventory of a bus then identifies that interaction
with a provider register. -/

set_option autoImplicit false
namespace VLean.K.Shape

open Swirl
open Expressions (Batch)

/-- An interaction of an evaluated row whose event has the key of a unit
request and whose count is not a bit. The row satisfies every polynomial
of its AIR, and every event of the row belongs to the evaluation. -/
structure Served (key : OracleCircuit) (params : Array F) (events : List Event)
    (bus : Nat) (message : List F) (a : Air) (r : Frame) (it : Interaction) : Prop where
  airAt : key.circuit.airs[a.id]? = some a
  zero : ∀ poly ∈ a.zeros, total params r poly = 0
  send : ∀ request ∈ a.interactions, emit params r request ∈ events
  registered : it ∈ a.interactions
  onBus : it.bus = bus
  payload : it.message.map (total params r) = message
  nonzero : total params r it.count ≠ 0
  unconstrained : ¬Range.requestCountBit a.zeros it.count = true

/-- Every unit request on a bus other than the compression bus is served
by an interaction of an evaluated row whose count is not a bit. -/
theorem served_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Batch key params pvs heights traces events) {bus : Nat} {message : List F}
    (internal : bus ≠ 2) (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ (a : Air) (r : Frame) (it : Interaction), Served key params events bus message a r it := by
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨count, matched, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation) boundaryBus
      internal sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation matched
  have id : a.id = index := (HeightLimit.covers_at cover airAt).1
  obtain ⟨actual, acceptedAgain, included⟩ :=
    Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  have same : actual = out := Option.some.inj (acceptedAgain.symm.trans accepted)
  subst actual
  have zeros := (row_total accepted).1
  have countEq : total params (frameAt trace pv j) it.count = count := congrArg Prod.snd eq
  refine ⟨a, frameAt trace pv j, it, id ▸ airAt, zeros,
    fun request mem => included _ (L.row_emit accepted mem), registered,
    congrArg (fun e : Event => e.1.1) eq, congrArg (fun e : Event => e.1.2) eq, ?_, ?_⟩
  · rw [countEq]
    exact notZero
  · intro bit
    have value := Range.requestCountBit_sound bit zeros
    rw [countEq] at value
    exact value.elim notZero notOne

end VLean.K.Shape
