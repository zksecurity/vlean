import Proof.K.Slot.Staged
import Batteries.Tactic.OpenPrivate

/-! Follow unit requests through the balance of a checked batch. The static
tests identify the request gate and the payload fields shared by the two
interactions on a row. -/

set_option autoImplicit false
namespace VLean.K.History.Completed
open Swirl
open private inactive active_of_inactive from Proof.K.Ranks.Provider

local notation "c" => Swirl.Expr.cur

def project {α : Type} (fallback : α) (message : List α) (indices : List Nat) : List α :=
  indices.map (fun i => message[i]?.getD fallback)

theorem project_total (params : Array F) (r : Frame) (message : List Swirl.Expr)
    (indices : List Nat) :
    project 0 (message.map (total params r)) indices =
      (project (.lit 0) message indices).map (total params r) := by
  simp only [project, List.map_map, List.getElem?_map, Function.comp_def]
  apply List.map_congr_left
  intro i _
  cases message[i]? <;> rfl

/-- Each interaction on the specified bus has a bit count or matches the
provider test. -/
def checkBus (key : OracleCircuit) (bus : Nat) (provider : Air → Interaction → Bool) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun it =>
    it.bus != bus || Range.requestCountBit a.zeros it.count || provider a it

theorem provider_of_request {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {bus : Nat} {message : List F}
    {provider : Air → Interaction → Bool}
    (batch : Expressions.Batch key params pvs heights traces events)
    (internal : bus ≠ 2) (checked : checkBus key bus provider = true)
    (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ (a : Air) (r : Frame) (out : List Event) (it : Interaction) (m : F),
      row a params r = some out ∧ (∀ e ∈ out, e ∈ events) ∧
        emit params r it = ((bus, message), m) ∧ m ≠ 0 ∧ provider a it = true := by
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨m, hm, nonzero, notUnit⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus internal sent
  obtain ⟨_, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  have onBus : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have test := List.all_eq_true.mp (List.all_eq_true.mp checked a
    (List.mem_of_getElem? airAt)) it registered
  simp only [onBus, bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at test
  rcases test with bit | shape
  · have count : total params (frameAt trace pv j) it.count = m := congrArg Prod.snd eq
    have unit := Range.requestCountBit_sound bit (row_total accepted).1
    rw [count] at unit
    exact (unit.elim nonzero notUnit).elim
  · obtain ⟨actual, same, included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have sameOut := Option.some.inj (same.symm.trans accepted)
    subst actual
    exact ⟨a, _, out, it, m, accepted, included, eq, nonzero, shape⟩

/-- The receiving interaction is a signed multiplicity gated by the
selector that also enables the outbound request. -/
def usesGate (a : Air) (it : Interaction) (gate : Swirl.Expr) : Bool :=
  match it.count with
  | .neg (.cur mult) => inactive a gate mult
  | _ => false

theorem gate_of_match {a : Air} {it : Interaction} {gate : Swirl.Expr}
    {params : Array F} {r : Frame} {out : List Event} {m : F}
    (shape : usesGate a it gate = true) (accepted : row a params r = some out)
    (count : total params r it.count = m) (nonzero : m ≠ 0) :
    total params r gate = 1 := by
  unfold usesGate at shape
  split at shape
  · rename_i mult eq
    exact active_of_inactive shape accepted (fun h => nonzero (count.symm.trans (by
      simpa only [eq, total] using h)))
  · contradiction

/-- Transport the selected fields across a unit request on the same row. -/
def checkHop (a : Air) (it : Interaction) (incoming : List Nat)
    (nextBus : Nat) (outgoing : List Nat) : Bool :=
  a.interactions.any fun next =>
    next.bus == nextBus && next.weight == 1 && usesGate a it next.count &&
      project (.lit 0) it.message incoming == project (.lit 0) next.message outgoing

theorem follow_hop {a : Air} {it : Interaction} {params : Array F}
    {r : Frame} {out events : List Event} {bus nextBus : Nat}
    {message : List F} {m : F} {incoming outgoing : List Nat}
    (shape : checkHop a it incoming nextBus outgoing = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (eq : emit params r it = ((bus, message), m)) (nonzero : m ≠ 0) :
    ∃ next : List F, ((nextBus, next), (1 : F)) ∈ events ∧
      project 0 message incoming = project 0 next outgoing := by
  obtain ⟨next, registered, test⟩ := List.any_eq_true.mp shape
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  obtain ⟨⟨⟨onBus, _⟩, gate⟩, fields⟩ := test
  have live := gate_of_match gate accepted (congrArg Prod.snd eq) nonzero
  have payload : it.message.map (total params r) = message := congrArg (fun e : Event => e.1.2) eq
  refine ⟨next.message.map (total params r), ?_, ?_⟩
  · simpa only [emit, onBus, live] using included _ (L.row_emit accepted registered)
  · rw [← payload, project_total, project_total, fields]

/-- End a route with a staged AdmissionSpan containing the same selected
owner and endpoints. -/
def checkSpan (a : Air) (it : Interaction) (incoming : List Nat) : Bool :=
  a.interactions.any fun next =>
    next == ⟨59, .lit 1 :: project (.lit 0) it.message incoming, next.count, 1⟩ &&
      usesGate a it next.count

theorem follow_span {a : Air} {it : Interaction} {params : Array F}
    {r : Frame} {out events : List Event} {bus : Nat} {message : List F} {m : F}
    {incoming : List Nat}
    (shape : checkSpan a it incoming = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (eq : emit params r it = ((bus, message), m)) (nonzero : m ≠ 0) :
    ((59, 1 :: project 0 message incoming), (1 : F)) ∈ events := by
  obtain ⟨next, registered, test⟩ := List.any_eq_true.mp shape
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  have live := gate_of_match test.2 accepted (congrArg Prod.snd eq) nonzero
  have payload : it.message.map (total params r) = message := congrArg (fun e : Event => e.1.2) eq
  have sent := included _ (L.row_emit accepted registered)
  rw [← payload, project_total]
  unfold emit at sent
  rw [test.1] at sent
  simpa only [List.map_cons, total, live] using sent

end VLean.K.History.Completed
