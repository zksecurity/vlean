import Proof.K.Structural
import Proof.K.Judgment.Rule

/-! Standalone helper rows of the projection rules. The rows provide
messages with constant or computed fields and send requests whose messages
contain constants, so the provider message is a list of expressions and
such requests are listed as interactions. Every listed row has to be
present, and every register on the bus must be either a checked request
bit or one of the listed providers. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Stores Expressions

structure Member where
  air : Nat
  mult : Nat
  message : List Swirl.Expr
  reqs : List Requirement
  sends : List Interaction := []

def Member.provider (m : Member) (bus : Nat) : Interaction :=
  ⟨bus, m.message, .neg (.cur m.mult), 0⟩

def Member.matches (m : Member) (bus : Nat) (a : Air) : Bool :=
  a.id == m.air && a.interactions.contains (m.provider bus) &&
  a.zeros.contains (off m.mult) && m.reqs.all Requirement.current &&
  m.reqs.all (Requirement.matches a) && m.sends.all a.interactions.contains

def checkMembers (key : OracleCircuit) (bus : Nat) (members : List Member) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun i => i.bus != bus ||
    (if i.weight == 1 then Range.requestCountBit a.zeros i.count
     else members.any fun m => a.id == m.air && i == m.provider bus)) &&
  members.all fun m => (key.circuit.airs[m.air]?).any (m.matches bus)

/-- The provider row found for a unit request: its checked requirements,
its listed requests and the equality of the two messages. -/
structure Received (params : Array F) (events : List Event) (m : Member) (message : List F)
    (r : Frame) : Prop where
  checked : Checked events m.reqs r
  sends : ∀ it ∈ m.sends, emit params r it ∈ events
  message : message = m.message.map (total params r)

theorem receive {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {members : List Member} {message : List F}
    (batch : Batch key params pvs heights traces events)
    (localBus : bus ≠ 2) (inv : checkMembers key bus members = true)
    (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ m ∈ members, ∃ r, Received params events m message r := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨count, hm, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation)
      boundaryBus localBus sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  obtain ⟨all, complete⟩ := Bool.and_eq_true_iff.mp inv
  have guardIt := List.all_eq_true.mp (List.all_eq_true.mp all a (List.mem_of_getElem? airAt))
    it registered
  have actual : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  simp only [actual, bne_self_eq_false, Bool.false_or] at guardIt
  split at guardIt
  · have bit := Range.requestCountBit_sound guardIt (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = count from congrArg Prod.snd eq] at bit
    exact (bit.elim notZero notOne).elim
  obtain ⟨m, mem, isMember⟩ := List.any_eq_true.mp guardIt
  simp only [Bool.and_eq_true, beq_iff_eq] at isMember
  obtain ⟨idAt, rfl⟩ := isMember
  have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
  subst index
  obtain ⟨out', accepted', included⟩ :=
    Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  have same := Option.some.inj (accepted'.symm.trans accepted)
  subst out'
  have checked := List.all_eq_true.mp complete m mem
  simp only [airAt, Option.any_some, Member.matches, Bool.and_eq_true,
    List.contains_iff_mem] at checked
  have live := Stores.live_of_off ((row_total accepted).1 _ checked.1.1.1.2)
    (col := m.mult) (by
      intro z
      apply notZero
      have negated : -cell (frameAt trace pv j).cur m.mult = count := congrArg Prod.snd eq
      rw [z] at negated
      exact negated.symm)
  refine ⟨m, mem, frameAt trace pv j,
    ⟨.of_row batch.bounds accepted included live checked.1.1.2 checked.1.2 rfl, ?_, ?_⟩⟩
  · intro request listed
    exact included _ (L.row_emit accepted
      (List.contains_iff_mem.mp (List.all_eq_true.mp checked.2 request listed)))
  · exact (congrArg (fun e : Event => e.1.2) eq).symm

end VLean.K.Judgment.Projection
