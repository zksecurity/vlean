import Proof.K.Expressions.Air

/-! Local K rules whose providers have a single multiplicity column.
Every listed rule has to be present, and every register on the bus must
be either a checked request bit or one of the listed providers. -/

set_option autoImplicit false
namespace VLean.K
open Swirl Stores Expressions

namespace Structural

structure Rule where
  air : Nat
  mult : Nat
  cols : List Nat
  reqs : List Requirement

def Rule.provider (rule : Rule) (bus : Nat) : Interaction :=
  ⟨bus, rule.cols.map Swirl.Expr.cur, .neg (.cur rule.mult), 0⟩

def Rule.matches (rule : Rule) (bus : Nat) (a : Air) : Bool :=
  a.id == rule.air && a.interactions.contains (rule.provider bus) &&
  a.zeros.contains (off rule.mult) && rule.reqs.all Requirement.current &&
  rule.reqs.all (Requirement.matches a)

def checkBus (key : OracleCircuit) (bus : Nat) (rules : List Rule) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun i => i.bus != bus ||
    (if i.weight == 1 then Range.requestCountBit a.zeros i.count
     else rules.any fun rule => a.id == rule.air && i == rule.provider bus)) &&
  rules.all fun rule => (key.circuit.airs[rule.air]?).any (rule.matches bus)

theorem receive {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {rules : List Rule} {message : List F}
    (batch : Batch key params pvs heights traces events)
    (localBus : bus ≠ 2) (inv : checkBus key bus rules = true)
    (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ rule ∈ rules, ∃ r, Checked events rule.reqs r ∧ message = rule.cols.map (cell r.cur) := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, notZero, notOne⟩ :=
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
  · have count := Range.requestCountBit_sound guardIt (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at count
    exact (count.elim notZero notOne).elim
  obtain ⟨rule, mem, isRule⟩ := List.any_eq_true.mp guardIt
  simp only [Bool.and_eq_true, beq_iff_eq] at isRule
  obtain ⟨idAt, rfl⟩ := isRule
  have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
  subst index
  obtain ⟨out', accepted', included⟩ :=
    Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  have same := Option.some.inj (accepted'.symm.trans accepted)
  subst out'
  have checked := List.all_eq_true.mp complete rule mem
  simp only [airAt, Option.any_some, Rule.matches, Bool.and_eq_true, List.contains_iff_mem] at checked
  have live := Stores.live_of_off ((row_total accepted).1 _ checked.1.1.2)
    (col := rule.mult) (by
      intro z
      apply notZero
      have count : -cell (frameAt trace pv j).cur rule.mult = m := congrArg Prod.snd eq
      rw [z] at count
      exact count.symm)
  refine ⟨rule, mem, frameAt trace pv j,
    .of_row batch.bounds accepted included live checked.1.2 checked.2 rfl, ?_⟩
  have messageEq := congrArg (fun e : Event => e.1.2) eq
  simpa only [emit, Rule.provider, List.map_map, Function.comp_def, total] using messageEq.symm

end Structural
end VLean.K
