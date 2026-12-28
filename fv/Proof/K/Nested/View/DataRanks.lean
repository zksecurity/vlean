import Proof.K.Nested.View.Source
import Proof.TermAdmission.Ownership

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions

open private interactionMatches multiplicityColumn rank_split_of_guard active_rank_gate count_of_multiplicity
  from Proof.K.Ranks.Provider

/-- IndData and CtorData carry a provider rank in their final field. Check
the same rank split and multiplicity gate as on the four judgment buses. -/
def checkDataRanks (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    a.interactions.all fun i => (i.bus != 84 && i.bus != 85) || interactionMatches a i

theorem data_rank {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {pre : List F} {rank : F}
    (batch : Batch key params pvs heights traces events) (inventory : checkDataRanks key = true)
    (busKind : bus = 84 ∨ bus = 85)
    (sent : ((bus, pre ++ [rank]), (1 : F)) ∈ events) :
    rank.val < 2 ^ 28 := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balance, ext⟩ := batch.balance
  have internal : bus ≠ 2 := by rcases busKind with rfl | rfl <;> decide
  obtain ⟨count, provider, nz, no⟩ :=
    Stores.match_local balance (Generated.event_bound layout batch.evaluation) ext internal sent
  obtain ⟨_, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, msg⟩ :=
    Stores.event_origin batch.evaluation provider
  obtain ⟨out', accepted', included⟩ :=
    Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  cases Option.some.inj (accepted'.symm.trans accepted)
  have matched := List.all_eq_true.mp (List.all_eq_true.mp inventory a (List.mem_of_getElem? airAt)) it registered
  have same : it.bus = bus := congrArg (fun e : Event => e.1.1) msg
  have check : interactionMatches a it = true := by
    rcases busKind with rfl | rfl <;> simpa [same] using matched
  have countEq : total params (frameAt trace pv j) it.count = count := congrArg Prod.snd msg
  unfold interactionMatches at check
  split at check
  · rename_i mult column
    have countShape := count_of_multiplicity column
    rw [countShape, total, total] at countEq
    have msgEq : it.message.map (total params (frameAt trace pv j)) = pre ++ [rank] :=
      congrArg (fun e : Event => e.1.2) msg
    have ranks := congrArg List.getLast? msgEq
    simp only [List.getLast?_map, List.getLast?_append, List.getLast?_singleton, Option.some_or] at ranks
    obtain ⟨source, sourceAt, rfl⟩ := Option.map_eq_some_iff.mp ranks
    simp only [sourceAt, Option.any_some, Bool.or_eq_true, decide_eq_true_eq] at check
    rcases check with rfl | splitOK
    · change (0 : F).val < 2 ^ 28
      decide
    · obtain ⟨gate, low, high, gateOK, rankOK⟩ := rank_split_of_guard splitOK
      exact (Range.split_of_row batch.bounds accepted included rankOK
        (active_rank_gate gateOK accepted (countEq ▸ nz))).2
  · have bit := Range.requestCountBit_sound check (row_total accepted).1
    rw [countEq] at bit
    exact (bit.elim nz no).elim

/-- Existing K judgment metadata readings supply the inductive and
constructor facts. Only the arbitrary-ordinal CtorOf interpretation is
additional to the Stuck interface, which reads ordinal zero. -/
theorem SourceData.of_declarations {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {d : Decoders} {before : Core.Families.Context}
    (batch : Batch key params pvs heights traces events) (checked : checkDataRanks key = true)
    {ds : List Core.Admission.Declaration} (ok : Core.Admission.Admits ds before)
    (decl : Judgment.Stuck.ReadsDeclarations before d events)
    (ctorOf : ∀ {i parent j}, ((86, [i, parent, j]), (1 : F)) ∈ events →
      before.2.ctorOf (d.slot i) (d.slot parent) j.val) :
    SourceData events d before :=
  ⟨fun sent _ => ⟨data_rank batch checked (pre := [_, _, _, _, _]) (.inl rfl) sent, decl.indData sent⟩,
    fun sent _ => ⟨data_rank batch checked (pre := [_, _, _]) (.inr rfl) sent, decl.ctorData sent⟩,
    fun sent _ => ⟨ctorOf sent, ((TermAdmission.owned ok).1.ctorOf _ _ _ (ctorOf sent)).2⟩⟩

end VLean.K.Nested.View
