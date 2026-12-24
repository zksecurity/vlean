import Proof.K.Compression.Counts
import Proof.EndToEnd.CircuitExecution
import Proof.J0.Game

set_option autoImplicit false
namespace VLean.K.Compression

open Swirl EndToEnd

/-- All local events on the compression bus, including inactive registers,
have a count of zero or one. -/
theorem local_count_bit {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events : List Event} {event : Event}
    (checked : checkCounts key = true)
    (evaluated : evaluate key.circuit params pvs heights traces = some events)
    (mem : event ∈ events) (bus : event.1.1 = key.compressBus) :
    event.2 = 0 ∨ event.2 = 1 := by
  obtain ⟨outputs, tables, rfl⟩ :=
    evaluate_tables key.circuit params pvs heights traces events evaluated
  obtain ⟨out, hout, hmem⟩ := List.mem_flatten.mp mem
  obtain ⟨⟨air, trace⟩, hair, htable⟩ := mapM_mem_out _ _ _ tables out hout
  obtain ⟨shape, pv, height, _, _, _, facts⟩ :=
    tableCall_facts key.circuit params pvs heights air trace out htable
  obtain ⟨i, _, rowEvents, hrowMem, hrow⟩ :=
    table_event_mem air shape params pv height trace out facts event hmem
  obtain ⟨zeros, rfl⟩ := row_total hrow
  obtain ⟨interaction, hinteraction, rfl⟩ := List.mem_map.mp hrowMem
  have checkAir := List.all_eq_true.mp checked air (List.of_mem_zip hair).1
  have checkInteraction := List.all_eq_true.mp checkAir interaction hinteraction
  change interaction.bus = key.compressBus at bus
  simp [bus] at checkInteraction
  exact countBit_sound checkInteraction zeros

/-- Select the raw output, or add back the left input for application
compression. The request match below shows these slices have eight limbs. -/
def requestOutput (feedForward : Bool) (message : List F) : List F :=
  if feedForward then List.zipWith (· + ·) (message.drop 16) (message.take 8)
  else message.drop 16

private theorem requestOutput_of_message (p : Equiv.Perm Block) (input : Block)
    (feedForward : Bool) :
    requestOutput feedForward (input.1.toList ++ input.2.toList ++ (p input).1.toList) =
      if feedForward then (J0.Encoding.call p input).out else (p input).1.toList := by
  have left : (input.1.toList ++ input.2.toList ++ (p input).1.toList).take 8 =
      input.1.toList := by
    rw [List.append_assoc]
    simp
  have raw : (input.1.toList ++ input.2.toList ++ (p input).1.toList).drop 16 =
      (p input).1.toList := by
    simpa using List.drop_append_length (l₁ := input.1.toList ++ input.2.toList)
      (l₂ := (p input).1.toList)
  simp only [requestOutput, left, raw, J0.Encoding.call, J0.Encoding.unpack]

/-- Every live local compression request matches a provider query in the
actual execution. The message carries the raw output, and adding back the
left half recovers the digest in the final J0 log. -/
theorem request_in_final_log {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {p : Equiv.Perm Block} {seen : Finset Block} {params : Array F}
    {w : Witness} {events : List Event} {message : List F}
    (decoded : Generated.decodeCheckedKernel slots = some key)
    (rows : RowsChecked p seen key params w []) (noRequests : w.requests = [])
    (evaluated : evaluate key.circuit params w.publicValues w.heights w.traces = some events)
    (sent : ((key.compressBus, message), (1 : F)) ∈ events) :
    ∃ input : Block, input ∈ seen ∧
      message = input.1.toList ++ input.2.toList ++ (p input).1.toList ∧
      J0.Encoding.call p input ∈ J0.Encoding.logOf p seen ∧
      ∀ feedForward : Bool, requestOutput feedForward message =
        if feedForward then (J0.Encoding.call p input).out else (p input).1.toList := by
  obtain ⟨layout, checked⟩ := Generated.decodeCheckedKernel_iff.mp decoded
  obtain ⟨actual, heval, balance⟩ := rows.sat
  rw [evaluated] at heval
  cases Option.some.inj heval
  simp only [noRequests, List.map_nil, List.nil_append] at balance
  obtain ⟨count, provider, _⟩ :=
    balance.match_send_suffix (Generated.event_bound layout evaluated) sent
      (fun e he same => local_count_bit checked evaluated he (congrArg Prod.fst same))
  obtain ⟨row, hrow, hprovider⟩ := List.mem_map.mp provider
  have hm : message = row.1.1.toList ++ row.1.2.toList ++ (p row.1).1.toList :=
    (congrArg (fun e : Event => e.1.2) hprovider).symm
  have seenInput := rows.exposed row hrow
  refine ⟨row.1, seenInput, hm, (J0.Encoding.mem_logOf p seen _).mpr ⟨_, seenInput, rfl⟩, ?_⟩
  intro feedForward
  rw [hm]
  exact requestOutput_of_message p row.1 feedForward

theorem call_of_request {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {p : Equiv.Perm Block} {seen : Finset Block} {params : Array F}
    {w : Witness} {events : List Event}
    (decoded : Generated.decodeCheckedKernel slots = some key)
    (rows : RowsChecked p seen key params w []) (noRequests : w.requests = [])
    (evaluated : evaluate key.circuit params w.publicValues w.heights w.traces = some events)
    (a b raw : J0.Digest) (ha : a.length = 8) (hb : b.length = 8) (_ : raw.length = 8)
    (sent : ((2, a ++ b ++ raw), (1 : F)) ∈ events) :
    J0.Call.mk a b (List.zipWith (· + ·) raw a) ∈ J0.Encoding.logOf p seen := by
  have bus : key.compressBus = 2 := by
    have d := (Generated.decodeCircuitChecked_iff.mp
      (Generated.decodeCheckedKernel_iff.mp decoded).1).1
    simp only [Generated.decodeCircuit, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at d
    obtain ⟨_, _, _, _, rfl⟩ := d
    rfl
  rw [← bus] at sent
  obtain ⟨input, _, eq, logged, _⟩ := request_in_final_log decoded rows noRequests evaluated sent
  obtain ⟨ab, rfl⟩ := List.append_inj eq (by simp [ha, hb])
  obtain ⟨rfl, rfl⟩ := List.append_inj ab (by simp [ha])
  exact logged

end VLean.K.Compression
