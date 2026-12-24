import Proof.K.Imports
import Proof.K.Compression.Counts

/-! Internal bus balance ties import openings to the active rows of the imports fold. -/

set_option autoImplicit false
namespace VLean.K

open Swirl

private def signedProviderBit (zeros : List Expr) : Expr → Bool
  | .neg count => Compression.countBit zeros count
  | _ => false

private def checkImportCount (zeros : List Expr) (i : Interaction) : Bool :=
  if i.bus == 41 then Compression.countBit zeros i.count
  else if i.bus == 119 then signedProviderBit zeros i.count
  else true

/-- All ImportCore interactions outside AIR 2 have unsigned bit counts,
and all JudgmentImport interactions outside AIR 2 have negated bit counts.
AIR 2 is checked in full by `importsAirMatches`. -/
def importRoutingMatches (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    a.id == 2 || a.interactions.all (checkImportCount a.zeros)

private theorem signedProviderBit_sound {zeros : List Expr} {count : Expr}
    {params : Array F} {r : Frame}
    (checked : signedProviderBit zeros count = true)
    (satisfied : ∀ poly ∈ zeros, total params r poly = 0) :
    total params r count = 0 ∨ total params r count = -1 := by
  cases count <;> simp only [signedProviderBit, Bool.false_eq_true] at checked
  rename_i count
  rcases Compression.countBit_sound checked satisfied with off | on
  · left
    rw [total, off]
    rfl
  · right
    rw [total, on]

private def importCoreProvider : Interaction :=
  ⟨41, .cur 1 :: L.registers .cur 2, .neg (.cur 48), 0⟩

private theorem importsCore_of_live {params : Array F} {rows : Trace} {pv : Array F}
    {j : Nat} {i : Interaction} (hj : j < rows.size)
    (zeros : ∀ e ∈ importsAir.zeros, total params (frameAt rows pv j) e = 0)
    (route : i = importCoreProvider ∨ i = importsJudgmentRequest)
    (live : (emit params (frameAt rows pv j) i).2 ≠ 0) :
    (emit params (frameAt rows pv j) i).1.2.drop 1 ∈ importRowCores rows := by
  let r := frameAt rows pv j
  have bit : cell r.cur 0 = 0 ∨ cell r.cur 0 = 1 :=
    Compression.countBit_sound (count := .cur 0) (by decide) zeros
  have active : cell r.cur 0 = 1 := by
    refine bit.resolve_left fun off => ?_
    have noJudgment := zeros (.sub (.mul (.cur 0) (.cur 46)) (.cur 47)) (by decide)
    have h47 : cell r.cur 47 = 0 := by
      change cell r.cur 0 * cell r.cur 46 - cell r.cur 47 = 0 at noJudgment
      rw [off, Fin.zero_mul] at noJudgment
      grind
    rcases route with rfl | rfl
    · have h48 := zeros
        (.mul (.add (.add (.lit 1) (.mul (.cur 0) importsNegOne)) (.cur 47)) (.cur 48))
        (by decide)
      change (1 + cell r.cur 0 * (-1) + cell r.cur 47) * cell r.cur 48 = 0 at h48
      rw [off, h47, Fin.zero_mul] at h48
      change 1 * cell r.cur 48 = 0 at h48
      rw [Fin.one_mul] at h48
      apply live
      change -cell r.cur 48 = 0
      rw [h48]
      rfl
    · exact live h47
  have mem : j ∈ importRowIndices rows := by
    change j ∈ (List.range' 0 rows.size).filter
      (fun i => cell (rows[i]?.getD #[]) 0 == 1)
    refine List.mem_filter.mpr ⟨by simpa using hj, ?_⟩
    exact beq_iff_eq.mpr active
  have core : importRowCore rows j ∈ importRowCores rows :=
    List.mem_map.mpr ⟨j, mem, rfl⟩
  change L.cols (frameAt rows pv j).cur 2 8 ∈ importRowCores rows at core
  rcases route with rfl | rfl <;>
    simpa only [emit, importCoreProvider, importsJudgmentRequest, List.map_cons,
      (L.emit_cols _ _ _).1, List.drop_succ_cons, List.drop_zero] using core

/-- At either import bus, an event with a nonzero count in the opposite
direction must come from an active row of AIR 2. -/
private theorem import_core_of_opposite_count {key : OracleCircuit}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events : List Event} {rows : Trace} {event : Event}
    (cover : Generated.heightLimit.covers key.circuit.airs = true)
    (airMatches : importsAirMatches key = true)
    (routing : importRoutingMatches key = true)
    (evaluated : evaluate key.circuit params pvs heights traces = some events)
    (traceAt : traces[2]? = some (some rows))
    (mem : event ∈ events) (bus : event.1.1 = 41 ∨ event.1.1 = 119)
    (live : event.2 ≠ 0) (opposite : event.2 ≠ if event.1.1 = 41 then 1 else -1) :
    event.1.2.drop 1 ∈ importRowCores rows := by
  obtain ⟨outputs, tables, rfl⟩ := evaluate_tables _ _ _ _ _ _ evaluated
  obtain ⟨out, hout, hmem⟩ := List.mem_flatten.mp mem
  obtain ⟨⟨air, trace⟩, hentry, htable⟩ := mapM_mem_out _ _ _ tables out hout
  obtain ⟨index, atIndex⟩ := List.getElem?_of_mem hentry
  obtain ⟨airAt, traceAtIndex⟩ := List.getElem?_zip_eq_some.mp atIndex
  have id := (HeightLimit.covers_at cover airAt).1
  obtain ⟨shape, pv, height, _, _, _, facts⟩ := tableCall_facts _ _ _ _ _ _ _ htable
  obtain ⟨j, hj, rowEvents, hrowMem, hrow⟩ := table_event_mem _ _ _ _ _ _ _ facts _ hmem
  obtain ⟨zeros, rfl⟩ := row_total hrow
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrowMem
  change i.bus = 41 ∨ i.bus = 119 at bus
  change total params _ i.count ≠ 0 at live
  change total params _ i.count ≠ (if i.bus = 41 then 1 else -1) at opposite
  by_cases imports : air.id = 2
  · have indexEq : index = 2 := id.symm.trans imports
    rw [indexEq] at airAt traceAtIndex
    have airEq : air = importsAir :=
      Option.some.inj (airAt.symm.trans (importsAir_of_matches airMatches))
    have traceEq : trace = some rows := Option.some.inj (traceAtIndex.symm.trans traceAt)
    subst air
    subst trace
    have route : i = importCoreProvider ∨ i = importsJudgmentRequest := by
      simp only [importsAir, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact .inl rfl | exact .inr rfl | rcases bus with h | h <;> contradiction
    exact importsCore_of_live hj zeros route live
  · have airMem := List.mem_of_getElem? airAt
    have hAir := List.all_eq_true.mp routing air airMem
    simp only [beq_eq_false_iff_ne.mpr imports, Bool.false_or] at hAir
    have hCount := List.all_eq_true.mp hAir i hi
    exfalso
    rcases bus with h41 | h119
    · rw [ite_eq_left h41] at opposite
      have bit : Compression.countBit air.zeros i.count = true := by
        simpa [checkImportCount, h41] using hCount
      exact (Compression.countBit_sound bit zeros).elim live opposite
    · have hnot41 : i.bus ≠ 41 := by rw [h119]; decide
      rw [ite_eq_right hnot41] at opposite
      have bit : signedProviderBit air.zeros i.count = true := by
        simpa [checkImportCount, h119] using hCount
      exact (signedProviderBit_sound bit zeros).elim live opposite

private theorem net_filter_bus (events : List Event) (key : Key) :
    net (events.filter fun e => e.1.1 == key.1) key = net events key := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    by_cases h : e.1.1 = key.1
    · simp [h, net_cons, ih]
    · have ne : e.1 ≠ key := fun eq => h (congrArg Prod.fst eq)
      simp [h, net_cons, ne, ih]

private theorem balanced_internal_bus {p : Equiv.Perm EndToEnd.Block} {key : OracleCircuit}
    {w : EndToEnd.Witness} {events : List Event} (bus : Nat)
    (balance : Balanced (events ++ w.providers.map (EndToEnd.providerEvent p key)))
    (internal : bus ≠ key.compressBus) :
    Balanced (events.filter fun e => e.1.1 == bus) := by
  intro k
  by_cases same : k.1 = bus
  · have hfilter : (w.providers.map (EndToEnd.providerEvent p key)).filter
        (fun e => e.1.1 == k.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      obtain ⟨provider, _, rfl⟩ := List.mem_map.mp he
      change ¬ (key.compressBus == k.1) = true
      simpa only [beq_iff_eq, same] using Ne.symm internal
    have boundary : net (w.providers.map (EndToEnd.providerEvent p key)) k = 0 := by
      rw [← net_filter_bus, hfilter, net_nil]
    have h := balance k
    rw [net_append, boundary, Fin.add_zero] at h
    simpa only [← same, net_filter_bus] using h
  · have noneAtKey : (events.filter fun e => e.1.1 == bus).filter
        (fun e => e.1.1 == k.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have eq := beq_iff_eq.mp (List.mem_filter.mp he).2
      simp [eq, Ne.symm same]
    rw [← net_filter_bus, noneAtKey, net_nil]

/-- Every unit ImportCore request and every live JudgmentImport provider
in a successful K evaluation carries the core of an active imports row.
Both messages have a leading slot or occurrence index before their core. -/
theorem import_cores_of_checked {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {params : Array F} {w : EndToEnd.Witness} {events : List Event} {rows : Trace}
    {imports exports : EndToEnd.Digest}
    (decoded : Generated.decodeCheckedKernel slots = some key)
    (airMatches : importsAirMatches key = true)
    (routing : importRoutingMatches key = true)
    (checked : EndToEnd.RowsChecked p seen key params w [])
    (noRequests : w.requests = [])
    (pv : w.publicValues = EndToEnd.kernelPVs imports exports)
    (evaluated : evaluate key.circuit params w.publicValues w.heights w.traces = some events)
    (traceAt : w.traces[2]? = some (some rows)) :
    (∀ msg, ((41, msg), (1 : F)) ∈ events → msg.drop 1 ∈ importRowCores rows) ∧
    (∀ msg, ((119, msg), (-1 : F)) ∈ events → msg.drop 1 ∈ importRowCores rows) := by
  have layout := (Generated.decodeCheckedKernel_iff.mp decoded).1
  obtain ⟨decodeCircuit, cover⟩ := Generated.decodeCircuitChecked_iff.mp layout
  have compressBus : key.compressBus = 2 := by
    simp only [Generated.decodeCircuit, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at decodeCircuit
    obtain ⟨_, _, _, _, rfl⟩ := decodeCircuit
    rfl
  obtain ⟨actual, heval, balance⟩ := checked.sat
  have eq := Option.some.inj (heval.symm.trans evaluated)
  subst actual
  simp only [noRequests, List.map_nil, List.nil_append] at balance
  rw [pv] at evaluated
  have small := Generated.event_bound layout evaluated
  have bound (bus : Nat) :
      (events.filter fun e => e.1.1 == bus).length < 2013265921 :=
    Nat.lt_of_le_of_lt (List.length_filter_le _ _) small
  constructor
  · intro msg sent
    have internal := balanced_internal_bus 41 balance (by rw [compressBus]; decide)
    have sent' : ((41, msg), (1 : F)) ∈ events.filter (fun e => e.1.1 == 41) :=
      List.mem_filter.mpr ⟨sent, rfl⟩
    obtain ⟨m, hm, live, opposite⟩ := internal.match_send (bound 41) sent'
    exact import_core_of_opposite_count cover airMatches routing evaluated traceAt
      (List.mem_filter.mp hm).1 (.inl rfl) live opposite
  · intro msg sent
    have internal := balanced_internal_bus 119 balance (by rw [compressBus]; decide)
    have sent' : ((119, msg), (-1 : F)) ∈ events.filter (fun e => e.1.1 == 119) :=
      List.mem_filter.mpr ⟨sent, rfl⟩
    obtain ⟨m, hm, live, opposite⟩ := internal.match_receive (bound 119) sent'
    exact import_core_of_opposite_count cover airMatches routing evaluated traceAt
      (List.mem_filter.mp hm).1 (.inr rfl) live opposite

#print axioms import_cores_of_checked

end VLean.K
