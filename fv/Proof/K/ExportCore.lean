import Proof.K.ExportCore.Setup
import Proof.K.Entries
import Proof.K.Exports
import Proof.K.Imports
import Proof.K.Compression

set_option autoImplicit false
namespace VLean.K.ExportCore
open Swirl J0

def rowDigest (r : Frame) (start : Nat) : Digest :=
  (List.range 8).map (fun i => cell r.cur (start + i))

private theorem Limbs.read_length (limbs : Limbs) (params : Array F) (r : Frame) :
    (limbs.read params r).length = 8 := by
  cases limbs <;> simp [Limbs.read, Limbs.exprs]

private theorem read_eq (limbs : Limbs) (params : Array F) (r : Frame) :
    limbs.read params r = limbs.exprs.map (total params r) := rfl

theorem read_row (params : Array F) (r : Frame) (start : Nat) :
    (Limbs.row start).read params r = rowDigest r start := by
  simp [Limbs.read, Limbs.exprs, rowDigest, List.map_map, Function.comp_def, total]

theorem read_params (params : Array F) (r : Frame) (start : Nat) :
    (Limbs.params start).read params r = paramDigest params start := by
  simp [Limbs.read, Limbs.exprs, paramDigest, List.map_map, Function.comp_def, total]

private theorem restore (left raw result : Digest) (hl : left.length = 8)
    (hr : raw.length = 8) (ho : result.length = 8)
    (step : ∀ i (il : i < left.length) (ir : i < raw.length) (io : i < result.length),
      raw[i] + left[i] = result[i]) :
    List.zipWith (· + ·) raw left = result := by
  apply List.ext_getElem (by simp [hl, hr, ho])
  intro i hi hj
  rw [List.getElem_zipWith]
  exact step i (by simp_all) (by simp_all) hj

theorem logged_seedStep {route : Route} {params : Array F} {r : Frame}
    {events : List Event} {log : Log} (seed : Nat) (addr : Limbs) (state : Nat)
    (negative : ∀ i < 8, cell params (seed + 1 + 2 * i) = -cell params (seed + 2 * i))
    (compress : UnitCompressLogged log events)
    (live : cell r.cur route.gateCol = 1)
    (sent : emit params r (route.seedStep seed addr state) ∈ events) :
    (⟨paramDigest params seed, addr.read params r, rowDigest r state⟩ : Call) ∈ log := by
  let raw := (List.range 8).map (fun i => cell params (seed + 1 + 2 * i) + cell r.cur (state + i))
  have event : ((2, paramDigest params seed ++ addr.read params r ++ raw), (1 : F)) ∈ events := by
    simpa only [emit, Route.seedStep, List.map_append, ← read_eq, read_params,
      List.map_map, Function.comp_def, total, raw, live] using sent
  have feed : List.zipWith (· + ·) raw (paramDigest params seed) = rowDigest r state := by
    apply restore _ _ _ (by simp [paramDigest]) (by simp [raw]) (by simp [rowDigest])
    intro i il _ _
    have hi : i < 8 := by simpa [paramDigest] using il
    simp only [raw, paramDigest, rowDigest, List.getElem_map, List.getElem_range,
      negative i hi]
    grind
  have call := compress _ _ _ (by simp [paramDigest]) (addr.read_length _ _)
    (by simp [raw]) event
  simpa only [feed] using call

theorem logged_rowStep {route : Route} {params : Array F} {r : Frame}
    {events : List Event} {log : Log} (left : Nat) (right : Limbs)
    (compress : UnitCompressLogged log events) (live : cell r.cur route.gateCol = 1)
    (sent : emit params r (route.rowStep left right) ∈ events) :
    (⟨rowDigest r left, right.read params r, rowDigest r (left + 8)⟩ : Call) ∈ log := by
  let raw := (List.range 8).map (fun i =>
    if route.air < 211 then cell r.cur (left + 8 + i) + cell r.cur (left + i) * (-1)
    else cell r.cur (left + i) * (-1) + cell r.cur (left + 8 + i))
  have event : ((2, rowDigest r left ++ right.read params r ++ raw), (1 : F)) ∈ events := by
    simpa only [emit, Route.rowStep, List.map_append, ← read_eq, read_row,
      List.map_map, Function.comp_def, total, apply_ite (total params r), raw, live] using sent
  have feed : List.zipWith (· + ·) raw (rowDigest r left) = rowDigest r (left + 8) := by
    apply restore _ _ _ (by simp [rowDigest]) (by simp [raw]) (by simp [rowDigest])
    intro i _ _ _
    simp only [raw, rowDigest, List.getElem_map, List.getElem_range]
    split <;> grind
  have call := compress _ _ _ (by simp [rowDigest]) (right.read_length _ _)
    (by simp [raw]) event
  simpa only [feed] using call

private theorem quotient_slot {route : Route} {slot : Nat} (listed : route ∈ routes)
    (kind : route.computation = .quotient slot) : slot ∈ [1744, 1824, 1904, 1984] := by
  have h : routes.all (fun r => match r.computation with
      | .chain .. => true
      | .quotient n => decide (n ∈ [1744, 1824, 1904, 1984])) = true := by decide
  have matching := List.all_eq_true.mp h route listed
  simpa only [kind, decide_eq_true_eq] using matching

/-- The lookup's three uncompressed fields, at the route's actual column offsets. -/
def Route.entry (route : Route) (params : Array F) (r : Frame) : Entry :=
  match route.computation with
  | .chain _ address info axiomSet _ =>
    ⟨address.read params r, info.read params r, axiomSet.read params r⟩
  | .quotient slot =>
    ⟨paramDigest params (slot - 32), paramDigest params (slot - 16), paramDigest params 352⟩

/-- The same three compression registers implement CORE on the import and
export paths. They are enabled by the row selector even when the row's
export is unused. A precomputed CORE must come from the quotient package. -/
theorem Route.opens_of_row {route : Route} {a : Air} {params : Array F} {r : Frame}
    {out events : List Event} {core : Digest} {log : Log}
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur route.gateCol = 1) (output : route.output.read params r = core)
    (compressions : ∀ reg ∈ route.compressions, a.interactions[reg.1]? = some reg.2)
    (quotient : ∀ slot, route.computation = .quotient slot → slot ∈ [1744, 1824, 1904, 1984])
    (setup : SetupLogged params log) (compress : UnitCompressLogged log events) :
    Entry.Opens log core (route.entry params r) := by
  unfold Route.entry
  cases kind : route.computation with
  | chain reg addr info axiomSet state =>
    have emitAt (i : Nat) (it : Interaction) (mem : (i, it) ∈ route.compressions) :
        emit params r it ∈ events :=
      included _ (L.row_emit accepted
        (List.mem_of_getElem? (compressions _ mem)))
    have c0 := logged_seedStep 384 addr state setup.negative compress live
      (emitAt reg _ (by simp [Route.compressions, kind, Route.headerStep]))
    have c1 := logged_rowStep state info compress live
      (emitAt (reg + 1) _ (by simp [Route.compressions, kind]))
    have c2 := logged_rowStep (state + 8) axiomSet compress live
      (emitAt (reg + 2) _ (by simp [Route.compressions, kind]))
    have hcore := output
    simp only [Route.output, kind, read_row] at hcore
    rw [show state + 16 = state + 8 + 8 by omega] at hcore
    rw [hcore] at c2
    exact .step setup.header (.step c0 (.step c1 (.step c2 .done)))
  | quotient coreSlot =>
    have hcore := output
    simp only [Route.output, kind, read_params] at hcore
    obtain ⟨_, _, c0, c1, c2⟩ := setup.quotient coreSlot (quotient coreSlot kind)
    rw [hcore] at c2
    exact .step setup.header (.step c0 (.step c1 (.step c2 .done)))

/-- Recover the authenticated CORE payload at a matched provider. The row-local
case reads address, info and axiom-set from the three actual compression
messages. The quotient case uses the corresponding precomputed setup calls. -/
theorem ProviderRow.core_hash {route : Route} {a : Air} {params : Array F} {r : Frame}
    {out events : List Event} {bus : Nat} {occurrence : F} {core : Digest} {log : Log}
    (provider : ProviderRow route a params r out events bus occurrence core)
    (setup : SetupLogged params log) (compress : UnitCompressLogged log events) :
    Entry.Opens log core (route.entry params r) := by
  exact Route.opens_of_row provider.accepted provider.included provider.live provider.output
    provider.compressions (fun _ => quotient_slot provider.listed) setup compress

/-- Checked local K rows authenticate the CORE digest requested by each export
leaf. Its ExportCore or JudgmentExport message is balanced entirely locally. -/
theorem coreRequestsLogged_of_evaluate {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event} {log : Log}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (compress : UnitCompressLogged log events) (setup : SetupLogged params log) :
    Exports.CoreRequestsLogged events log := by
  intro core requested
  have route (bus : Nat) (occurrence : F) (kind : bus = 45 ∨ bus = 120)
      (sent : ((bus, occurrence :: core), (1 : F)) ∈ events) :
      ∃ address info axiomSet : Digest, Hash log 81 [address, info, axiomSet] core := by
    obtain ⟨route, _, r, _, _, provider⟩ :=
      provider_of_request decoded checked evaluation balanced boundaryBus kind sent
    let e := route.entry params r
    exact ⟨e.address, e.info, e.axiomSet, provider.core_hash setup compress⟩
  rcases requested with ⟨slot, sent⟩ | ⟨index, sent⟩
  · exact route 45 slot (.inl rfl) sent
  · exact route 120 index (.inr rfl) sent

/-- A checked K witness with no external requests authenticates its leaf
cores in the final execution log, provided the setup calls are logged there. -/
theorem coreRequestsLogged_of_checked {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {w : EndToEnd.Witness} {events : List Event}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : checkInventory key = true)
    (rows : EndToEnd.RowsChecked p seen key params w [])
    (noRequests : w.requests = [])
    (evaluated : evaluate key.circuit params w.publicValues w.heights w.traces = some events)
    (setup : SetupLogged params (J0.Encoding.logOf p seen)) :
    Exports.CoreRequestsLogged events (J0.Encoding.logOf p seen) := by
  obtain ⟨actual, heval, balance⟩ := rows.sat
  rw [evaluated] at heval
  cases Option.some.inj heval
  simp only [noRequests, List.map_nil, List.nil_append] at balance
  have bus : key.compressBus = 2 := by
    have d := (Generated.decodeCircuitChecked_iff.mp
      (Generated.decodeCheckedKernel_iff.mp decoded).1).1
    simp only [Generated.decodeCircuit, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at d
    obtain ⟨_, _, _, _, rfl⟩ := d
    rfl
  refine coreRequestsLogged_of_evaluate decoded checked evaluated balance ?_ ?_ setup
  · intro e he
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp he
    exact bus
  · exact Compression.call_of_request decoded rows noRequests evaluated

end VLean.K.ExportCore
