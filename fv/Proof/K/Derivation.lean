import Proof.EndToEnd.Links
import Proof.K.Compression
import Proof.K.ImportRouting
import Proof.K.Exports

/-! Read a finite accumulator derivation as an induction over the actual
kernel traces. Every prior obligation comes from an active row of AIR 2. -/

set_option autoImplicit false
namespace VLean.K
open Swirl EndToEnd
open J0.Encoding (logOf unpack)

/-- These checks concern the fixed key. They do not filter witnesses. -/
structure KeyChecks (key : OracleCircuit) : Prop where
  decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key
  imports : importsAirMatches key = true
  routing : importRoutingMatches key = true
  exports : Exports.checkInventory key = true

theorem KeyChecks.candidate {key : OracleCircuit} (h : KeyChecks key) :
    Generated.candidateCircuit = some key :=
  (Generated.decodeCircuitChecked_iff.mp
    (Generated.decodeCheckedKernel_iff.mp h.decoded).1).1

theorem KeyChecks.compressBus {key : OracleCircuit} (h : KeyChecks key) :
    key.compressBus = 2 := by
  have decoded := h.candidate
  simp only [Generated.candidateCircuit, Generated.decodeCircuit, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at decoded
  obtain ⟨_, _, _, _, rfl⟩ := decoded
  rfl

/-- All tables use the same local events. The only boundary messages in K
are the raw permutation providers, so all other buses balance locally. -/
structure CheckedBatch (key : OracleCircuit) (params : Array F) (p : Equiv.Perm Block)
    (seen : Finset Block) (w : Witness) (imports exports : Digest)
    (events : List Event) (trace : Trace) : Prop where
  requests : w.requests = []
  rows : RowsChecked p seen key params w []
  pv : w.publicValues = kernelPVs imports exports
  evaluation : evaluate key.circuit params w.publicValues w.heights w.traces = some events
  balance : Balanced (events ++ w.providers.map (providerEvent p key))
  logged : UnitCompressLogged (logOf p seen) events
  traceAt : w.traces[2]? = some (some trace)
  enumeration : ImportsEnumeration (logOf p seen) imports trace events

theorem checkedBatch_of_rows {key : OracleCircuit} {params : Array F} {p : Equiv.Perm Block}
    {seen : Finset Block} {w : Witness} {imports exports : Digest}
    (check : KeyChecks key) (req : w.requests = []) (rows : RowsChecked p seen key params w [])
    (pv : w.publicValues = kernelPVs imports exports) :
    ∃ events trace, CheckedBatch key params p seen w imports exports events trace := by
  have logged : ∀ events, evaluate key.circuit params w.publicValues w.heights w.traces =
      some events → UnitCompressLogged (logOf p seen) events :=
    fun _ ev => Compression.call_of_request check.decoded rows req ev
  obtain ⟨events, trace, ev, traceAt, enumeration⟩ :=
    imports_of_checked (kernel_shapes_of_decode check.candidate) check.imports rows pv logged
  obtain ⟨actual, heval, balance⟩ := rows.sat
  rw [ev] at heval
  cases Option.some.inj heval
  simp only [req, List.map_nil, List.nil_append] at balance
  exact ⟨events, trace, req, rows, pv, ev, balance, logged events ev, traceAt, enumeration⟩

/-- Both uses of a rank-zero import inherit the induction hypothesis of
an active row, after dropping the slot or occurrence index. -/
theorem CheckedBatch.imported {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness} {imports exports : Digest}
    {events : List Event} {trace : Trace} {valid : J0.Digest → Prop}
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (check : KeyChecks key)
    (prior : ∀ i ∈ importRowIndices trace, valid (importRowCore trace i)) :
    (∀ msg, ((41, msg), (1 : F)) ∈ events → valid (msg.drop 1)) ∧
    (∀ msg, ((119, msg), (-1 : F)) ∈ events → valid (msg.drop 1)) := by
  have mem {core : J0.Digest} (h : core ∈ importRowCores trace) : valid core := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact prior i hi
  obtain ⟨decl, judgment⟩ := import_cores_of_checked check.decoded check.imports check.routing
    batch.rows batch.requests batch.pv batch.evaluation batch.traceAt
  exact ⟨fun m h => mem (decl m h), fun m h => mem (judgment m h)⟩

theorem CheckedBatch.export_request {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness} {imports exports : Digest}
    {events : List Event} {trace : Trace} {core : J0.Digest}
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (check : KeyChecks key) (good : ¬J0.Bad (logOf p seen))
    (setup : Exports.SetupLogged params (logOf p seen))
    (cores : Exports.CoreRequestsLogged events (logOf p seen))
    (opened : L.ExportUnder (logOf p seen) core (unpack exports)) :
    Exports.CoreRequested events core := by
  have balanced : Exports.TreeBalanced events := by
    refine Exports.treeBalanced_of_boundary batch.balance ?_
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    simp [providerEvent, check.compressBus]
  have at3 : w.publicValues[3]? = some exports.toArray := by rw [batch.pv]; rfl
  exact Exports.export_request check.candidate check.exports batch.evaluation at3 balanced
    setup batch.logged cores good opened

/-- Each induction step receives a checked export opening and prior results
for precisely the active imports. Repeated rows remain distinct indices. -/
theorem derived_induction {key : OracleCircuit} {params : Array F} {p : Equiv.Perm Block}
    {seen : Finset Block} {core : J0.Digest} {valid : J0.Digest → Prop}
    (check : KeyChecks key) (good : ¬J0.Bad (logOf p seen))
    (step : ∀ w imports exports events trace result,
      CheckedBatch key params p seen w imports exports events trace →
      (∀ i ∈ importRowIndices trace, valid (importRowCore trace i)) →
      L.ExportUnder (logOf p seen) result (unpack exports) → valid result)
    (derived : Derived key params p seen core) : valid core := by
  induction derived with
  | batch req rows pv fold prior opened ih =>
    obtain ⟨events, trace, batch⟩ := checkedBatch_of_rows check req rows pv
    refine step _ _ _ events trace _ batch ?_ opened
    intro i hi
    apply ih
    rw [(batch.enumeration.exact_cores good).mp fold]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩

end VLean.K
