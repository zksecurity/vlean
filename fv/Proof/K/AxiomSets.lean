import Proof.K.AxiomSets.Opening
import Proof.K.Point.Axiom.Rows
import Proof.EndToEnd.Target

/-! Read the AXSET commitment of each point export from the actual store.
An AIR 201 singleton is the added dependency in the union request. The
exported commitment is the union result read from the slot's own set ID. -/

set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] VLean.K.setupParams
namespace VLean.K.AxiomSets

open Swirl Expressions ExportCore EndToEnd
open J0.Encoding (logOf unpack)
open private point_routes from Proof.K.Point.Opening

private def pointRead (air : Nat) : Nat × Interaction :=
  if air = 201 then (27, setRead 27 144 145 146)
  else if air = 203 then (35, setRead 36 178 179 180)
  else (38, setRead 36 202 203 204)

def checkPointReads (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    if [201, 202, 203, 204].contains a.id then
      a.interactions[(pointRead a.id).1]? == some (pointRead a.id).2
    else true

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkPointReads

/-- All four point declarations take their set ID from the AXSET field of
the slot record. -/
def pointSetId (air : Nat) (r : Frame) : F :=
  cell r.cur (if air = 201 then 27 else 36)

variable {key : OracleCircuit} {a : Air} {params : Array F} {r : Frame}
  {out events : List Event} {route : Route} {bus : Nat} {occurrence : F}
  {core : J0.Digest} {p : Equiv.Perm Block} {seen : Finset Block}
  {w : Witness} {imports exports : Digest} {trace : Trace}

theorem point_read (inventory : checkPointReads key = true)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (point : route.air ∈ [201, 202, 203, 204]) :
    ∃ len opened, Reads events (pointSetId route.air r) len opened (route.entry params r).axiomSet := by
  have inv := List.all_eq_true.mp inventory a member
  rw [provider.airId, ite_eq_left (List.contains_iff_mem.mpr point)] at inv
  have emitRead := provider.included _ (L.row_emit provider.accepted
    (List.mem_of_getElem? (beq_iff_eq.mp inv)))
  refine ⟨cell r.cur (if route.air = 201 then 144 else if route.air = 203 then 178 else 202),
    cell r.cur (if route.air = 201 then 145 else if route.air = 203 then 179 else 203), ?_⟩
  have read {id len opened digest : Nat} (live : cell r.cur 0 = 1)
      (sent : emit params r (setRead id len opened digest) ∈ events) :
      Reads events (cell r.cur id) (cell r.cur len) (cell r.cur opened) (rowDigest r digest) := by
    simpa only [Reads, emit, setRead, List.map_cons, total, words_eval, live] using sent
  rcases point_routes provider.listed point with rfl | rfl | rfl | rfl
  · exact read provider.live emitRead
  · exact read provider.live emitRead
  · exact read provider.live emitRead
  · exact read provider.live emitRead

/-- The production witness gives the same evaluation, range lookups and
local balance as the expression-store proofs. -/
theorem batch_of_checked (check : KeyChecks key) (stores : Stores.checkInventory key = true)
    (batch : CheckedBatch key params p seen w imports exports events trace) :
    Batch key params w.publicValues w.heights w.traces events := by
  refine ⟨check.decoded, stores, batch.evaluation, _, batch.balance, ?_⟩
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  exact check.compressBus

theorem setup_of_prepared {pub : Public} (prepared : Prepared K.setupParams pub p seen) :
    SetupLogged (pub.setup.params .K) (logOf p seen) := by
  obtain ⟨_, _, run, le⟩ := prepared.kernelRun
  exact setup_of_run run le

/-- A read of the reserved ID in the checked witness returns the empty
AXSET digest computed by the same setup run. -/
theorem empty_of_batch {len opened : F} {digest : J0.Digest}
    (check : KeyChecks key) (stores : Stores.checkInventory key = true)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (setup : SetupLogged params (logOf p seen)) (good : ¬J0.Bad (logOf p seen))
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (read : Reads events 0 len opened digest) :
    len = 0 ∧ digest = paramDigest params 352 ∧ Opens (logOf p seen) [] digest := by
  let checked := batch_of_checked check stores batch
  have length := (empty_record checked inventory order setup batch.logged good read).1
  exact ⟨length, empty_of_read checked inventory setup read⟩

/-- AIR 201's added dependency opens to exactly its exported address.
The ID is the same one passed to AxiomUnion by the admission. -/
theorem axiom_singleton_of_batch (check : KeyChecks key)
    (stores : Stores.checkInventory key = true)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (setup : SetupLogged params (logOf p seen)) (good : ¬J0.Bad (logOf p seen))
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (axiomInventory : Point.Axiom.checkInventory key = true)
    (judgments : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (admission : route.air = 201) :
    ∃ len opened digest, Reads events (cell r.cur 143) len opened digest ∧
      Opens (logOf p seen) [(route.entry params r).address] digest ∧
      (opened = 0 ∧ len = 0 ∨ opened = 1 ∧ len = 1) := by
  let checked := batch_of_checked check stores batch
  have premises := Point.Axiom.premises_of_provider axiomInventory
    (Judgment.Routing.of_batch checked judgments ranks) member provider admission
  obtain ⟨len, opened, digest, read, _⟩ :=
    singleton_of_request checked inventory setup batch.logged premises.axiomSingleton
  have meaning := singleton_record checked inventory order setup batch.logged good
    premises.axiomSingleton read
  rw [Point.Axiom.provider_address provider admission]
  exact ⟨len, opened, digest, read, meaning⟩

/-- When the consumer opens the same AXSET as the point export, its bound
uniquely determines the list committed by that point. The returned bound
retains the permission check and its witness from StatementOpening. -/
theorem statement_bound {claim : Claim} {entry : Entry} {addresses : List J0.Digest}
    (statement : StatementOpening p seen claim entry) (good : ¬J0.Bad (logOf p seen))
    (opening : Opens (logOf p seen) addresses entry.axiomSet) :
    ∃ allowed bound : List Digest, addresses = bound.map unpack ∧
      bound.length ≤ 3 ∧ (∀ b ∈ bound, b ∈ allowed) ∧
      bound.Pairwise (fun a b => a.toList < b.toList) ∧
      List.Forall₂ (Encoder.PermissionOpening (logOf p seen)) claim.allowed allowed := by
  obtain ⟨_, _, _, _, _, _, allowed, bound, _, _, _, len, mem, sorted, hash, perms⟩ := statement
  have consumer : Opens (logOf p seen) (bound.map unpack) entry.axiomSet := by
    simpa only [Opens, List.length_map] using hash
  exact ⟨allowed, bound, opening.unique good consumer, len, mem, sorted, perms⟩

/-- Match the point export's store lookup to a supplied open record, recover
the exact AXSET payload, and identify it with the consumer's bound. -/
theorem point_bound_of_batch {claim : Claim} {len : F}
    (check : KeyChecks key) (stores : Stores.checkInventory key = true)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (pointInventory : checkPointReads key = true)
    (setup : SetupLogged params (logOf p seen)) (good : ¬J0.Bad (logOf p seen))
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (point : route.air ∈ [201, 202, 203, 204])
    {digest : J0.Digest} (read : Reads events (pointSetId route.air r) len 1 digest)
    (statement : StatementOpening p seen claim (route.entry params r)) :
    digest = (route.entry params r).axiomSet ∧
    ∃ addresses : List J0.Digest, addresses.length = len.val ∧
      Opens (logOf p seen) addresses digest ∧
      ∃ allowed bound : List Digest, addresses = bound.map unpack ∧
        bound.length ≤ 3 ∧ (∀ b ∈ bound, b ∈ allowed) ∧
        bound.Pairwise (fun a b => a.toList < b.toList) ∧
        List.Forall₂ (Encoder.PermissionOpening (logOf p seen)) claim.allowed allowed := by
  let checked := batch_of_checked check stores batch
  obtain ⟨_, _, pointRead⟩ := point_read pointInventory member provider point
  have eq := (reads_agree checked inventory order read pointRead).2.2
  obtain ⟨addresses, length, _, opening⟩ :=
    opened_of_read checked inventory order setup batch.logged read
  exact ⟨eq, addresses, length, opening, statement_bound statement good (eq ▸ opening)⟩

end VLean.K.AxiomSets
