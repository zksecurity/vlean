import Proof.EndToEnd.Production
import Proof.EndToEnd.PermissionsLogged
import Proof.K.ExportCore.Static

/-! Identify the actual K provider that produced the accepted entry.
No rule interpretation or model-existence premise is used. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl
open J0.Encoding (logOf unpack)
open K.ExportCore (ProviderRow Route)
attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress

/-- An opening of the three entry fields by the consumer, independent of
how the entry was reached in the accumulator. -/
def StatementOpening (p : Equiv.Perm Block) (seen : Finset Block) (c : Claim) (e : K.Entry) : Prop :=
  ∃ (a i : Encoder.Ref) (schedule : Encoder.Schedule) (digests : Array Digest)
    (address info : Digest) (allowed bound : List Digest),
    Encoder.ClaimExecution (logOf p seen) c a i schedule digests address info ∧
    e.address = unpack address ∧ e.info = unpack info ∧
    bound.length ≤ 3 ∧ (∀ b ∈ bound, b ∈ allowed) ∧
    bound.Pairwise (fun a b => a.toList < b.toList) ∧
    J0.Absorb (logOf p seen) J0.zero
      ((80 :: ofNat bound.length :: List.replicate 6 0) :: bound.map unpack) e.axiomSet ∧
    List.Forall₂ (Encoder.PermissionOpening (logOf p seen)) c.allowed allowed

theorem statementOpening_of_encoded {key : OracleCircuit} {p : Equiv.Perm Block}
    {seen : Finset Block} {c : Claim} {core : J0.Digest}
    (encoded : EncodedCore (systemFor key) p seen c core) :
    ∃ e, K.Entry.Opens (logOf p seen) core e ∧ StatementOpening p seen c e := by
  obtain ⟨a, i, schedule, digests, address, info, ax, allowed, bound, execution,
    length, mem, order, axset, hash, perms⟩ := encoded.claim_execution rfl
  obtain ⟨_, _, permissions, le⟩ := perms
  exact ⟨⟨unpack address, unpack info, unpack ax⟩, hash, a, i, schedule, digests, address,
    info, allowed, bound, execution, rfl, rfl, length, mem, order, axset,
    Encoder.permissions_logged permissions le⟩

theorem StatementOpening.headers {p : Equiv.Perm Block} {seen : Finset Block}
    {c : Claim} {e : K.Entry} (h : StatementOpening p seen c e) :
    ∃ name type : J0.Digest,
      J0.Absorb (logOf p seen) J0.zero
        [(Encoder.theoremHeader 50 c.target.levelParams.length).toList, name, type] e.address ∧
      J0.Absorb (logOf p seen) J0.zero
        [(Encoder.theoremHeader 66 c.target.levelParams.length).toList, type] e.info := by
  obtain ⟨_, _, _, _, _, _, _, _, run, address, info, _⟩ := h
  obtain ⟨_, _, _, _, n, t, _, _, _, _, _, _, _, _, addr, iface⟩ := run.theorem_preimages
  rw [address, info]
  exact ⟨unpack n, unpack t, addr, iface⟩

/-- The selected row belongs to the decoded AIR and issued the consumer's
exact entry. All imported cores have smaller derivations in the same log. -/
def TargetRow (key : OracleCircuit) (q : Nat) (c : Claim) : Prop :=
  ∃ (pub : Public) (p : Equiv.Perm Block) (seen : Finset Block)
    (w : Witness) (imports exports : Digest) (events : List Event) (trace : Trace)
    (route : Route) (air : Air) (r : Frame) (out : List Event) (bus : Nat)
    (occurrence : F) (core : J0.Digest),
    seen.card ≤ q ∧ Prepared K.setupParams pub p seen ∧ ¬J0.Bad (logOf p seen) ∧
    K.CheckedBatch key (pub.setup.params .K) p seen w imports exports events trace ∧
    (∀ i ∈ K.importRowIndices trace,
      Derived key (pub.setup.params .K) p seen (K.importRowCore trace i)) ∧
    air ∈ key.circuit.airs ∧
    ProviderRow route air (pub.setup.params .K) r out events bus occurrence core ∧
    StatementOpening p seen c (route.entry (pub.setup.params .K) r) ∧
    route.air ∈ [201, 202, 203, 204, 212, 213, 214, 242]

theorem targetRow_of_kernelEvidence {key : OracleCircuit} {q : Nat} {c : Claim}
    (check : K.KeyChecks key) (inventory : K.ExportCore.checkInventory key = true)
    (evidence : KernelEvidence (systemFor key) q c) : TargetRow key q c := by
  obtain ⟨pub, p, seen, core, charge, prepared, good, encoded, derived⟩ := evidence
  obtain ⟨e, opening, statement⟩ := statementOpening_of_encoded encoded
  obtain ⟨_, _, run, le⟩ := prepared.kernelRun
  obtain ⟨arena, replay⟩ := K.ExportCore.setupReplay_of_mem_support run le
  have setup := K.ExportCore.SetupLogged.of_replay K.ExportCore.layout_checked replay
  change Derived key (pub.setup.params .K) p seen core at derived
  cases derived with
  | @batch w imports exports cores _ req rows pv fold prior opened =>
    obtain ⟨events, trace, batch⟩ := K.checkedBatch_of_rows check req rows pv
    have logged := K.ExportCore.coreRequestsLogged_of_checked check.decoded inventory rows
      req batch.evaluation setup
    have request := batch.export_request check good prepared.exportsLogged logged opened
    have boundary : ∀ ev ∈ w.providers.map (providerEvent p key), ev.1.1 = 2 := by
      intro ev he
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      exact check.compressBus
    have selected : ∃ (bus : Nat) (index : F), (bus = 45 ∨ bus = 120) ∧
        ((bus, index :: core), (1 : F)) ∈ events := by
      rcases request with ⟨i, h⟩ | ⟨i, h⟩
      · exact ⟨45, i, .inl rfl, h⟩
      · exact ⟨120, i, .inr rfl, h⟩
    obtain ⟨bus, index, kind, sent⟩ := selected
    obtain ⟨route, air, r, out, member, provider⟩ := K.ExportCore.provider_of_request
      check.decoded inventory batch.evaluation batch.balance boundary kind sent
    have eq := K.Entry.unique good opening (provider.core_hash setup batch.logged)
    rw [eq] at statement
    obtain ⟨_, _, _, info⟩ := statement.headers
    have dynamic := K.ExportCore.theorem_route replay good provider.listed info
    refine ⟨pub, p, seen, w, imports, exports, events, trace, route, air, r, out,
      bus, index, core, charge, prepared, good, batch, ?_, member, provider, statement, dynamic⟩
    intro i hi
    apply prior
    rw [(batch.enumeration.exact_cores good).mp fold]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩

theorem targetRow_bound {key : OracleCircuit}
    (check : K.KeyChecks key) (inventory : K.ExportCore.checkInventory key = true)
    (a : Prover) (b : Budget) :
    letI : MeasurableSpace (Option Claim) := ⊤
    𝒟[game (systemFor key) a b] {result | ∃ c, result = some c ∧ ¬TargetRow key b.pairs c} ≤
      errorBound b.pairs := by
  exact game_bound a b fun _ _ _ run cap good => targetRow_of_kernelEvidence check inventory
    (kernelEvidence_of_experiment (kernel_shapes_of_decode check.candidate) run cap good)

end VLean.EndToEnd
