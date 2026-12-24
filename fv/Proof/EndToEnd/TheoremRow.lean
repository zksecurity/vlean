import Proof.EndToEnd.Target
import Proof.K.BlockExport
import Proof.K.Point.Ranked
import Proof.K.Expressions.Closure

/-! Follow the consumer opening to the live theorem row. The key checks
are static. No hypothesis about the meaning of a typing judgment occurs
in the probability bound. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl
open J0.Encoding (logOf unpack)
open K.ExportCore (ProviderRow Route)
attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress

structure AdmissionKey (key : OracleCircuit) : Prop extends K.KeyChecks key where
  core : K.ExportCore.checkInventory key = true
  grouped : K.ExportCore.checkBlockAddresses key = true
  point : K.Point.checkInventory key = true
  stores : K.Stores.checkInventory key = true
  expressions : K.Expressions.checkInventory key = true
  slots : K.Slot.checkInventory key = true
  judgments : K.JudgmentRouting.checkInventory key = true
  rangeTables : K.Range.providersMatch key = true
  rangeRouting : K.Range.routingMatches key = true
  parent : K.Ranks.checkAdmissionInventory key = true
  children : K.Ranks.checkProviderInventory key = true

/-- The actual name and type columns are outputs of earlier consumer
steps. Retain the indices so the term decoder can follow their references. -/
def TargetColumns (log : J0.Log) (c : Claim) (e : K.Entry) (r : Frame) : Prop :=
  cell r.cur 32 = ofNat c.target.levelParams.length ∧
  ∃ (a i n t : Encoder.Ref) (schedule : Encoder.Schedule) (digests : Array Digest)
    (address info name type : Digest) (ns ts : Encoder.Preimage),
    Encoder.ClaimExecution log c a i schedule digests address info ∧
    e.address = unpack address ∧ e.info = unpack info ∧
    n < a ∧ t < a ∧
    schedule.reversed.reverse[n]? = some ns ∧ schedule.reversed.reverse[t]? = some ts ∧
    digests[n]? = some name ∧ digests[t]? = some type ∧
    K.Point.digest r 38 = unpack name ∧ K.Point.digest r 113 = unpack type

theorem StatementOpening.admission {key : OracleCircuit} {p : Equiv.Perm Block}
    {seen : Finset Block} {c : Claim} {route : Route} {air : Air}
    {params : Array F} {r : Frame} {out events : List Event} {bus : Nat}
    {index : F} {core : J0.Digest} {arena : Nat → Digest}
    (statement : StatementOpening p seen c (route.entry params r))
    (keyOk : AdmissionKey key) (member : air ∈ key.circuit.airs)
    (provider : ProviderRow route air params r out events bus index core)
    (dynamic : route.air ∈ [201, 202, 203, 204, 212, 213, 214, 242])
    (replay : K.ExportCore.SetupReplay arena params (logOf p seen))
    (logged : K.UnitCompressLogged (logOf p seen) events)
    (good : ¬J0.Bad (logOf p seen)) :
    route.air = 203 ∧ TargetColumns (logOf p seen) c (route.entry params r) r ∧
      K.Point.TheoremAdmissionRequests r events := by
  obtain ⟨a, i, schedule, digests, address, info, _, _, run, addr, iface, _⟩ := statement
  obtain ⟨n, t, ns, ts, name, type, hn, ht, nsAt, tsAt, _, _, nameAt, typeAt, addrOpen,
    infoOpen⟩ := run.theorem_preimages
  have point : route.air ∈ [201, 202, 203, 204] := by
    change route.air ∈ [201, 202, 203, 204] ++ [212, 213, 214, 242] at dynamic
    exact (List.mem_append.mp dynamic).resolve_right fun grouped =>
      provider.block_address_ne_theorem keyOk.grouped member grouped replay logged good run addr
  rw [← iface] at infoOpen
  obtain ⟨at203, arity, typeEq, rowAddr⟩ :=
    provider.theorem_of_info keyOk.point member point logged good infoOpen
  rw [addr] at rowAddr
  have chain := J0.Chain.unique good (rowAddr.chain .start) (addrOpen.chain .start)
  have nameEq := congrArg (fun xs : List J0.Digest => xs[1]?) chain
  simp at nameEq
  exact ⟨at203, ⟨arity, a, i, n, t, schedule, digests, address, info, name, type, ns, ts,
    run, addr, iface, hn, ht, nsAt, tsAt, nameAt, typeAt, nameEq, typeEq⟩,
    provider.active.theorem_admission_requests keyOk.point member at203⟩

/-- The premises for the deterministic theorem-admission proof, in one
batch following one schedule that supplies all its imported entries. -/
def TheoremRow (key : OracleCircuit) (q : Nat) (c : Claim) : Prop :=
  ∃ (pub : Public) (p : Equiv.Perm Block) (seen : Finset Block)
    (w : Witness) (imports exports : Digest) (events : List Event) (trace : Trace)
    (route : Route) (air : Air) (r : Frame) (out : List Event) (bus : Nat)
    (occurrence : F) (core : J0.Digest),
    seen.card ≤ q ∧ Prepared K.setupParams pub p seen ∧ ¬J0.Bad (logOf p seen) ∧
    K.CheckedBatch key (pub.setup.params .K) p seen w imports exports events trace ∧
    (∃ prior, K.Schedule key (pub.setup.params .K) p seen prior ∧ core ∉ prior ∧
      ∀ i ∈ K.importRowIndices trace, K.importRowCore trace i ∈ prior) ∧
    air ∈ key.circuit.airs ∧
    ProviderRow route air (pub.setup.params .K) r out events bus occurrence core ∧
    StatementOpening p seen c (route.entry (pub.setup.params .K) r) ∧
    route.air = 203 ∧
    TargetColumns (logOf p seen) c (route.entry (pub.setup.params .K) r) r ∧
    K.Point.TheoremAdmissionRequests r events ∧
    K.Point.TheoremAdmissionProviders key (pub.setup.params .K) w.publicValues w.traces r events ∧
    K.Ranks.TheoremAdmissionRankDescent r ∧
    K.Point.TheoremAdmissionStoreRows r w.traces ∧
    ∀ d : K.Expressions.Decoders, d.Agrees w.traces events →
      Core.Families.Closed (cell r.cur 32).val (K.Expressions.readExpr d w.traces (cell r.cur 33)) ∧
      Core.Families.Closed (cell r.cur 32).val (K.Expressions.readExpr d w.traces (cell r.cur 34))

theorem theoremRow_of_kernelEvidence {key : OracleCircuit} {q : Nat} {c : Claim}
    (check : AdmissionKey key) (evidence : KernelEvidence (systemFor key) q c) :
    TheoremRow key q c := by
  obtain ⟨pub, p, seen, w, imports, exports, events, trace, route, air, r, out, bus,
    index, core, charge, prepared, good, batch, prior, member, provider, statement, dynamic⟩ :=
    targetRow_of_kernelEvidence check.toKeyChecks check.core evidence
  obtain ⟨_, _, run, le⟩ := prepared.kernelRun
  obtain ⟨_, replay⟩ := K.ExportCore.setupReplay_of_mem_support run le
  obtain ⟨air203, columns, requests⟩ :=
    statement.admission check member provider dynamic replay batch.logged good
  have external : ∀ e ∈ w.providers.map (providerEvent p key), e.1.1 = 2 := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact check.compressBus
  have children := requests.judgment_providers check.decoded check.judgments batch.evaluation
    batch.balance external
  have bounds := K.Range.lookupBounds_of_checked check.decoded check.rangeTables
    check.rangeRouting batch.rows batch.requests batch.evaluation
  have descent := provider.active.theorem_admission_rank_descent check.point check.parent
    check.children member air203 bounds children.matched
  exact ⟨pub, p, seen, w, imports, exports, events, trace, route, air, r, out, bus,
    index, core, charge, prepared, good, batch, prior, member, provider, statement,
    air203, columns, requests, children, descent.2,
    requests.store_rows check.decoded check.stores batch.evaluation batch.balance external,
    fun _ agrees => requests.closed (batch.expressionBatch check.toKeyChecks check.stores)
      check.slots check.expressions agrees⟩

theorem theoremRow_bound {key : OracleCircuit} (check : AdmissionKey key)
    (a : Prover) (b : Budget) :
    letI : MeasurableSpace (Option Claim) := ⊤
    𝒟[game (systemFor key) a b] {result | ∃ c, result = some c ∧ ¬TheoremRow key b.pairs c} ≤
      errorBound b.pairs := by
  exact game_bound a b fun _ _ _ run cap good => theoremRow_of_kernelEvidence check
    (kernelEvidence_of_experiment (kernel_shapes_of_decode check.candidate) run cap good)

end VLean.EndToEnd
