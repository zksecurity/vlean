import Proof.K.ExportCore

/-! A single order for the actual kernel batches supplying a collection
of imports. Two paths may share a core. Schedule its producer once and
keep the occurrences in the importing rows, with their original indices. -/

set_option autoImplicit false
namespace VLean.K
open Swirl EndToEnd ExportCore
open J0.Encoding (logOf unpack)

/-- Newest result first. Every edge refers to a strictly older result.
The provider is the one found in the checked events for this export. -/
inductive Schedule (key : OracleCircuit) (params : Array F) (p : Equiv.Perm Block)
    (seen : Finset Block) : List J0.Digest → Prop where
  | empty : Schedule key params p seen []
  | next {prior core w imports exports events trace route air r out bus occurrence}
      (before : Schedule key params p seen prior)
      (fresh : core ∉ prior)
      (batch : CheckedBatch key params p seen w imports exports events trace)
      (earlier : ∀ i ∈ importRowIndices trace, importRowCore trace i ∈ prior)
      (opened : L.ExportUnder (logOf p seen) core (unpack exports))
      (member : air ∈ key.circuit.airs)
      (provider : ProviderRow route air params r out events bus occurrence core) :
      Schedule key params p seen (core :: prior)

variable {key : OracleCircuit} {params : Array F} {p : Equiv.Perm Block}
  {seen : Finset Block} {prior : List J0.Digest} {core : J0.Digest}

theorem Schedule.nodup (order : Schedule key params p seen prior) : prior.Nodup := by
  induction order with
  | empty => exact .nil
  | next _ fresh _ _ _ _ _ ih => exact List.nodup_cons.mpr ⟨fresh, ih⟩

/-- All the results refer to the same log. A repeated import therefore
recovers the very same three fields as the original producer. -/
theorem Schedule.opened (order : Schedule key params p seen prior)
    (setup : SetupLogged params (logOf p seen)) (mem : core ∈ prior) :
    ∃ e, Entry.Opens (logOf p seen) core e := by
  induction order with
  | empty => contradiction
  | next _ _ batch _ _ _ provider ih =>
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact ⟨_, provider.core_hash setup batch.logged⟩
    · exact ih earlier

/-- Forgetting the order recovers the original finite derivation. -/
theorem Schedule.derived (order : Schedule key params p seen prior) (mem : core ∈ prior) :
    Derived key params p seen core := by
  induction order generalizing core with
  | empty => contradiction
  | next _ _ batch earlier opened _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · refine .batch batch.requests batch.rows batch.pv batch.enumeration.fold ?_ opened
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      exact ih (earlier i hi)
    · exact ih old

/-- Drop results produced after the requested one. -/
theorem Schedule.through (order : Schedule key params p seen prior) (mem : core ∈ prior) :
    ∃ previous, Schedule key params p seen (core :: previous) := by
  induction order with
  | empty => contradiction
  | next before fresh batch earlier opened member provider ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨_, .next before fresh batch earlier opened member provider⟩
    · exact ih old

private def Insertable (key : OracleCircuit) (params : Array F) (p : Equiv.Perm Block)
    (seen : Finset Block) (core : J0.Digest) : Prop :=
  ∀ prior, Schedule key params p seen prior →
    ∃ order, Schedule key params p seen order ∧ prior ⊆ order ∧ core ∈ order

private theorem insert_list {cores : List J0.Digest}
    (can : ∀ c ∈ cores, Insertable key params p seen c)
    (before : Schedule key params p seen prior) :
    ∃ order, Schedule key params p seen order ∧ prior ⊆ order ∧ cores ⊆ order := by
  induction cores generalizing prior with
  | nil => exact ⟨prior, before, List.Subset.refl _, List.nil_subset _⟩
  | cons c cs ih =>
    obtain ⟨one, first, keep, mem⟩ := can c List.mem_cons_self prior before
    obtain ⟨order, done, included, rest⟩ :=
      ih (fun x hx => can x (List.mem_cons_of_mem _ hx)) first
    refine ⟨order, done, (fun _ h => included (keep h)), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · exact included mem
    · exact rest later

private theorem insert_derived (check : KeyChecks key)
    (inventory : checkInventory key = true)
    (good : ¬J0.Bad (logOf p seen))
    (setup : SetupLogged params (logOf p seen))
    (seeds : Exports.SetupLogged params (logOf p seen))
    (source : Derived key params p seen core) :
    Insertable key params p seen core := by
  refine derived_induction check good ?_ source
  intro w imports exports events trace result batch children opened prior before
  have can : ∀ c ∈ importRowCores trace, Insertable key params p seen c := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact children i hi
  obtain ⟨order, done, keep, earlier⟩ := insert_list can before
  by_cases old : result ∈ order
  · exact ⟨order, done, keep, old⟩
  have all : ∀ i ∈ importRowIndices trace, importRowCore trace i ∈ order :=
    fun i hi => earlier (List.mem_map_of_mem hi)
  have cores := coreRequestsLogged_of_checked check.decoded inventory batch.rows
    batch.requests batch.evaluation setup
  have request := batch.export_request check good seeds cores opened
  have boundary : ∀ e ∈ w.providers.map (providerEvent p key), e.1.1 = 2 := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact check.compressBus
  have serve (bus : Nat) (i : F) (kind : bus = 45 ∨ bus = 120)
      (sent : ((bus, i :: result), (1 : F)) ∈ events) :
      Schedule key params p seen (result :: order) := by
    obtain ⟨_, _, _, _, member, provider⟩ := provider_of_request check.decoded inventory
      batch.evaluation batch.balance boundary kind sent
    exact .next done old batch all opened member provider
  refine ⟨result :: order, ?_, (fun _ h => List.mem_cons_of_mem _ (keep h)),
    List.mem_cons_self⟩
  rcases request with ⟨slot, sent⟩ | ⟨index, sent⟩
  · exact serve 45 slot (.inl rfl) sent
  · exact serve 120 index (.inr rfl) sent

/-- Schedule all branches together. An induction over this list can
extend one environment while retaining facts about every earlier entry. -/
theorem schedule_of_derived {cores : List J0.Digest} (check : KeyChecks key)
    (inventory : checkInventory key = true)
    (good : ¬J0.Bad (logOf p seen))
    (setup : SetupLogged params (logOf p seen))
    (seeds : Exports.SetupLogged params (logOf p seen))
    (sources : ∀ c ∈ cores, Derived key params p seen c) :
    ∃ order, Schedule key params p seen order ∧ cores ⊆ order := by
  obtain ⟨order, done, _, mem⟩ := insert_list (cores := cores)
    (fun c h => insert_derived check inventory good setup seeds (sources c h)) .empty
  exact ⟨order, done, mem⟩

theorem derived_iff_scheduled (check : KeyChecks key)
    (inventory : checkInventory key = true)
    (good : ¬J0.Bad (logOf p seen))
    (setup : SetupLogged params (logOf p seen))
    (seeds : Exports.SetupLogged params (logOf p seen)) :
    Derived key params p seen core ↔ ∃ previous, Schedule key params p seen (core :: previous) := by
  constructor
  · intro source
    obtain ⟨_, order, _, mem⟩ := insert_derived check inventory good setup seeds source [] .empty
    exact order.through mem
  · rintro ⟨_, order⟩
    exact order.derived List.mem_cons_self

end VLean.K
