import Proof.K.History.Reuse.Declared
import Proof.K.Slot.CtorPositions
import Proof.K.History.Prior

/-! Admission from a nested export, at the rank of the request. The
request can be for any member, constructor or recursor of the block. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions Core.Admission Core.Families Core.Families.Nested
open Nested Nested.Formation

variable {key : OracleCircuit} {params : Array F} {log : Log} {b : Batch key params log}
  {ds : List Declaration} {Γ : Context} {limit n j : Nat} {r : Frame}
  {H : Header.Tables} {T : HeaderRest.Tables}

structure NestedChecks (key : OracleCircuit) : Prop where
  identity : IdentityChecks key
  publication : Publication.checkInventory key = true
  certificate : CertificateChecks key
  members : MemberChecks key
  arities : Slot.checkImportArities key = true
  positions : Slot.CtorPositions.checkInventory key = true
  ranks : Family.DataRank.checkInventory key = true

/-- The selected header is no later than its use, including a use
solely as an export. -/
theorem Package.nested_before (x : Package b) (checks : NestedChecks key)
    (air : x.route.air = 242) (need : x.Needed n)
    (cert : Publication.Certified b.events r)
    (same : cell x.frame.cur (Publication.rankOf x.route) = cell r.cur 167) :
    (cell r.cur 80).val < (cell r.cur 167).val ∧
    (cell r.cur 167).val < 2 ^ 28 ∧ (cell r.cur 167).val ≤ n := by
  obtain ⟨_, bound, cases⟩ := Spans.unit_semantics b.evaluated checks.members.spans cert.span
  refine ⟨cases.resolve_left (by simp) |>.2, bound, ?_⟩
  cases need with
  | source _ source =>
    have rank := Publication.source_rank checks.publication source air
    rw [same] at rank
    exact (congrArg Fin.val (List.cons.inj rank).1.symm).le
  | exported => exact bound.le

variable (b) (ids : Assignment)

/-- The history conditions still needed when the block has not already
been installed. No declaration selection or typing premise of the
certificate is assumed. -/
structure NestedFacts (ids : Assignment) (ds : List Declaration) (Γ : Context)
    (r : Frame) (H : Header.Tables) : Prop where
  groups : ∃ roots, b.GroupsAt ids ds Γ roots
  fresh : ∀ c ∈ (b.nestedBlock ids H r).constants, Fresh Γ c.index
  unprotected : ∀ c ∈ (b.nestedBlock ids H r).constants, c.name ∉ Reserved.protectedNames

structure NestedInputs (ids : Assignment) (ds : List Declaration) (Γ : Context)
    (r : Frame) (H : Header.Tables) : Prop extends NestedFacts b ids ds Γ r H where
  keep : let p := b.nestedBlock ids H r
    ids.keep (.nested p :: ds) (p.published Γ (Reserved.roles (canonical ds)))
  constructors : b.EarlierConstructors ids Γ (cell r.cur 80)
  names : RecursorFields (b.nestedBlock ids H r)

theorem nested_package (layout : Layout key) (setup : Setup params log) (checks : NestedChecks key)
    (named : EndToEnd.Pins.Named params ids) (families : b.FamilyIds)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (shared : b.Conditions ids) (before : b.Earlier ids ds limit) (past : b.Covered ids ds n) (le : n ≤ limit)
    (x : Package b) (air : x.route.air = 242) (need : x.Needed n)
    (install : ∀ {j r H},
      Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r →
      Header.Recovers key params b.w.publicValues b.w.traces b.events r H →
      Publication.Certified b.events r → (cell r.cur 167).val ≤ n →
      Reuse.Covered ds (.nested (b.nestedBlock ids H r)) ∨ b.NestedInputs ids ds Γ r H) :
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ x.Seen ids later := by
  obtain ⟨j, r, H, T, row, base, tables, cert, same, declared⟩ :=
    b.nested_publication ids layout setup checks.certificate.formation checks.publication
      x.member x.active air x.read
  obtain ⟨first, bound, last⟩ := x.nested_before checks air need cert same
  rcases install row base cert last with old | inputs
  · exact ⟨ds, Γ, List.suffix_refl _, ok, old (declared (List.mem_singleton_self _))⟩
  obtain ⟨_, records⟩ := shared.pending ok imports
  obtain ⟨_, positions⟩ := b.ctor_positions ids layout setup checks.positions
  obtain ⟨_, groups⟩ := inputs.groups
  have starts := first.le.trans last
  have blocks : b.Blocks ids Γ (cell r.cur 80).val := past.blocks checks.members ok cert.span starts
  have indices := b.nested_indices_nodup ids layout setup checks.publication row base
    (b.local_addresses ids) ids.name (fun _ => false)
  have labels : Labeling Γ (b.nestedBlock ids H r) :=
    ⟨indices, fun c mem => ⟨(public_history ok.reaches).1 _, inputs.fresh c mem⟩,
      public_names ids.labels indices, inputs.names.originalNames, inputs.names.auxNames⟩
  have inv := checks.certificate.formation
  have setting := Typing.setting_of_batch inv.members.judgment inv.members.typing
    b.evaluated (b.store ids layout setup)
  have scope := scope_of_header inv setting row base ids.name (fun _ => false) labels
  have rep := HeaderRest.witness_represents (b.localReader ids) b.w.traces r H T
    (b.nestedBlock ids H r) (fun _ => default)
  have header := HeaderRest.base_check inv.tables.header
  have data := Header.publicBlock_represents ids.name (fun _ => false) setting.store header
    inv.tables.get setting.readLevels row base rep.gtys
  have positive := sourceRanks_of_span layout checks.members inv.members.typing.view cert.span
    scope (Header.blockTables b.evaluated header row base data)
  obtain ⟨src, prior⟩ := b.nested_prior (block := cell r.cur 56) (first := cell r.cur 80)
    layout setup checks.certificate checks.arities named ok imports
    (earlier_at_start before (starts.trans le)) (past.before (first.trans bound) starts) blocks
    records.toMetadata positions groups checks.ranks (b.local_injective ids layout setup checks.identity families)
    positive inputs.constructors
  have step := b.nested_admitted_of_labeling ids layout setup checks.publication checks.certificate
    checks.identity families ok row base tables cert.certificate labels inputs.unprotected
    (prior _ _) inputs.keep
  exact ⟨_, _, List.suffix_cons _ _, step, declared List.mem_cons_self⟩

end VLean.K.History.Batch
