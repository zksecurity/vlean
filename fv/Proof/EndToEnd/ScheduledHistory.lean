import Proof.EndToEnd.History
import Proof.EndToEnd.Readback.Reserved.Packages

/-! The declaration history of the consumer's theorem. Slot numbers and
names are chosen once per replay. Every admissible prefix therefore sees
the same ordinary records and the same recursor names. -/
set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl Core.Admission K.History ReservedNames
open J0.Encoding (logOf)
attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress

structure AdmissionChecks (key : OracleCircuit) : Prop where
  layout : Layout key
  packages : Batch.PackageChecks key
  providers : Stage.SealTypes.checkInventory key = true
  prefixes : K.Nested.Formation.SourceGroup.checkInventory key = true

variable {key : OracleCircuit} {params : Array F} {arena : Nat → Vector F 8} {log : J0.Log}
  {ids : Assignment} {p : Equiv.Perm Block} {seen : Finset Block} {c : Claim} {e : K.Entry}
  {core : J0.Digest} {earlier : List J0.Digest}

def SourceLookups (key : OracleCircuit) (params : Array F) (log : J0.Log) (ids : Assignment) : Prop :=
  ∀ b : Batch key params log, Batch.Backing key params log b.events → SourceAgreement b ids

theorem rules_of_setup (checks : AdmissionChecks key) (setup : K.History.Setup params log)
    (replay : K.ExportCore.SetupReplay arena params log) (extended : Extended arena log ids)
    (named : Pins.Named params ids) (linked : Recursors.Linked log ids)
    (retain : Retains key params ids log) (lookups : SourceLookups key params log ids) :
    HistoryRules key params log ids where
  retain := retain
  packages := checks.packages
  providers := checks.providers
  named := named
  linked := linked
  batches b backed :=
    ⟨Catalog.point_policy replay checks.layout setup checks.packages extended named retain b backed,
      package_policy replay checks.layout setup checks.packages extended named retain linked
        checks.providers checks.prefixes b backed (lookups b backed)⟩

theorem admission_of_schedule (checks : AdmissionChecks key) (setup : K.History.Setup params (logOf p seen))
    (order : K.Schedule key params p seen (core :: earlier))
    (opening : K.Entry.Opens (logOf p seen) core e)
    (statement : StatementOpening p seen c e)
    (lookups : ∀ ids : Assignment, ids.slot = Encoder.addressSlot →
      SourceLookups key params (logOf p seen) ids) :
    ∃ ids ds Γ, ids.slot = Encoder.addressSlot ∧ (∀ i, ids.name i ≠ ConLeche.sorryAxName) ∧
      PermissionNames (logOf p seen) ids ∧
      (∃ arena, K.ExportCore.SetupReplay arena params (logOf p seen) ∧ Extended arena (logOf p seen) ids) ∧
      HistoryRules key params (logOf p seen) ids ∧
      K.History.Admitted ids (logOf p seen) ds Γ ∧ ¬Fresh Γ (ids.slot e.address) ∧
      ∀ d ∈ core :: earlier, K.History.Serves ids (logOf p seen) ds d := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨ids, slots, retain, named, linked, extended, allowed, free⟩ := assignment_with_permissions key setup replay
  have rules := rules_of_setup checks setup replay extended named linked retain (lookups ids slots)
  obtain ⟨ds, Γ, history, target, serves⟩ :=
    published_of_schedule checks.layout setup order opening statement rules
  exact ⟨ids, ds, Γ, slots, free, allowed, ⟨_, replay, extended⟩, rules, history, target, serves⟩

end VLean.EndToEnd
