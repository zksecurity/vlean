import Proof.K.History.Stage.Admissions
import Proof.EndToEnd.Readback.Recursors.Unprotected

/-! The two ordinary kinds of package require only their identities at
protected names. The staged judgments follow from the rows and history. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Core.Admission

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} (b : Batch key params log)
  (ids : Assignment)

structure PackagePolicy (ids : Assignment) : Prop where
  staged : ∀ {ds Γ limit n}, b.Prefix ids ds Γ limit n → ∀ {i r es},
    Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group i r →
    Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es →
    (cell r.cur 90).val ≤ n →
    (∀ e ∈ (b.familyBlock ids r es).entries, Fresh Γ e.constant.index) →
    Authentic ds (b.familyBlock ids r es)
  direct : ∀ {ds Γ limit n}, b.Prefix ids ds Γ limit n → ∀ s : Direct.Decoded b ids,
    s.last.val ≤ n → (∀ e ∈ s.block.entries, Fresh Γ e.constant.index) → Authentic ds s.block
  nested : ∀ {ds Γ limit n}, b.Prefix ids ds Γ limit n → ∀ {j r H},
    Nested.Header.Row key params b.w.publicValues b.w.traces b.events Nested.Header.hdr j r →
    Nested.Header.Recovers key params b.w.publicValues b.w.traces b.events r H →
    Nested.Publication.Certified b.events r → (cell r.cur 167).val ≤ n →
    (∀ c ∈ (b.nestedBlock ids H r).constants, Fresh Γ c.index) →
    ∃ roots, b.GroupsAt ids ds Γ roots

theorem inputs_of_policy (layout : Layout key) (setup : Setup params log) (checks : PackageChecks key)
    (providers : Stage.SealTypes.checkInventory key = true)
    (retain : Retains key params ids log) (named : EndToEnd.Pins.Named params ids)
    (backed : Backing key params log b.events) (policy : b.PackagePolicy ids) :
    b.PackageInputs ids where
  staged := by
    intro ds Γ limit n front i r es row sealed finish fresh
    exact b.staged_facts layout setup checks retain named backed providers front row sealed finish fresh
      (policy.staged front row sealed finish fresh)
  direct := by
    intro ds Γ limit n front x _ s _ finish fresh
    exact b.direct_facts layout setup checks retain named backed front s finish fresh
      (policy.direct front s finish fresh)
  nested := by
    intro ds Γ limit n front j r H row base cert finish fresh
    exact ⟨policy.nested front row base cert finish fresh, fresh,
      b.nested_unprotected ids layout setup row base checks named⟩

end VLean.K.History.Batch
