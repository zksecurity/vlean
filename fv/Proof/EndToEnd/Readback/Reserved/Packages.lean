import Proof.EndToEnd.Readback.Reserved.Catalog.Policy
import Proof.K.History.Stage.Provisional
import Proof.K.History.Stage.Policy
import Proof.K.History.Groups

/-! Authenticate ordinary families at the cut where they are first admitted.
First read their setup records with the assigned names. The resulting
family step supplies the reference bounds needed to use precisely the names
recognized by the preceding history. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl K K.History Core.Admission Core.Families
open K.History.Batch (PackageChecks Backing)

variable {key : OracleCircuit} {params : Array F} {arena : Nat → Vector F 8} {log : J0.Log}
  {ids : Assignment} {ds : List Declaration} {Γ : Context}
  (replay : ExportCore.SetupReplay arena params log) (layout : Layout key)
  (setup : K.History.Setup params log) (checks : PackageChecks key)
  (extended : Extended arena log ids) (named : Pins.Named params ids)
  (retain : Retains key params ids log)

include replay layout setup checks extended named retain in
theorem authentic_of_rows {b : K.History.Batch key params log} {B : Core.Families.Block}
    (old : Admitted ids log ds Γ) (rows : b.OrdinaryRows ids B)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (provisional : (∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (AllNamed ids) B = true) →
      FamilyStep (Reserved.roles (AllNamed ids)) (Reserved.annotations (canonical ds)) Γ B
        (published (Reserved.roles (AllNamed ids)) Γ B)) :
    K.History.Batch.Authentic ds B := by
  have check := authentic_of_placed replay layout setup checks named
    (fun _ root => described_of_setup replay setup.good extended.1.basic root) rows.2.2.2 labels
  have step := provisional check
  have covered : Catalog.Covered ds := Catalog.covered_of_setup replay layout setup checks extended retain old
  exact fun e mem locked => covered.family old step labels (check e mem locked)

/-- Only compare the source lookups when entering a fresh nested block. -/
def SourceAgreement (b : K.History.Batch key params log) (ids : Assignment) : Prop :=
  ∀ {ds Γ limit n}, b.Prefix ids ds Γ limit n → ∀ {j r H},
    K.Nested.Header.Row key params b.w.publicValues b.w.traces b.events K.Nested.Header.hdr j r →
    K.Nested.Header.Recovers key params b.w.publicValues b.w.traces b.events r H →
    K.Nested.Publication.Certified b.events r → (cell r.cur 167).val ≤ n →
    (∀ c ∈ (b.nestedBlock ids H r).constants, Fresh Γ c.index) →
    Groups.Consistent b ids Γ

include replay layout setup checks extended named retain in
theorem package_policy (linked : Recursors.Linked log ids)
    (providers : Stage.SealTypes.checkInventory key = true)
    (prefixes : K.Nested.Formation.SourceGroup.checkInventory key = true)
    (b : K.History.Batch key params log) (backed : Backing key params log b.events)
    (agree : SourceAgreement b ids) : b.PackagePolicy ids where
  staged := by
    intro ds Γ limit n front i r es row sealed finish fresh
    exact authentic_of_rows replay layout setup checks extended named retain front.valid
      (b.staged_rows ids layout setup checks row sealed) (b.family_labels ids)
      (b.staged_provisional layout setup checks retain named backed linked providers front row
        sealed finish fresh)
  direct := by
    intro ds Γ limit n front s finish fresh
    exact authentic_of_rows replay layout setup checks extended named retain front.valid
      (b.direct_rows ids layout setup checks s) s.labels
      (b.direct_provisional layout setup checks retain named backed linked front s finish fresh)
  nested := by
    intro ds Γ limit n front j r H row base cert finish fresh
    exact Groups.groups_of_consistent layout setup checks.nested.certificate.formation.members.typing.view
      prefixes checks.interfaces checks.nested.arities front.valid (front.valid.evidence retain)
      (agree front row base cert finish fresh)

end VLean.EndToEnd.ReservedNames
