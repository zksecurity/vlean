import Proof.K.Nested.Formation.Distinct
import Proof.K.History.NestedReader

/-! The distinct indices and the package addresses in an admission history.

The local reader of a batch composes the shared assignment with the addresses
of the slots. The nested reader differs from it only at numbers without a slot
record, so both readers satisfy the premise of `Formation.Distinct`. The proofs
do not use `Batch.FamilyIds`. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl Expressions
open Nested Nested.Formation
open Nested.Header (Row hdr Recovers)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} (b : Batch key params log) (ids : Assignment)
  {r : Frame} {j : Nat} {H : Header.Tables}

theorem local_addresses : ReadsAddresses b.events b.w.traces (b.localReader ids) ids.slot :=
  ReadsAddresses.of_eq rfl

theorem nested_addresses : ReadsAddresses b.events b.w.traces (b.nestedReader ids) ids.slot :=
  fun sent => b.nested_slot ids sent

section Header
variable (layout : Layout key) (setup : Setup params log) (checked : Publication.checkInventory key = true)
  (row : Row key params b.w.publicValues b.w.traces b.events hdr j r)
  (base : Recovers key params b.w.publicValues b.w.traces b.events r H)
  {d : Decoders} (reads : ReadsAddresses b.events b.w.traces d ids.slot)
  (labels : Nat → ConLeche.Name) (isK : Nat → Bool)
include layout setup checked row base reads

/-- The indices of the constants of a nested block of this batch are distinct. -/
theorem nested_indices_nodup : ((H.publicBlock d b.w.traces r labels isK).constants.map (·.index)).Nodup := by
  obtain ⟨_, replay⟩ := setup.replay
  exact indices_nodup_of_reads b.evaluated checked layout.judgments.arrays layout.judgments.get b.logged replay
    row base setup.good ids.distinct reads labels isK

/-- The constants of a nested block of this batch have package addresses of
their roles. -/
theorem nested_bound : Point.BoundDeclaration log (Judgment.references log ids.slot)
    (.nested (H.publicBlock d b.w.traces r labels isK)) := by
  obtain ⟨_, replay⟩ := setup.replay
  exact bound_of_header b.evaluated checked layout.judgments.arrays layout.judgments.get b.logged replay
    row base reads labels isK

/-- The recorded history with a nested block of this batch. -/
theorem nested_recorded {ds : List Core.Admission.Declaration}
    (prior : Point.Recorded log (Judgment.references log ids.slot) ids.name ds)
    (named : ∀ c ∈ (H.publicBlock d b.w.traces r labels isK).constants, ids.name c.index = c.name) :
    Point.Recorded log (Judgment.references log ids.slot) ids.name
      (.nested (H.publicBlock d b.w.traces r labels isK) :: ds) := by
  obtain ⟨_, replay⟩ := setup.replay
  exact recorded_of_header b.evaluated checked layout.judgments.arrays layout.judgments.get b.logged replay
    row base reads prior named

end Header

#print axioms nested_indices_nodup
#print axioms nested_bound
#print axioms nested_recorded

end VLean.K.History.Batch
