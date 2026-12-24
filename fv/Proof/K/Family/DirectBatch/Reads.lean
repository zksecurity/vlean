import Proof.K.Family.DirectBatch.Annotations
import Proof.K.Family.Fields
import Proof.K.History.NestedReader

/-! The lookups of a constructor field in one batch of a history. The three
buses that `Constructors.FieldReads` leaves open are answered by the rules of
the telescope and field files, read by the batch's own decoder. -/

set_option autoImplicit false
namespace VLean.K.Family.DirectBatch
open Swirl Core Core.Families Core.Admission

/-- The checks of the exported key that a direct block needs beside `Layout`. -/
structure Checks (key : OracleCircuit) : Prop where
  constructors : Constructors.Checks key
  telescopes : Tele.checkInventory key = true
  fields : Fields.checkInventory key = true
  identities : History.Batch.IdentityChecks key

theorem Checks.tele {key : OracleCircuit} (checks : Checks key) : Tele.Checks key :=
  .of_judgments checks.constructors.judgments checks.telescopes

theorem Checks.comparisons {key : OracleCircuit} (checks : Checks key) : Fields.Checks key :=
  .of_inventory checks.constructors.judgments checks.fields checks.constructors.predicates

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  (b : History.Batch key params log) (ids : History.Assignment)

/-- The annotation wrappers of the batch are removed by the committed addresses. -/
theorem known_everywhere (setup : History.Setup params log) (s : Nat) :
    Tele.Known params b.w.traces b.events (b.localReader ids) (pinned params ids.slot) s := by
  rintro id rest _ rfl
  exact pinned_address setup _

/-- Every constant is known, so the premise of the annotation rows holds. -/
theorem kept_all {keep : Nat → Prop} (all : ∀ s, keep s) (e : VLean.Expr) :
    CoreSoundness.Locality.Kept keep e := by
  induction e <;> simp_all [CoreSoundness.Locality.Kept]

/-- **The field lookups of a batch.** Membership tests compare slots, the
comparisons of earlier batches are the premise `imports`, and the annotations
are those of the committed addresses. -/
theorem fieldReads (layout : History.Layout key) (setup : History.Setup params log) (checks : Checks key)
    (families : b.FamilyIds) (imports : Fields.ImportedLeq params b.w.traces b.events) :
    Constructors.FieldReads b.w.traces b.events (b.localReader ids) (pinned params ids.slot) := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := checks.constructors.judgments
  have support := Tele.Support.of_batch checks.tele b.evaluated (b.store ids layout setup).agrees
    (Nested.View.annotationNegatives_of_replay replay)
    (b.slotTests layout setup checks.identities families ids)
  exact {
    occurs := support.absent
    leq := Fields.leq_of_request b.evaluated checks.comparisons.comparisons
      (Fields.levelReads_of_batch b.evaluated inv.levels inv.arrays inv.get inv.norm inv.levelMax) imports
    strips := support.strips (kept_all (known_everywhere b ids setup) _) }

end VLean.K.Family.DirectBatch
