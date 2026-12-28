import Proof.K.Family.Annotations.Pinned
import Proof.K.Family.Location

/-! The annotations of a sealed ordinary block in one batch of an admission
history. The rows give the family rules under the arities of the committed
addresses (`DirectBatch.pinned`), and the admission needs them under those of
the history. The rows of the seal open the address of each entry to a member
of a package, so the change needs neither fresh slots, nor the policy on
protected names, nor a comparison of the slots with the four addresses.

`Annotations.step_of_pinned` and its companions are the same for any block
whose entries have package addresses. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl J0 Core Core.Families Core.Admission
open Family
open EndToEnd.Pins (Named)
open Family.DirectBatch (pinned)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log) (ids : Assignment)
  {r : Frame} {es : List Seal.Entry} {ds : List Declaration} {Γ : Context} {roles : Roles} {m : Member}
  (layout : Layout key) (setup : Setup params log) (named : Named params ids) (ok : Admitted ids log ds Γ)
  (rows : Seal.Rows key params b.w.publicValues b.w.traces b.events r es)
include layout setup named ok rows

/-- The committed addresses and the history give the same annotations at the
typed slots and at the entries of the block. -/
theorem family_annotations :
    Closure.Receives (Annotations.Same (pinned params ids.slot) (Reserved.annotations (canonical ds))) Γ
      (b.familyBlock ids r es) :=
  Annotations.pinned_receives named setup ok (b.family_bound ids layout setup rows)

/-- **One member, not recursive.** -/
theorem family_indexed
    (types : ∀ e ∈ (b.familyBlock ids r es).entries, Families.Closed e.universes e.constant.type)
    (h : IndexedMember roles (pinned params ids.slot) (withColumns Γ (b.familyBlock ids r es) roles)
      (b.familyBlock ids r es) m) :
    IndexedMember roles (Reserved.annotations (canonical ds)) (withColumns Γ (b.familyBlock ids r es) roles)
      (b.familyBlock ids r es) m :=
  Annotations.indexed_of_pinned named setup ok (b.family_bound ids layout setup rows) types h

/-- **One member, recursive.** -/
theorem family_recursive
    (types : ∀ e ∈ (b.familyBlock ids r es).entries, Families.Closed e.universes e.constant.type)
    (h : RecursiveMember roles (pinned params ids.slot) (withColumns Γ (b.familyBlock ids r es) roles)
      (b.familyBlock ids r es) m) :
    RecursiveMember roles (Reserved.annotations (canonical ds)) (withColumns Γ (b.familyBlock ids r es) roles)
      (b.familyBlock ids r es) m :=
  Annotations.recursive_of_pinned named setup ok (b.family_bound ids layout setup rows) types h

/-- **Several members.** The layout does not change. -/
theorem family_mutual {L : MutualLayout}
    (types : ∀ e ∈ (b.familyBlock ids r es).entries, Families.Closed e.universes e.constant.type)
    (h : MutualFamily roles (pinned params ids.slot) (withColumns Γ (b.familyBlock ids r es) roles)
      (b.familyBlock ids r es) L) :
    MutualFamily roles (Reserved.annotations (canonical ds)) (withColumns Γ (b.familyBlock ids r es) roles)
      (b.familyBlock ids r es) L :=
  Annotations.mutual_of_pinned named setup ok (b.family_bound ids layout setup rows) types h

/-- **The family step of a sealed block** under the annotations of the history. -/
theorem family_step {after : Context}
    (h : FamilyStep roles (pinned params ids.slot) Γ (b.familyBlock ids r es) after) :
    FamilyStep roles (Reserved.annotations (canonical ds)) Γ (b.familyBlock ids r es) after :=
  Annotations.step_of_pinned named setup ok (b.family_bound ids layout setup rows) h

end VLean.K.History.Batch

#print axioms VLean.K.Family.Annotations.indexed_congr
#print axioms VLean.K.Family.Annotations.recursive_congr
#print axioms VLean.K.Family.Annotations.mutual_congr
#print axioms VLean.K.Family.Annotations.step_congr
#print axioms VLean.K.Family.Annotations.pinned_package
#print axioms VLean.K.Family.Annotations.pinned_receives
#print axioms VLean.K.Family.Annotations.indexed_of_pinned
#print axioms VLean.K.Family.Annotations.recursive_of_pinned
#print axioms VLean.K.Family.Annotations.mutual_of_pinned
#print axioms VLean.K.Family.Annotations.step_of_pinned
#print axioms VLean.K.History.Batch.family_annotations
#print axioms VLean.K.History.Batch.family_indexed
#print axioms VLean.K.History.Batch.family_recursive
#print axioms VLean.K.History.Batch.family_mutual
#print axioms VLean.K.History.Batch.family_step
