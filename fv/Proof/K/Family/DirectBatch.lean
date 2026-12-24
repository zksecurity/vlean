import Proof.K.Family.DirectBatch.Members

/-! The direct family rules in one batch of an admission history.

* `fieldReads` answers the three lookups of a constructor field that
  `Constructors.FieldReads` leaves open, on the batch's own decoder. The
  annotations are those of the four addresses committed at setup
  (`pinned_address`).
* `DirectBlock.familyStep` gives the family step of a decoded block, under the
  roles and annotations of the history (`pinned_agrees`, `direct_congr`).
* `family_step_of_active` and `family_step_of_request` start from a row of
  either AIR of the rule, or from a request for the header of the block.
* `DirectBlock.published_type` and `member_declared` give the types of the
  former, of each constructor and of the recursor after the step.

The rules read the judgments of two staged contexts, which stay premises, as
do the identities of family slots, the comparisons that earlier batches
export, and the names that the assignment gives to the slots of the block. -/

set_option autoImplicit false
namespace VLean.K.Family.DirectBatch
open Swirl Core Core.Families Core.Admission
open EndToEnd.Encoder (ReadsName nameAt)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {b : History.Batch key params log} {ids : History.Assignment} {K : Constructors.Key} {q first : F}

/-- The block extends each history to which its staged judgments, its names
and its assignment of slots belong. The names are those of the log. -/
def DirectBlock.Steps (x : DirectBlock b ids K q first) : Prop :=
  ∀ {ds : List Declaration} {Γ : Context}, History.Admitted ids log ds Γ →
    let block := x.block (nameAt log)
    let roles := Reserved.roles (canonical ds)
    let staged := withColumns Γ block roles
    (∀ e ∈ block.entries, ids.name e.constant.index = e.constant.name) →
    (∃ n, ReadsName log x.name n) →
    Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids) staged first.val →
    Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids)
      (withTypes staged block roles block.entries) q.val →
    FamilyStep roles (Reserved.annotations (canonical ds)) Γ block (published roles Γ block)

theorem DirectBlock.steps (x : DirectBlock b ids K q first) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Checks key) (families : b.FamilyIds)
    (imports : Fields.ImportedLeq params b.w.traces b.events) (named : EndToEnd.Pins.Named params ids) :
    x.Steps :=
  fun ok label denotes => x.familyStep layout setup checks families imports named ok label
    (x.suffix setup denotes)

/-- **An active row of the direct rules.** The block at its key extends the
history. The row is `adm-direct`, `adm-direct-prop` or one of the three
constructor rows. -/
theorem family_step_of_active (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (families : b.FamilyIds)
    (imports : Fields.ImportedLeq params b.w.traces b.events) (named : EndToEnd.Pins.Named params ids)
    {t : Rule} {r : Frame} (live : Judgment.Normal.Active params b.events t.member r) :
    ∃ x : DirectBlock b ids (t.blockKey r) (t.lastRank r) (t.firstRank r), x.Steps := by
  obtain ⟨x⟩ := block_of_active layout setup checks ids live
  exact ⟨x, x.steps layout setup checks families imports named⟩

/-- **A request for the header of a direct block.** -/
theorem family_step_of_request (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (families : b.FamilyIds)
    (imports : Fields.ImportedLeq params b.w.traces b.events) (named : EndToEnd.Pins.Named params ids)
    {chain : List F} (sent : ((52, K.fields ++ [q, first] ++ chain), (1 : F)) ∈ b.events) :
    ∃ x : DirectBlock b ids K q first, x.Steps := by
  obtain ⟨x⟩ := block_of_request layout setup checks ids sent
  exact ⟨x, x.steps layout setup checks families imports named⟩

end VLean.K.Family.DirectBatch

#print axioms VLean.K.Family.DirectBatch.fieldReads
#print axioms VLean.K.Family.DirectBatch.DirectBlock.familyStep
#print axioms VLean.K.Family.DirectBatch.family_step_of_active
#print axioms VLean.K.Family.DirectBatch.family_step_of_request
#print axioms VLean.K.Family.DirectBatch.DirectBlock.published_type
#print axioms VLean.K.Family.DirectBatch.member_declared
