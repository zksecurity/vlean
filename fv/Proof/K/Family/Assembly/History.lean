import Proof.K.Family.Assembly
import Proof.K.Family.DirectBatch.Reads

/-! The family rule of a staged block in one batch of an admission history.
The batch supplies the injective slot reader, and the committed addresses the
annotation of every recorded constant, so the two premises of
`Assembly.mutual_family` about them hold together. What remains is the three
staged meanings of the judgments, the identities of family slots and the
meaning of the comparisons that earlier batches export. The annotation map is
the one of the committed addresses (`DirectBatch.pinned`). -/

set_option autoImplicit false
namespace VLean.K.Family.Assembly
open Swirl Core Core.Families
open Seal (Row)
open Decoded (block layout)
open DirectBatch (pinned known_everywhere kept_all)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}

/-- The annotation premise holds for the map of the committed addresses. -/
theorem annotated_of_pinned (b : History.Batch key params log) (ids : History.Assignment)
    (setup : History.Setup params log) (limit : Nat) :
    Constructor.Annotated params b.w.traces b.events (b.localReader ids) (pinned params ids.slot)
      limit :=
  fun _ _ _ _ => kept_all (known_everywhere b ids setup) _

/-- **A sealed block with several members in a history.** -/
theorem mutual_family_of_history (b : History.Batch key params log) (ids : History.Assignment)
    (layout_ : History.Layout key) (setup : History.Setup params log)
    (identities : History.Batch.IdentityChecks key) (families : b.FamilyIds) (checks : Checks key)
    (sound : ∀ x, Produced key params log x → Fields.LevelMeaning log x) {j : Nat} {r : Frame}
    (row : Row key params b.w.publicValues b.w.traces b.events Seal.group j r)
    (several : 2 ≤ (cell r.cur 23).val) :
    let d := b.localReader ids
    ∃ es, Seal.Block key params b.w.publicValues d b.w.traces b.events r es ∧
      ∀ {labels : Nat → ConLeche.Name} {roles : Roles} {before : Families.Context},
      let x := block d b.w.traces labels r es
      Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids) before
        (cell r.cur 26).val →
      Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids)
        (withTypes before x roles x.formers) ((cell r.cur 74).val + 1) →
      Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids)
        (withTypes before x roles x.entries) (cell r.cur 90).val →
      ∃ rest, MutualFamily roles (pinned params ids.slot) before x
        (layout d b.w.traces rest r es) := by
  intro d
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨es, sealed, h⟩ := mutual_family_of_seal checks b.evaluated replay b.logged setup.good
    b.producers sound (b.local_injective ids layout_ setup identities families) row several
  exact ⟨es, sealed, h (annotated_of_pinned b ids setup _)⟩

end VLean.K.Family.Assembly

#print axioms VLean.K.Family.Assembly.annotated_of_pinned
#print axioms VLean.K.Family.Assembly.mutual_family_of_history
