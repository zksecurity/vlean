import Proof.K.Family.LevelExports.Layout

/-! Any entry property preserved by a batch holds for the imports
from a preceding schedule. In particular, ordinary families may use
imported universe comparisons when forming their fields. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl EndToEnd
open J0.Encoding (logOf)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem Setup.exportSeeds (setup : Setup params log) : Exports.SetupLogged params log := by
  obtain ⟨arena, replay⟩ := setup.replay
  have node := replay.root 25 484 (by rfl)
  have empty := replay.root 26 485 (by rfl)
  have start := replay.literal 0 (#v[0, 0, 0, 0, 0, 0, 0, 0]) (by rfl)
  have left := replay.step 25 0 26
    (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl)
  have right := replay.step 26 0 27
    (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl)
  rw [start, replay.literal 26 (#v[85, 0, 0, 0, 0, 0, 0, 0]) (by rfl),
    show SetupData.literals.size = 459 by rfl] at left
  rw [start, replay.literal 27 (#v[86, 0, 0, 0, 0, 0, 0, 0]) (by rfl),
    show SetupData.literals.size = 459 by rfl] at right
  refine ⟨arena 484, arena 485, fun i => (node i).1, ?_, fun i => (empty i).1, left, right⟩
  intro i
  rw [show 401 + 2 * i.val = 16 * 25 + (2 * i.val + 1) by omega]
  exact (node i).2

namespace Batch
variable {p : Equiv.Perm Block} {seen : Finset Block} {prior : List J0.Digest}
  {w : Witness} {imports exports : Digest} {events : List Event} {trace : Trace}

def Backing (key : OracleCircuit) (params : Array F) (log : J0.Log) (events : List Event) : Prop :=
  ∀ {valid : Entry → Prop}, PreservesEntries key params log valid → ImportsBacked log valid events

theorem backing_of_schedule (layout : Layout key) (setup : Setup params (logOf p seen))
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (order : Schedule key params p seen prior)
    (earlier : ∀ i ∈ importRowIndices trace, importRowCore trace i ∈ prior) :
    Backing key params (logOf p seen) events :=
  fun step => batch.imported layout.keys fun i row =>
    derived_backed layout.keys setup.good setup.exportSeeds step (order.derived (earlier i row))


theorem Backing.levels (backed : Backing key params log events)
    (layout : Layout key) (setup : Setup params log)
    (checks : Family.LevelExports.checkAll key = true) :
    ImportsBacked log (Family.Fields.LevelMeaning log) events :=
  backed (Family.LevelExports.preservesEntries (.of_layout layout checks) setup.replay.choose_spec
    setup.good)

theorem importedLeq (b : Batch key params log) (backed : Backing key params log b.events)
    (layout : Layout key) (setup : Setup params log)
    (checks : Family.LevelExports.checkAll key = true) :
    Family.Fields.ImportedLeq params b.w.traces b.events :=
  Family.Fields.importedLeq b.evaluated layout.judgments.levelHashes layout.judgments.levels
    layout.judgments.arrays setup.replay.choose_spec b.logged setup.good (backed.levels layout setup
      checks) (fun _ h => h)

end Batch
end VLean.K.History
