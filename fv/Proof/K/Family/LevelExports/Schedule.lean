import Proof.K.Family.LevelExports
import Proof.K.Schedule
import Proof.EndToEnd.Production

/-! The meaning of comparisons along a derivation and along its schedule.

An induction over the batches needs two facts at each step: the imports of the
batch have the meaning, and so do its exports. `levelMeaning_of_export_under`
is the step for the export that the accumulator opens. `Schedule.levelMeaning`
is the finished induction, and `Schedule.levelImports` is the premise that
`Fields.fieldSorts_of_batch` and `Visibility.visible_of_row` take, for a batch
whose imports a schedule supplies. -/

set_option autoImplicit false
namespace VLean.K
open Swirl EndToEnd
open J0.Encoding (logOf unpack)
open Family.Fields (LevelMeaning)
-- Keep the replay graph out of definitional equality checks.
attribute [local irreducible] setupParams

variable {key : OracleCircuit} {params : Array F} {p : Equiv.Perm Block} {seen : Finset Block}
  {arena : Nat → Vector F 8} {w : Witness} {imports exports : Digest} {events : List Event}
  {trace : Trace} {core : J0.Digest} {prior : List J0.Digest}

namespace Family.LevelExports

/-- One step of the induction. The export that the accumulator opens has the
meaning of comparisons when the entries of the imports have it. -/
theorem levelMeaning_of_export_under {valid : Entry → Prop} (checks : Checks key)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (replay : ExportCore.SetupReplay arena params (logOf p seen))
    (seeds : Exports.SetupLogged params (logOf p seen)) (good : ¬J0.Bad (logOf p seen))
    (prior : ImportsBacked (logOf p seen) valid events)
    (sound : ∀ e, valid e → LevelMeaning (logOf p seen) e)
    (opened : L.ExportUnder (logOf p seen) core (unpack exports)) :
    Backed (logOf p seen) (LevelMeaning (logOf p seen)) core := by
  have each {d : J0.Digest} (request : Exports.CoreRequested events d) :
      Backed (logOf p seen) (LevelMeaning (logOf p seen)) d :=
    levelMeaning_of_imports checks (batch.expressionBatch checks.keys checks.stores) replay
      batch.logged good prior sound request
  have cores : Exports.CoreRequestsLogged events (logOf p seen) := by
    intro d request
    obtain ⟨e, opening, _⟩ := each request
    exact ⟨e.address, e.info, e.axiomSet, opening⟩
  exact each (batch.export_request checks.keys good seeds cores opened)

/-- Every core of a finite derivation has the meaning of comparisons. -/
theorem levelMeaning_of_derived (checks : Checks key)
    (replay : ExportCore.SetupReplay arena params (logOf p seen))
    (seeds : Exports.SetupLogged params (logOf p seen)) (good : ¬J0.Bad (logOf p seen))
    (derived : Derived key params p seen core) :
    Backed (logOf p seen) (LevelMeaning (logOf p seen)) core :=
  derived_backed checks.keys good seeds (preservesEntries checks replay good) derived

/-- The same for the setup of the ideal experiment, whose run supplies the
replay and both setup headers. -/
theorem levelMeaning_of_prepared {pub : Public} (checks : Checks key)
    (prepared : Prepared setupParams pub p seen) (good : ¬J0.Bad (logOf p seen))
    (derived : Derived key (pub.setup.params .K) p seen core) :
    Backed (logOf p seen) (LevelMeaning (logOf p seen)) core := by
  obtain ⟨_, _, run, le⟩ := prepared.kernelRun
  obtain ⟨_, replay⟩ := ExportCore.setupReplay_of_mem_support run le
  exact levelMeaning_of_derived checks replay prepared.exportsLogged good derived

end Family.LevelExports

open Family.LevelExports (Checks levelMeaning_of_export_under)

/-- The rank-zero imports of a batch have the meaning of comparisons when the
cores of a schedule supply them. -/
private theorem levelImports_of_cores (keys : KeyChecks key)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (earlier : ∀ i ∈ importRowIndices trace, importRowCore trace i ∈ prior)
    (has : ∀ d ∈ prior, Backed (logOf p seen) (LevelMeaning (logOf p seen)) d) :
    ImportsBacked (logOf p seen) (LevelMeaning (logOf p seen)) events :=
  batch.imported keys fun i row => has _ (earlier i row)

/-- Every core of a schedule has the meaning of comparisons. -/
theorem Schedule.levelMeaning (order : Schedule key params p seen prior) (checks : Checks key)
    (replay : ExportCore.SetupReplay arena params (logOf p seen))
    (seeds : Exports.SetupLogged params (logOf p seen)) (good : ¬J0.Bad (logOf p seen)) :
    ∀ d ∈ prior, Backed (logOf p seen) (LevelMeaning (logOf p seen)) d := by
  induction order with
  | empty => exact fun _ mem => absurd mem List.not_mem_nil
  | next _ _ batch earlier opened _ _ ih =>
    intro d mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact levelMeaning_of_export_under checks batch replay seeds good
        (levelImports_of_cores checks.keys batch earlier ih) (fun _ h => h) opened
    · exact ih d old

/-- A batch that follows a schedule imports only entries whose comparison
facts hold. -/
theorem Schedule.levelImports (order : Schedule key params p seen prior) (checks : Checks key)
    (replay : ExportCore.SetupReplay arena params (logOf p seen))
    (seeds : Exports.SetupLogged params (logOf p seen)) (good : ¬J0.Bad (logOf p seen))
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (earlier : ∀ i ∈ importRowIndices trace, importRowCore trace i ∈ prior) :
    ImportsBacked (logOf p seen) (LevelMeaning (logOf p seen)) events :=
  levelImports_of_cores checks.keys batch earlier (order.levelMeaning checks replay seeds good)

end VLean.K
