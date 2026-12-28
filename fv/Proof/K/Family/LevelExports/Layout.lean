import Proof.K.Family.LevelExports
import Proof.K.History.Batch

/-! The layout of the history has all but two of the checks that carry
comparisons between batches: the comparison rules of bus 22 and the export of
a comparison in AIR 45. Both are part of `Fields.checkAll`. -/

set_option autoImplicit false
namespace VLean.K.Family.LevelExports
open Swirl

/-- The checks that are not part of the history's layout. -/
def checkAll (key : OracleCircuit) : Bool :=
  Fields.checkComparisons key && Fields.checkExport key

theorem Checks.of_layout {key : OracleCircuit} (layout : History.Layout key)
    (checked : checkAll key = true) : Checks key := by
  obtain ⟨comparisons, layout45⟩ := Bool.and_eq_true_iff.mp checked
  have inv := layout.judgments
  exact ⟨layout.keys, layout.stores,
    ⟨layout45, comparisons, inv.levelHashes, inv.levels, inv.arrays, inv.boundary, layout.core⟩,
    inv.get, inv.norm, inv.levelMax, layout.points.theoremRow, layout.grouped⟩

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkAll

end VLean.K.Family.LevelExports
