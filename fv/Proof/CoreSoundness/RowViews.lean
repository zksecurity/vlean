import Proof.CoreSoundness.ErasedRows
import Spec.CoreSoundness.RecursiveRecursor

/- Specializations used by the induction and migration proofs. -/
set_option autoImplicit false

namespace VLean.Core.Erased
open VLean.Core VLean.Core.StructureRows
open VLean.Core.Recursive (Fact Derivation RowWith transcribedCore)

abbrev CoreRow := RowWith transcribedCore

abbrev CoreTree (env : Environment) (ds : ProjectionRows.Declarations) := Derivation (CoreRow env ds)

end VLean.Core.Erased

namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core VLean.Core.StructureRows
open VLean.Core.Recursive (Fact Derivation)

abbrev CoreRow (env : Environment) (ds : ProjectionRows.Declarations) (facts : Fact → Prop) :=
  Core.Recursive.RowWith (checkedCore env ds facts) env ds facts

abbrev CoreTree (env : Environment) (ds : ProjectionRows.Declarations) := Derivation (CoreRow env ds)

abbrev ProjectionReductionRow (ds : ProjectionRows.Declarations) (facts : Fact → Prop) :=
  ProjectionRows.ReductionWith (projectionFieldCondition ds) ds (Core.Recursive.Red facts) (Core.Recursive.StringExpansion facts)

end VLean.Core.Recursive

namespace VLean.CoreSoundness
open VLean.Core VLean.Core.StructureRows
open VLean.Core.Recursive (Fact Derivation)

abbrev CheckedField (ds : ProjectionRows.Declarations) :=
  ProjectionRows.FieldRowWith (projectionFieldCondition ds) ds

end VLean.CoreSoundness

namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core VLean.Core.StructureRows
open VLean.Core.Recursive (Fact Derivation)

abbrev StructureComparisonRow (env : Environment) (ds : ProjectionRows.Declarations) (facts : Fact → Prop) :=
  EqualityWith (structureHeadCondition ds facts) (unitCondition facts) env ds
    (Core.Recursive.DefEq facts) (Core.Recursive.Infer facts) (Core.Recursive.Red facts) (Core.Recursive.Normal facts)

end VLean.Core.Recursive

namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core VLean.Core.StructureRows
open VLean.Core.Recursive (Fact Derivation)

abbrev EtaExpansionRow (ds : ProjectionRows.Declarations) (facts : Fact → Prop) :=
  StructureRows.EtaMajorWith (etaArity ds) ds (Core.Recursive.DefEq facts) (Core.Recursive.Infer facts) (Core.Recursive.Red facts)

end VLean.Core.Recursive

namespace VLean.Core.ProjectionRows
open VLean.Core VLean.Core.StructureRows
open VLean.Core.Recursive (Fact Derivation)

abbrev FieldReduction := ReductionWith (fun _ _ _ _ _ _ => True)

end VLean.Core.ProjectionRows

namespace VLean.Core.RecursorRows
open VLean.Core VLean.Core.StructureRows
open VLean.Core.Recursive (Fact Derivation)

def IotaReduction (env : Environment) (ds : Declarations) (b : Buses) (e t : Expr) : Prop :=
  ∃ k, ReductionAt env ds b k e t

end VLean.Core.RecursorRows

namespace VLean.Core.StructureRows
open VLean.Core VLean.Core.StructureRows
open VLean.Core.Recursive (Fact Derivation)

abbrev StructureEquality := EqualityWith (fun _ _ _ _ => True) (fun _ _ => True)

end VLean.Core.StructureRows
