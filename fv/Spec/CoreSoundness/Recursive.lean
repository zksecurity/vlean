import Spec.CoreSoundness.RecursiveStructure
import Spec.CoreSoundness.ProjectionTyping

set_option autoImplicit false
namespace VLean.CoreSoundness.Recursive

open VLean.Core
open VLean.Core.Recursive (Fact BaseRow Derivation)

def checkedBase : VLean.Core.Recursive.BaseConditions where
  -- added: the zero constructor is already present when the kernel packs a successor literal.
  packing s := NatCtorSlot s false
  -- added: literal typing uses the two previously installed natural constructors.
  natural := NatSlots
  -- added: literal typing uses the installed heads of the string expansion.
  string := StringSlots
  lam := fun inputs left right _ => ∃ u v comparisonMode,
    -- added: the opened bodies of a well-typed lambda comparison have types.
    (left ≠ right → Core.Recursive.Check inputs left u) ∧
    -- added: both bodies are typed in the context extended by the shared variable.
    (left ≠ right → Core.Recursive.Check inputs right v) ∧
    -- added: homogeneous body types compare in an independently chosen mode.
    (left ≠ right → u ≠ v → Core.Recursive.DefEq inputs u v comparisonMode)
  eta := fun inputs body codomain domain d _ => ∃ u expected comparisonMode,
    -- added: the opened body of a well-typed lambda has a type.
    Core.Recursive.Check inputs body u ∧
    -- added: applying the function to the fresh variable instantiates its codomain.
    Inst codomain [.fvar d domain] 0 expected ∧
    -- added: the opened body type converts to the application type in an independently chosen mode.
    (u ≠ expected → Core.Recursive.DefEq inputs u expected comparisonMode)

def checkedCore (env : Environment) (ds : ProjectionRows.Declarations) (facts : Fact → Prop) :
    Core.Recursive.CoreConditions where
  base := checkedBase
  field := projectionFieldCondition ds
  projection := projectionTypeCondition env (Core.Recursive.Infer facts) (Core.Recursive.Red facts)
  structureHead := structureHeadCondition ds facts
  unit := unitCondition facts

abbrev Row (env : Environment) (ds : ProjectionRows.Declarations) (facts : Fact → Prop) :=
  Core.Recursive.RowWith (checkedCore env ds facts) env ds facts

abbrev ProjectionStep (ds : ProjectionRows.Declarations) (facts : Fact → Prop) :=
  ProjectionRows.ReductionWith (projectionFieldCondition ds) ds (Core.Recursive.Red facts) (Core.Recursive.StringExpansion facts)

abbrev Provable (env : Environment) (ds : ProjectionRows.Declarations) := Derivation (Row env ds)

end VLean.CoreSoundness.Recursive
