import Spec.Rules.RecursiveRecursor

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.Core

def transcribedBase : BaseConditions where
  packing _ := True
  natural _ := True
  string _ := True
  lam := fun _ _ _ _ => True
  eta := fun _ _ _ _ _ _ => True

def transcribedCore : CoreConditions :=
  { base := transcribedBase, field := fun _ _ _ _ _ _ => True, projection := fun _ _ _ _ _ _ => True,
    structureHead := fun _ _ _ _ => True, unit := fun _ _ => True }

def transcribedFull : FullConditions where
  core := transcribedCore
  etaArity _ _ := True
  firing _ := True
  kCheck _ _ := True
  representative _ _ := True

end VLean.Core.Recursive

namespace VLean.Core.Erased
open VLean.Core
abbrev Base (s : Environment) := Recursive.Derivation (Recursive.BaseRow s Recursive.transcribedBase)
abbrev FullRow := Recursive.FullRowWith Recursive.transcribedFull
abbrev Full (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Derivation (FullRow s ds)
abbrev Red (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Red (Full s ds)
abbrev Check (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Check (Full s ds)
abbrev Infer (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Infer (Full s ds)
abbrev DefEq (s : Environment) (ds : RecursorRows.Declarations) := Recursive.DefEq (Full s ds)
abbrev Normal (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Normal (Full s ds)
abbrev NatSafe (s : Environment) (ds : RecursorRows.Declarations) := Recursive.NatSafe (Full s ds)
end VLean.Core.Erased

namespace VLean.Core.RecursorRows
abbrev ReductionAt := ReductionWith (fun _ => True) (fun _ _ => True)
end VLean.Core.RecursorRows

namespace VLean.Core.StructureRows
abbrev EtaMajor := EtaMajorWith (fun _ _ => True)
end VLean.Core.StructureRows

namespace VLean.Core.QuotientRows
abbrev Reduction := ReductionWith (fun _ _ => True)
end VLean.Core.QuotientRows
